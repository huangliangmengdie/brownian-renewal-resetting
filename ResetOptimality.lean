import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Symmetric-kernel variational identity on a product measure. The finite form uses
    Bochner integrals and the extended form uses nonnegative Lebesgue integrals. -/

open MeasureTheory Filter

noncomputable section

namespace ResetOptimality

variable {X : Type*}

def cost (K : X → X → ℝ) (g f : X → ℝ) (z : X × X) : ℝ :=
  K z.1 z.2 * (g z.1)^2 * f z.2 / f z.1

def reference (K : X → X → ℝ) (g : X → ℝ) (z : X × X) : ℝ :=
  K z.1 z.2 * g z.1 * g z.2

def defect (K : X → X → ℝ) (g f : X → ℝ) (z : X × X) : ℝ :=
  K z.1 z.2 * (g z.1 * f z.2 - g z.2 * f z.1)^2 / (f z.1 * f z.2)

variable {K : X → X → ℝ} {g f : X → ℝ}

theorem cost_at_reference (hg : ∀ x, 0 < g x) (z : X × X) :
    cost K g g z = reference K g z := by
  unfold cost reference
  field_simp [ne_of_gt (hg z.1)]

theorem pointwise_identity (hs : ∀ x y, K x y = K y x) (hf : ∀ x, 0 < f x)
    (z : X × X) :
    defect K g f z = cost K g f z + cost K g f z.swap - 2 * reference K g z := by
  rcases z with ⟨x, y⟩
  simp only [cost, reference, defect, Prod.swap]
  rw [hs y x]
  field_simp [ne_of_gt (hf x), ne_of_gt (hf y)]
  ring

variable [MeasurableSpace X] {μ : Measure X} [SFinite μ]

private theorem defect_integrable (hs : ∀ x y, K x y = K y x) (hf : ∀ x, 0 < f x)
    (hc : Integrable (cost K g f) (μ.prod μ)) (hr : Integrable (reference K g) (μ.prod μ)) :
    Integrable (defect K g f) (μ.prod μ) := by
  exact ((hc.add hc.swap).sub (hr.const_mul 2)).congr
    (Eventually.of_forall fun z => (pointwise_identity hs hf z).symm)

/-- Integrating the pointwise identity and swapping the coordinates in the second term. -/
theorem integral_identity (hs : ∀ x y, K x y = K y x) (hf : ∀ x, 0 < f x)
    (hc : Integrable (cost K g f) (μ.prod μ)) (hr : Integrable (reference K g) (μ.prod μ)) :
    (∫ z, cost K g f z ∂μ.prod μ) - (∫ z, reference K g z ∂μ.prod μ) =
      (1 / 2 : ℝ) * ∫ z, defect K g f z ∂μ.prod μ := by
  have hD : (∫ z, defect K g f z ∂μ.prod μ) =
      (∫ z, cost K g f z ∂μ.prod μ) + (∫ z, cost K g f z ∂μ.prod μ) -
      2 * (∫ z, reference K g z ∂μ.prod μ) := by
    simp_rw [pointwise_identity hs hf]
    have hswap : Integrable (fun z : X × X => cost K g f z.swap) (μ.prod μ) := hc.swap
    have hsum : Integrable (fun z => cost K g f z + cost K g f z.swap) (μ.prod μ) := hc.add hswap
    rw [integral_sub hsum (hr.const_mul 2), integral_add hc hswap,
      integral_prod_swap, integral_const_mul]
  rw [hD]
  ring

omit [SFinite μ] in
private theorem defect_nonneg (hf : ∀ x, 0 < f x)
    (hK : ∀ᵐ z : X × X ∂μ.prod μ, 0 ≤ K z.1 z.2) :
    0 ≤ᵐ[μ.prod μ] defect K g f := by
  filter_upwards [hK] with z hz
  exact div_nonneg (mul_nonneg hz (sq_nonneg _)) (mul_pos (hf z.1) (hf z.2)).le

/-- The reference gives a global lower bound for all integrable positive competitors. -/
theorem optimality (hs : ∀ x y, K x y = K y x) (hf : ∀ x, 0 < f x)
    (hK : ∀ᵐ z : X × X ∂μ.prod μ, 0 ≤ K z.1 z.2)
    (hc : Integrable (cost K g f) (μ.prod μ)) (hr : Integrable (reference K g) (μ.prod μ)) :
    (∫ z, reference K g z ∂μ.prod μ) ≤ ∫ z, cost K g f z ∂μ.prod μ := by
  have h := integral_identity hs hf hc hr
  have hnon := integral_nonneg_of_ae (defect_nonneg (g := g) hf hK)
  linarith

/-- Strictly positive kernels give equality precisely for proportional competitors,
    with the proportionality conclusion understood up to a μ-null set. -/
theorem equality_iff_proportional [NeZero μ]
    (hs : ∀ x y, K x y = K y x) (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (hK : ∀ᵐ z : X × X ∂μ.prod μ, 0 < K z.1 z.2)
    (hc : Integrable (cost K g f) (μ.prod μ)) (hr : Integrable (reference K g) (μ.prod μ)) :
    (∫ z, cost K g f z ∂μ.prod μ) = (∫ z, reference K g z ∂μ.prod μ) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂μ, f x = c * g x := by
  have hI := integral_identity hs hf hc hr
  have hZ := integral_eq_zero_iff_of_nonneg_ae
    (defect_nonneg (g := g) hf (hK.mono fun _ hz => hz.le)) (defect_integrable hs hf hc hr)
  constructor
  · intro heq
    have hzero : (∫ z, defect K g f z ∂μ.prod μ) = 0 := by linarith
    have hp : ∀ᵐ z : X × X ∂μ.prod μ, g z.1 * f z.2 = g z.2 * f z.1 := by
      filter_upwards [hZ.mp hzero, hK] with z hz hk
      change K z.1 z.2 * (g z.1 * f z.2 - g z.2 * f z.1)^2 / (f z.1 * f z.2) = 0 at hz
      have hden := ne_of_gt (mul_pos (hf z.1) (hf z.2))
      have hn := (div_eq_zero_iff.mp hz).resolve_right hden
      have hsq := (mul_eq_zero.mp hn).resolve_left hk.ne'
      exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hsq)
    obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod hp).exists
    refine ⟨f x / g x, div_pos (hf x) (hg x), ?_⟩
    filter_upwards [hx] with y hy
    change g x * f y = g y * f x at hy
    field_simp [ne_of_gt (hg x)]
    linarith
  · rintro ⟨c, _, hcprop⟩
    have hx : ∀ᵐ z : X × X ∂μ.prod μ, f z.1 = c * g z.1 :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae hcprop
    have hy : ∀ᵐ z : X × X ∂μ.prod μ, f z.2 = c * g z.2 :=
      Measure.quasiMeasurePreserving_snd.tendsto_ae hcprop
    have hzero : defect K g f =ᵐ[μ.prod μ] 0 := by
      filter_upwards [hx, hy] with z hz₁ hz₂
      change K z.1 z.2 * (g z.1 * f z.2 - g z.2 * f z.1)^2 / (f z.1 * f z.2) = 0
      rw [hz₁, hz₂, show g z.1 * (c * g z.2) - g z.2 * (c * g z.1) = 0 by ring]
      simp
    have h := hZ.mpr hzero
    linarith

/-- The additive version uses extended nonnegative integrals and covers infinite costs. -/
theorem lintegral_identity (hs : ∀ x y, K x y = K y x) (hf : ∀ x, 0 < f x)
    (hg : ∀ x, 0 ≤ g x) (hK : ∀ᵐ z : X × X ∂μ.prod μ, 0 ≤ K z.1 z.2)
    (hc : AEMeasurable (cost K g f) (μ.prod μ)) (hr : AEMeasurable (reference K g) (μ.prod μ)) :
    2 * (∫⁻ z, ENNReal.ofReal (cost K g f z) ∂μ.prod μ) =
      2 * (∫⁻ z, ENNReal.ofReal (reference K g z) ∂μ.prod μ) +
      (∫⁻ z, ENNReal.ofReal (defect K g f z) ∂μ.prod μ) := by
  let C := fun z => ENNReal.ofReal (cost K g f z)
  let R := fun z => ENNReal.ofReal (reference K g z)
  let D := fun z => ENNReal.ofReal (defect K g f z)
  have cm : AEMeasurable C (μ.prod μ) := ENNReal.measurable_ofReal.comp_aemeasurable hc
  have rm : AEMeasurable R (μ.prod μ) := ENNReal.measurable_ofReal.comp_aemeasurable hr
  have hp : ∀ᵐ z ∂μ.prod μ, C z + C z.swap = (R z + R z) + D z := by
    filter_upwards [hK, defect_nonneg (g := g) hf hK] with z hz hd
    have hcost {x y : X} (hxy : 0 ≤ K x y) : 0 ≤ cost K g f (x,y) :=
      div_nonneg (mul_nonneg (mul_nonneg hxy (sq_nonneg _)) (hf y).le) (hf x).le
    have h₁ : 0 ≤ cost K g f z := hcost hz
    have h₂ : 0 ≤ cost K g f z.swap := hcost ((hs z.1 z.2) ▸ hz)
    have hb : 0 ≤ reference K g z := mul_nonneg (mul_nonneg hz (hg z.1)) (hg z.2)
    change 0 ≤ defect K g f z at hd
    dsimp only [C, R, D]
    rw [← ENNReal.ofReal_add h₁ h₂, ← ENNReal.ofReal_add hb hb,
      ← ENNReal.ofReal_add (add_nonneg hb hb) hd]
    congr 1
    linarith [pointwise_identity (g := g) hs hf z]
  change 2 * (∫⁻ z, C z ∂μ.prod μ) = 2 * (∫⁻ z, R z ∂μ.prod μ) + (∫⁻ z, D z ∂μ.prod μ)
  calc
    _ = ∫⁻ z, C z + C z.swap ∂μ.prod μ := by
      rw [lintegral_add_left' cm, lintegral_prod_swap, two_mul]
    _ = ∫⁻ z, (R z + R z) + D z ∂μ.prod μ := lintegral_congr_ae hp
    _ = _ := by rw [lintegral_add_left' (rm.add rm), lintegral_add_left' rm, two_mul]

/-- Lower bound in extended reals, without a finite-cost assumption. -/
theorem lintegral_optimality (hs : ∀ x y, K x y = K y x) (hf : ∀ x, 0 < f x)
    (hg : ∀ x, 0 ≤ g x) (hK : ∀ᵐ z : X × X ∂μ.prod μ, 0 ≤ K z.1 z.2)
    (hc : AEMeasurable (cost K g f) (μ.prod μ)) (hr : AEMeasurable (reference K g) (μ.prod μ)) :
    (∫⁻ z, ENNReal.ofReal (reference K g z) ∂μ.prod μ) ≤
      ∫⁻ z, ENNReal.ofReal (cost K g f z) ∂μ.prod μ := by
  apply (ENNReal.mul_le_mul_iff_right (a := 2) (by simp) (by simp)).mp
  rw [lintegral_identity hs hf hg hK hc hr]
  exact le_self_add

#print axioms lintegral_identity
#print axioms lintegral_optimality
#print axioms integral_identity
#print axioms optimality
#print axioms equality_iff_proportional

end ResetOptimality
