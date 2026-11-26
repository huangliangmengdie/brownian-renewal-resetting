import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Action of the absorbing half-line Brownian Green kernel on an exponential. -/
open MeasureTheory Set

namespace BrownianKernel

private theorem boundedMoment {l x : ℝ} (hl : 0 < l) (hx : 0 ≤ x) :
    (∫ y in Ioc 0 x, y * Real.exp (-l * y)) =
      ((-l * x - 1) * Real.exp (-l * x) + 1) / l^2 := by
  let F : ℝ → ℝ := fun y => (-l*y-1) * Real.exp (-l*y) / l^2
  have hF (y : ℝ) : HasDerivAt F (y * Real.exp (-l*y)) y := by
    have hlin : HasDerivAt (fun z : ℝ => -l*z) (-l) y := by
      simpa using (hasDerivAt_id y).const_mul (-l)
    convert (((hlin.sub_const 1).mul hlin.exp).div_const (l^2)) using 1
    dsimp
    field_simp [ne_of_gt hl]
    ring
  have hc : Continuous (fun y : ℝ => y * Real.exp (-l*y)) := by fun_prop
  rw [← intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y)
        (hc.intervalIntegrable 0 x)]
  simp [F]
  ring

/-- The Green potential of an exponential density on the positive half-line. -/
theorem minKernel_exp {D l x : ℝ} (hD : 0 < D) (hl : 0 < l) (hx : 0 ≤ x) :
    (∫ y : ℝ in Ioi 0, min x y / D * Real.exp (-l*y)) =
      (1 - Real.exp (-l*x)) / (D*l^2) := by
  let f : ℝ → ℝ := fun y => min x y * Real.exp (-l*y)
  have hlow : EqOn f (fun y => y * Real.exp (-l*y)) (Ioc 0 x) :=
    fun y hy => by simp only [f, min_eq_right hy.2]
  have hhigh : EqOn f (fun y => x * Real.exp (-l*y)) (Ioi x) :=
    fun y hy => by simp only [f, min_eq_left (le_of_lt (show x < y from hy))]
  have hf : Continuous f := by dsimp [f]; fun_prop
  have highInt : IntegrableOn f (Ioi x) := by
    exact IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hl) x).const_mul x)
      hhigh.symm measurableSet_Ioi
  have hcalc : (∫ y in Ioi 0, f y) =
      (1 - Real.exp (-l*x)) / l^2 := by
    rw [← Ioc_union_Ioi_eq_Ioi hx,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn_Ioc highInt,
        setIntegral_congr_fun measurableSet_Ioc hlow,
        setIntegral_congr_fun measurableSet_Ioi hhigh,
        boundedMoment hl hx, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hl)]
    field_simp [ne_of_gt hl]
    ring
  calc
    _ = ∫ y in Ioi 0, f y / D := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y _
      dsimp [f]
      ring
    _ = _ := by rw [integral_div, hcalc]; field_simp [ne_of_gt hD, ne_of_gt hl]

private theorem globalMoment {D l : ℝ} (hD : 0 < D) (hl : 0 < l) :
    (∫ y : ℝ in Ioi 0, y / D * Real.exp (-l*y)) = 1 / (D*l^2) := by
  have h₁ : (∫ y : ℝ in Ioi 0, y * Real.exp (-l*y)) = 1/l^2 := by
    have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hl
    norm_num [Real.rpow_two, neg_mul, one_div] at hg ⊢
    simpa using hg
  calc
    _ = ∫ y in Ioi 0, (y * Real.exp (-l*y)) / D := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y _
      ring
    _ = _ := by rw [integral_div, h₁]; field_simp [ne_of_gt hD, ne_of_gt hl]

/-- Potential of the sphere-hitting Laplace transform for the radial Green kernel in
three dimensions. The integration coordinate is the distance from the sphere surface. -/
theorem radialKernel_exp {a D l x : ℝ} (ha : 0 < a) (hD : 0 < D) (hl : 0 < l) (hx : 0 ≤ x) :
    (∫ y : ℝ in Ioi 0, ((1/a - 1/(a + min x y))/D) * (a+y)^2 *
      (a/(a+y) * Real.exp (-l*y))) =
      (1 - a/(a+x) * Real.exp (-l*x)) / (D*l^2) := by
  let f := fun y : ℝ => min x y / D * Real.exp (-l*y)
  let g := fun y : ℝ => y / D * Real.exp (-l*y)
  have hf : (∫ y in Ioi 0, f y) = (1 - Real.exp (-l*x))/(D*l^2) :=
    minKernel_exp hD hl hx
  have hg : (∫ y in Ioi 0, g y) = 1/(D*l^2) := globalMoment hD hl
  have ig : IntegrableOn g (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [hg]
    positivity
  have if' : IntegrableOn f (Ioi 0) := by
    rcases hx.eq_or_lt with h | h
    · have hz : EqOn f 0 (Ioi 0) := by
        intro y hy
        simp [f, ← h, min_eq_left (show 0 ≤ y from le_of_lt (show 0 < y from hy))]
      exact IntegrableOn.congr_fun (integrable_zero _ _ _) hz.symm measurableSet_Ioi
    · apply Integrable.of_integral_ne_zero
      rw [hf]
      apply div_ne_zero _ (by positivity)
      exact ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hl) h)))
  have hax : 0 < a+x := add_pos_of_pos_of_nonneg ha hx
  calc
    _ = ∫ y in Ioi 0, (a/(a+x)) * f y + (x/(a+x)) * g y := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      have hay : 0 < a+y := add_pos ha (show 0 < y from hy)
      dsimp [f,g]
      rcases le_total x y with h | h
      · rw [min_eq_left h]
        field_simp [ha.ne', hax.ne', hay.ne', hD.ne']
        ring
      · rw [min_eq_right h]
        field_simp [ha.ne', hax.ne', hay.ne', hD.ne']
        ring
    _ = _ := by
      rw [integral_add (if'.const_mul _) (ig.const_mul _), integral_const_mul,
          integral_const_mul, hf, hg]
      field_simp [hax.ne', hD.ne', hl.ne']
      ring

#print axioms minKernel_exp
#print axioms radialKernel_exp

end BrownianKernel
