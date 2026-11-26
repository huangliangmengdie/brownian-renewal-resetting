import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The real-analysis steps in the sharp factor-four bound for Brownian search.
The interpretation of the supplied performance inequalities is separate.
-/
open Set Filter Topology

namespace SharpConstant

/-- Exact normalized costs for the explicit prior family in the manuscript. -/
noncomputable def witnessRatio (a : ℝ) : ℝ := (2 * a - 1) / (a - 1)

def witnessValues : Set ℝ := {r | ∃ a : ℝ, 3 / 2 < a ∧ r = witnessRatio a}

private theorem witness_nonempty : witnessValues.Nonempty :=
  ⟨witnessRatio 2, 2, by norm_num, rfl⟩

private theorem witness_lt_four {a : ℝ} (ha : 3 / 2 < a) : witnessRatio a < 4 := by
  unfold witnessRatio
  apply (div_lt_iff₀ (show 0 < a - 1 by linarith)).mpr
  linarith

/-- The endpoint is excluded from the witness family, but its value is its supremum. -/
theorem witness_sup : sSup witnessValues = (4 : ℝ) := by
  have hub : ∀ r ∈ witnessValues, r ≤ 4 := by
    rintro r ⟨a, ha, rfl⟩
    exact (witness_lt_four ha).le
  apply le_antisymm (csSup_le witness_nonempty hub)
  have hc : ContinuousAt witnessRatio (3/2 : ℝ) := by
    unfold witnessRatio
    fun_prop (disch := norm_num)
  have hlim : Tendsto witnessRatio (𝓝[>] (3/2 : ℝ)) (𝓝 (4 : ℝ)) := by
    convert (hc.continuousWithinAt (s := Ioi (3/2 : ℝ))).tendsto using 2
    norm_num [witnessRatio]
  apply le_of_tendsto hlim
  filter_upwards [eventually_mem_nhdsWithin (a := (3/2 : ℝ)) (s := Ioi (3/2 : ℝ))] with a ha
  exact le_csSup ⟨4, hub⟩ ⟨a, ha, rfl⟩

/-- Any class with the uniform bound and these attained witness values has sharp constant four. -/
theorem worst_ratio {scores : Set ℝ}
    (hUB : ∀ r ∈ scores, r ≤ 4)
    (hWitness : ∀ a : ℝ, 3/2 < a → witnessRatio a ∈ scores) :
    sSup scores = 4 := by
  have hsub : witnessValues ⊆ scores := by
    rintro r ⟨a, ha, rfl⟩
    exact hWitness a ha
  apply le_antisymm (csSup_le (witness_nonempty.mono hsub) hUB)
  rw [← witness_sup]
  exact csSup_le_csSup ⟨4, hUB⟩ witness_nonempty hsub

/-- Taking the scale to zero in the upper bounds for the gamma-mixture clocks. -/
theorem vanishing_scale {performance firstMoment secondMoment : ℝ}
    (h : ∀ ell : ℝ, 0 < ell →
      performance ≤ 4 * (secondMoment + 2 * ell * firstMoment + ell^2)) :
    performance ≤ 4 * secondMoment := by
  let upper : ℝ → ℝ := fun ell => 4 * (secondMoment + 2 * ell * firstMoment + ell^2)
  have hc : Continuous upper := by unfold upper; fun_prop
  have hlim : Tendsto upper (𝓝[>] (0 : ℝ)) (𝓝 (4 * secondMoment)) := by
    simpa [upper] using (hc.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
  apply ge_of_tendsto hlim
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ell hell
  exact h ell hell

#print axioms witness_sup
#print axioms worst_ratio
#print axioms vanishing_scale

end SharpConstant
