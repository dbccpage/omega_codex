import Gln.AnabelianGeometry.Foundations.Statements.FiniteLevel.PositiveDegreeSpan
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.TraceMeansPart01
theorem aux (s : Finset ℂ) : ∀ a : ℂ → ℂ, (∀ x ∈ s, ‖x‖ = 1) → Tendsto (fun n : ℕ => ∑ x ∈ s, a x * x ^ n) atTop (𝓝 0) → ∀ x ∈ s, a x = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert y s hy ih =>
    intro a h1 ht
    have h2 := (ht.comp (tendsto_add_atTop_nat 1)).sub (ht.const_mul y)
    have h3 : ∀ x ∈ s, a x = 0 := fun x hx => by
      have := ih (fun x => a x * (x - y)) (fun x hx => h1 x (Finset.mem_insert_of_mem hx)) (by
        rw [mul_zero, sub_zero] at h2
        refine h2.congr fun n => ?_
        simp only [Function.comp, Finset.mul_sum, ← Finset.sum_sub_distrib]
        rw [Finset.sum_insert hy, show a y * y ^ (n + 1) - y * (a y * y ^ n) = 0 by ring, zero_add]
        exact Finset.sum_congr rfl fun _ _ => by ring) x hx
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 fun e => hy (e ▸ hx))
    have h4 : Tendsto (fun _ : ℕ => ‖a y‖) atTop (𝓝 0) := by
      refine (tendsto_zero_iff_norm_tendsto_zero.1 ht).congr fun n => ?_
      rw [Finset.sum_insert hy, Finset.sum_eq_zero fun x hx => by rw [h3 x hx, zero_mul], add_zero, norm_mul, norm_pow, h1 y (Finset.mem_insert_self _ _), one_pow, mul_one]
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h4)
    · exact h3 x hx
theorem main : PadicSections.G.FiniteLevelTraceSums.PointsToLevelStatements.UnitPowerSumVanishing := fun a h ht => Finsupp.ext fun x => by
  by_contra e
  exact e (aux a.support a h ht x (Finsupp.mem_support_iff.2 e))
end PadicSections.G.TraceMeansPart01
