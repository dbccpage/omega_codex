import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.Statement

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem exists_pow_near_one_of_norm_eq_one (l : ℕ) [Fact l.Prime] (b : PadicAlgCl l) (hb : ‖b‖ = 1) :
    ∃ r : ℕ, 0 < r ∧ ‖b ^ r - 1‖ < 1 := by
  let L := IntermediateField.adjoin ℚ_[l] ({b} : Set (PadicAlgCl l))
  have : FiniteDimensional ℚ_[l] L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral b)
  let V : Submodule ℚ_[l] (PadicAlgCl l) := L.toSubalgebra.toSubmodule
  have : FiniteDimensional ℚ_[l] V := (inferInstance : FiniteDimensional ℚ_[l] L)
  have : ProperSpace V := FiniteDimensional.proper ℚ_[l] V
  have hbL : b ∈ L := IntermediateField.subset_adjoin ℚ_[l] _ (Set.mem_singleton b)
  have hmem : ∀ n : ℕ, b ^ n ∈ V := fun n => Subalgebra.pow_mem L.toSubalgebra hbL n
  let u : ℕ → V := fun n => ⟨b ^ n, hmem n⟩
  have hu : ∀ n, u n ∈ Metric.closedBall (0 : V) 1 := by
    intro n
    simp [u, Metric.mem_closedBall, norm_pow, hb]
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : V) 1).tendsto_subseq hu
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq 1 one_pos
  have h1 := hN (N + 1) (Nat.le_succ N) N le_rfl
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  refine ⟨φ (N + 1) - φ N, Nat.sub_pos_of_lt hlt, ?_⟩
  have hd : dist (u (φ (N + 1))) (u (φ N)) = ‖b ^ φ (N + 1) - b ^ φ N‖ := by
    rw [dist_eq_norm]; rfl
  have he : b ^ φ (N + 1) - b ^ φ N = b ^ φ N * (b ^ (φ (N + 1) - φ N) - 1) := by
    rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
  simp only [Function.comp] at h1
  rw [hd, he, norm_mul, norm_pow, hb, one_pow, one_mul] at h1
  exact h1

theorem unitHasPowerNearOne_holds : UnitHasPowerNearOne := fun l _ b hb => exists_pow_near_one_of_norm_eq_one l b hb

end FunctionFieldLFunctionRoots
end G
end PadicSections
