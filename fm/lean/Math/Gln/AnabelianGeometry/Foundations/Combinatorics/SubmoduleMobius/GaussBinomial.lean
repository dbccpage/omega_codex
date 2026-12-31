import Gln.AnabelianGeometry.Foundations.Combinatorics.SubmoduleMobius.HyperplaneRecursion
noncomputable section
open Classical Module
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

def MoebiusWeight (k : Type) [Field k] (t : ℚ) (m : ℕ) : ℚ :=
  (-1) ^ m * (Nat.card k : ℚ) ^ m.choose 2 * t ^ m

theorem finsum_moebiusWeight_eq_prod {k : Type} [Field k] [Finite k] : ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module k V]
    [Module.Finite k V], finrank k V = n → ∀ t : ℚ,
    ∑ᶠ W : Submodule k V, MoebiusWeight k t (finrank k (V ⧸ W))
      = ∏ i ∈ Finset.range n, (1 - (Nat.card k : ℚ) ^ i * t) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hn t
    have hs : Subsingleton V := Module.finrank_zero_iff.mp hn
    rw [finsum_eq_single _ ⊥]
    · have r := Submodule.finrank_quotient_add_finrank (⊥ : Submodule k V)
      have : finrank k (V ⧸ (⊥ : Submodule k V)) = 0 := by omega
      simp [this, MoebiusWeight]
    · intro W hW
      exact absurd (eq_bot_iff.2 fun x _ => (Submodule.mem_bot k).2 (Subsingleton.elim x 0)) hW
  | succ n ih =>
    intro V _ _ _ hn t
    haveI : Finite V := Module.finite_of_finite k
    haveI := Fintype.ofFinite V
    haveI := Fintype.ofFinite (Submodule k V)
    have hpos : 0 < finrank k V := by rw [hn]; omega
    haveI : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    obtain ⟨φ, hφx⟩ : ∃ φ : V →ₗ[k] k, φ x ≠ 0 := by
      by_contra h
      push Not at h
      exact hx ((Module.forall_dual_apply_eq_zero_iff k x).1 h)
    have hφ : φ ≠ 0 := fun h => hφx (by simp [h])
    have hH := finrank_ker_add_one φ hφ
    set H := LinearMap.ker φ with hHd
    haveI := Fintype.ofFinite (Submodule k H)
    have ihH := ih H (by omega) ((Nat.card k : ℚ) * t)
    rw [finsum_eq_sum_of_fintype] at ihH ⊢
    have sp : ∑ W : Submodule k V, MoebiusWeight k t (finrank k (V ⧸ W))
        = ∑ W : Submodule k V, (if W ≤ H then MoebiusWeight k t (finrank k (V ⧸ W)) else 0)
          + ∑ W : Submodule k V, (if W ≤ H then 0 else MoebiusWeight k t (finrank k (V ⧸ W))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun W _ => by split_ifs <;> simp
    rw [sp, sum_submodule_hyperplane_recursion φ hφ (fun m => MoebiusWeight k t m), ← Finset.sum_add_distrib]
    have hc : ∀ U : Submodule k V, ((if U ≤ H then MoebiusWeight k t (finrank k (V ⧸ U)) else 0)
        + if U ≤ H then (Nat.card k : ℚ) ^ (finrank k (V ⧸ U) - 1)
          * MoebiusWeight k t (finrank k (V ⧸ U) - 1) else 0)
        = (1 - t) * (if U ≤ H then MoebiusWeight k ((Nat.card k : ℚ) * t) (finrank k (V ⧸ U) - 1)
          else 0) := by
      intro U
      split_ifs with hU
      · have r3 := Submodule.finrank_quotient_add_finrank U
        have r6 := Submodule.finrank_mono hU
        obtain ⟨c, hc⟩ : ∃ c, finrank k (V ⧸ U) = c + 1 := ⟨finrank k (V ⧸ U) - 1, by omega⟩
        rw [hc, Nat.add_sub_cancel]
        simp only [MoebiusWeight]
        rw [Nat.choose_succ_succ' c 1, Nat.choose_one_right]
        simp only [pow_add, pow_succ, mul_pow]
        ring
      · simp
    refine (Finset.sum_congr rfl fun U _ => hc U).trans ?_
    rw [← Finset.mul_sum, sum_submodule_le_hyperplane H (fun m => MoebiusWeight k ((Nat.card k : ℚ) * t) m) hH, ihH,
      Finset.prod_range_succ']
    simp only [pow_zero, one_mul, pow_succ]
    rw [mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by ring
