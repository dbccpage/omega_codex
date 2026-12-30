import Gln.AnabelianGeometry.Foundations.Combinatorics.SubmoduleMobius.GaussBinomial
noncomputable section
open Classical Module
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

theorem subspace_moebius_sum_holds : SubspaceSumOverFiniteField := by
  intro k V _ _ _ _ _ _
  have : Finite V := Module.finite_of_finite k
  haveI := Fintype.ofFinite V
  haveI := Fintype.ofFinite (Submodule k V)
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨φ, hφx⟩ : ∃ φ : V →ₗ[k] k, φ x ≠ 0 := by
    by_contra h
    push Not at h
    exact hx ((Module.forall_dual_apply_eq_zero_iff k x).1 h)
  have hφ : φ ≠ 0 := fun h => hφx (by simp [h])
  have hH := finrank_ker_add_one φ hφ
  set H := LinearMap.ker φ with hHd
  haveI := Fintype.ofFinite (Submodule k H)
  have hS := finsum_moebiusWeight_eq_prod (k := k) (finrank k H) H rfl (Nat.card k : ℚ)
  rw [finsum_eq_sum_of_fintype] at hS ⊢
  apply @Int.cast_injective ℚ
  push_cast
  set q : ℚ := (Nat.card k : ℚ) with hqd
  let F : ℕ → ℚ := fun m => (-1) ^ m * q ^ m.choose 2 * (m : ℚ)
  have sp : ∑ W : Submodule k V, F (finrank k (V ⧸ W))
      = ∑ W : Submodule k V, (if W ≤ H then F (finrank k (V ⧸ W)) else 0)
        + ∑ W : Submodule k V, (if W ≤ H then 0 else F (finrank k (V ⧸ W))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun W _ => by split_ifs <;> simp
  rw [sum_submodule_hyperplane_recursion φ hφ F, ← Finset.sum_add_distrib] at sp
  have hc : ∀ U : Submodule k V, ((if U ≤ H then F (finrank k (V ⧸ U)) else 0)
      + if U ≤ H then q ^ (finrank k (V ⧸ U) - 1) * F (finrank k (V ⧸ U) - 1) else 0)
      = -(if U ≤ H then MoebiusWeight k q (finrank k (V ⧸ U) - 1) else 0) := by
    intro U
    split_ifs with hU
    · have r3 := Submodule.finrank_quotient_add_finrank U
      have r6 := Submodule.finrank_mono hU
      obtain ⟨c, hc⟩ : ∃ c, finrank k (V ⧸ U) = c + 1 := ⟨finrank k (V ⧸ U) - 1, by omega⟩
      rw [hc, Nat.add_sub_cancel]
      simp only [MoebiusWeight, F]
      rw [Nat.choose_succ_succ' c 1, Nat.choose_one_right]
      push_cast
      simp only [pow_add, pow_succ]
      ring
    · simp
  have sp2 : ∑ W : Submodule k V, F (finrank k (V ⧸ W))
      = -∑ U : Submodule k V, (if U ≤ H then MoebiusWeight k q (finrank k (V ⧸ U) - 1) else 0) :=
    sp.trans ((Finset.sum_congr rfl fun U _ => hc U).trans (Finset.sum_neg_distrib _))
  rw [sum_submodule_le_hyperplane H (fun m => MoebiusWeight k q m) hH, hS] at sp2
  have e : ∀ W : Submodule k V, (-1 : ℚ) ^ finrank k (V ⧸ W) * q ^ (finrank k (V ⧸ W)).choose 2
      * (finrank k (V ⧸ W) : ℚ) = F (finrank k (V ⧸ W)) := fun W => rfl
  simp only [e]
  rw [sp2, neg_neg, Finset.prod_Ico_eq_prod_range, ← hH, Nat.add_sub_cancel]
  exact Finset.prod_congr rfl fun i _ => by rw [add_comm, pow_succ]
