import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.MoebiusFunction
noncomputable section
open Classical Module
namespace PadicSections.G.FunctionFieldLanglands.SymmetricFunctionAlgebra
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

private theorem cnt [Finite k] [Fintype V] [Module.Finite k V] (φ : V →ₗ[k] k) (W : Submodule k V)
    (h : ¬ W ≤ LinearMap.ker φ) :
    (Finset.univ.filter fun y => φ y = 1 ∧ y ∈ W).card
      = Nat.card k ^ finrank k ↥(W ⊓ LinearMap.ker φ) := by
  obtain ⟨x, hx, hx0⟩ := SetLike.not_le_iff_exists.1 h
  obtain ⟨y, hy, hy1⟩ : ∃ y ∈ W, φ y = 1 :=
    ⟨(φ x)⁻¹ • x, W.smul_mem _ hx, by rw [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hx0⟩
  rw [← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_nbij' (· - y) (· + y) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
    exact ⟨W.sub_mem hz.2 hy, by simp [hz.1, hy1]⟩
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
    have : φ z = 0 := hz.2
    exact ⟨by simp [this, hy1], W.add_mem hz.1 hy⟩
  · intro z _; simp
  · intro z _; simp

private theorem isCompl_span_singleton_ker (φ : V →ₗ[k] k) (y : V) (hy : φ y = 1) : IsCompl (k ∙ y) (LinearMap.ker φ) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx h
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have : a = 0 := by simpa [hy] using h
    simp [this]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    exact Submodule.mem_sup.2 ⟨φ x • y, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y),
      x - φ x • y, by simp [hy], by simp⟩

private theorem rk [Module.Finite k V] (φ : V →ₗ[k] k) (y : V) (hy : φ y = 1) (U : Submodule k V)
    (hU : U ≤ LinearMap.ker φ) : finrank k ↥(U ⊔ k ∙ y) = finrank k U + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U (k ∙ y)
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  rw [((isCompl_span_singleton_ker φ y hy).disjoint.symm.mono_left hU).eq_bot, finrank_bot, finrank_span_singleton hy0] at h
  exact h

theorem subspaceMoebiusSum_holds : SubspaceMoebiusSum := by
  intro k V _ _ _ _ _ _
  have : Finite V := Module.finite_of_finite k
  have := Fintype.ofFinite V
  have := Fintype.ofFinite (Submodule k V)
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨φ, hφ⟩ : ∃ φ : V →ₗ[k] k, φ x ≠ 0 := by
    by_contra h
    push Not at h
    exact hx ((Module.forall_dual_apply_eq_zero_iff k x).1 h)
  have hT : ¬ (⊤ : Submodule k V) ≤ LinearMap.ker φ := fun h => hφ (h Submodule.mem_top)
  set H := LinearMap.ker φ with hH
  have hq : (Nat.card k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  set q : ℚ := (Nat.card k : ℚ) with hqd
  let w : Submodule k V → ℚ := fun W => (-1) ^ finrank k (V ⧸ W) * q ^ (finrank k (V ⧸ W)).choose 2
  rw [finsum_eq_sum_of_fintype]
  have goal : ∑ W, w W = 0 := by
    have e1 : ∀ W, (if W ≤ H then 0 else w W)
        = ∑ y, if φ y = 1 ∧ y ∈ W then w W / q ^ finrank k ↥(W ⊓ H) else 0 := by
      intro W
      split_ifs with h
      · refine (Finset.sum_eq_zero fun y _ => if_neg fun hy => ?_).symm
        have : φ y = 0 := h hy.2
        simp [this] at hy
      · rw [← Finset.sum_filter, Finset.sum_const, cnt φ W h, nsmul_eq_mul]
        push_cast
        rw [mul_div_cancel₀ _ (pow_ne_zero _ hq)]
    have e2 : ∀ y, (∑ W, if φ y = 1 ∧ y ∈ W then w W / q ^ finrank k ↥(W ⊓ H) else 0)
        = if φ y = 1 ∧ y ∈ (⊤ : Submodule k V) then
          -(∑ U, if U ≤ H then w U else 0) / q ^ finrank k H else 0 := by
      intro y
      by_cases hy : φ y = 1
      swap
      · simp [hy]
      have hc := isCompl_span_singleton_ker φ y hy
      have hi : ∀ U, U ≤ H → (U ⊔ k ∙ y) ⊓ H = U := fun U hU => by
        rw [sup_inf_assoc_of_le _ hU, hc.inf_eq_bot, sup_bot_eq]
      rw [if_pos ⟨hy, trivial⟩, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_neg_distrib,
        Finset.sum_div]
      symm
      refine Finset.sum_nbij' (fun U => U ⊔ k ∙ y) (fun W => W ⊓ H) ?_ ?_ ?_ ?_ ?_
      all_goals
        intro U hU
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
      · exact ⟨hy, Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)⟩
      · exact inf_le_right
      · exact hi U hU
      · rw [inf_sup_assoc_of_le _ ((Submodule.span_singleton_le_iff_mem _ _).2 hU.2),
          hc.symm.sup_eq_top, inf_top_eq]
      · rw [hi U hU]
        have r1 := rk φ y hy U hU
        have r2 := rk φ y hy H le_rfl
        rw [hc.symm.sup_eq_top, finrank_top] at r2
        have r3 := Submodule.finrank_quotient_add_finrank U
        have r4 := Submodule.finrank_quotient_add_finrank (U ⊔ k ∙ y)
        simp only [w]
        generalize finrank k (V ⧸ (U ⊔ k ∙ y)) = c at *
        have r5 : finrank k (V ⧸ U) = c + 1 := by omega
        have r6 : finrank k H = c + finrank k U := by omega
        rw [r5, r6, Nat.choose_succ_succ' c 1, Nat.choose_one_right]
        simp only [pow_add]
        field_simp
    have e3 : ∑ W, (if W ≤ H then 0 else w W) = -(∑ U, if U ≤ H then w U else 0) := by
      simp only [e1]
      rw [Finset.sum_comm]
      simp only [e2]
      rw [← Finset.sum_filter, Finset.sum_const, cnt φ ⊤ hT, nsmul_eq_mul, top_inf_eq]
      push_cast
      rw [mul_div_cancel₀ _ (pow_ne_zero _ hq)]
    rw [← add_eq_zero_iff_eq_neg, ← Finset.sum_add_distrib] at e3
    rw [← e3]
    exact Finset.sum_congr rfl fun W _ => by split_ifs <;> simp
  simp only [w, hqd] at goal
  exact_mod_cast goal
end PadicSections.G.FunctionFieldLanglands.SymmetricFunctionAlgebra
