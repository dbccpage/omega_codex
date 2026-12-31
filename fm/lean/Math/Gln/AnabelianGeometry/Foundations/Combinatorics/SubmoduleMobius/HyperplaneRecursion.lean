import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.OrbitSums
noncomputable section
open Classical Module
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

private theorem cnt {k V : Type} [Field k] [AddCommGroup V] [Module k V] [Finite k] [Fintype V]
    [Module.Finite k V] (φ : V →ₗ[k] k) (W : Submodule k V) (h : ¬ W ≤ LinearMap.ker φ) :
    (Finset.univ.filter fun y => φ y = 1 ∧ y ∈ W).card
      = Nat.card k ^ finrank k ↥(W ⊓ LinearMap.ker φ) := by
  obtain ⟨x, hx, hx0⟩ := SetLike.not_le_iff_exists.1 h
  obtain ⟨y, hy, hy1⟩ : ∃ y ∈ W, φ y = 1 :=
    ⟨(φ x)⁻¹ • x, W.smul_mem _ hx, by rw [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hx0⟩
  rw [← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_nbij' (· - y) (· + y) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
    exact ⟨W.sub_mem hz.2 hy, by simp [hz.1, hy1]⟩
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
    have : φ z = 0 := hz.2
    exact ⟨by simp [this, hy1], W.add_mem hz.1 hy⟩
  · intro z _; simp
  · intro z _; simp

private theorem isCompl_span_singleton_ker₂ {k V : Type} [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] k) (y : V)
    (hy : φ y = 1) : IsCompl (k ∙ y) (LinearMap.ker φ) := by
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

private theorem rk {k V : Type} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
    (φ : V →ₗ[k] k) (y : V) (hy : φ y = 1) (U : Submodule k V)
    (hU : U ≤ LinearMap.ker φ) : finrank k ↥(U ⊔ k ∙ y) = finrank k U + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U (k ∙ y)
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  rw [((isCompl_span_singleton_ker₂ φ y hy).disjoint.symm.mono_left hU).eq_bot, finrank_bot, finrank_span_singleton hy0] at h
  exact h

theorem exists_apply_eq_one_of_ne_zero {k V : Type} [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] k)
    (hφ : φ ≠ 0) : ∃ y, φ y = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ (LinearMap.ext h)
  exact ⟨(φ x)⁻¹ • x, by rw [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hx⟩

theorem finrank_ker_add_one {k V : Type} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
    (φ : V →ₗ[k] k) (hφ : φ ≠ 0) : finrank k ↥(LinearMap.ker φ) + 1 = finrank k V := by
  obtain ⟨y, hy⟩ := exists_apply_eq_one_of_ne_zero φ hφ
  have r := rk φ y hy _ le_rfl
  rw [sup_comm, (isCompl_span_singleton_ker₂ φ y hy).sup_eq_top, finrank_top] at r
  omega

theorem sum_submodule_hyperplane_recursion {k V : Type} [Field k] [AddCommGroup V] [Module k V] [Finite k] [Fintype V]
    [Fintype (Submodule k V)] [Module.Finite k V] (φ : V →ₗ[k] k) (hφ : φ ≠ 0) (F : ℕ → ℚ) :
    ∑ W : Submodule k V, (if W ≤ LinearMap.ker φ then 0 else F (finrank k (V ⧸ W)))
      = ∑ U : Submodule k V, if U ≤ LinearMap.ker φ then
          (Nat.card k : ℚ) ^ (finrank k (V ⧸ U) - 1) * F (finrank k (V ⧸ U) - 1) else 0 := by
  have hn := finrank_ker_add_one φ hφ
  obtain ⟨y0, hy0⟩ := exists_apply_eq_one_of_ne_zero φ hφ
  set H := LinearMap.ker φ with hH
  have hT : ¬ (⊤ : Submodule k V) ≤ H := by
    intro h
    have := h (Submodule.mem_top (x := y0))
    simp [hH, hy0] at this
  have hq : (Nat.card k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  set q : ℚ := (Nat.card k : ℚ) with hqd
  have e1 : ∀ W, (if W ≤ H then 0 else F (finrank k (V ⧸ W)))
      = ∑ y, if φ y = 1 ∧ y ∈ W then F (finrank k (V ⧸ W)) / q ^ finrank k ↥(W ⊓ H) else 0 := by
    intro W
    split_ifs with h
    · refine (Finset.sum_eq_zero fun y _ => if_neg fun hy => ?_).symm
      have : φ y = 0 := h hy.2
      simp [this] at hy
    · rw [← Finset.sum_filter, Finset.sum_const, cnt φ W h, nsmul_eq_mul]
      push_cast
      rw [mul_div_cancel₀ _ (pow_ne_zero _ hq)]
  have e2 : ∀ y, (∑ W, if φ y = 1 ∧ y ∈ W then F (finrank k (V ⧸ W)) / q ^ finrank k ↥(W ⊓ H) else 0)
      = if φ y = 1 ∧ y ∈ (⊤ : Submodule k V) then
        (∑ U, if U ≤ H then F (finrank k (V ⧸ U) - 1) / q ^ finrank k U else 0) else 0 := by
    intro y
    by_cases hy : φ y = 1
    swap
    · simp [hy]
    have hc := isCompl_span_singleton_ker₂ φ y hy
    have hi : ∀ U, U ≤ H → (U ⊔ k ∙ y) ⊓ H = U := fun U hU => by
      rw [sup_inf_assoc_of_le _ hU, hc.inf_eq_bot, sup_bot_eq]
    rw [if_pos ⟨hy, trivial⟩, ← Finset.sum_filter, ← Finset.sum_filter]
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
      have r3 := Submodule.finrank_quotient_add_finrank U
      have r4 := Submodule.finrank_quotient_add_finrank (U ⊔ k ∙ y)
      have r5 : finrank k (V ⧸ (U ⊔ k ∙ y)) = finrank k (V ⧸ U) - 1 := by omega
      rw [r5]
  have e3 : ∑ W, (if W ≤ H then 0 else F (finrank k (V ⧸ W)))
      = q ^ finrank k H * ∑ U, (if U ≤ H then F (finrank k (V ⧸ U) - 1) / q ^ finrank k U else 0) := by
    simp only [e1]
    rw [Finset.sum_comm]
    simp only [e2]
    rw [← Finset.sum_filter, Finset.sum_const, cnt φ ⊤ hT, nsmul_eq_mul, top_inf_eq]
    push_cast
    rfl
  rw [e3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  split_ifs with hU
  · have r3 := Submodule.finrank_quotient_add_finrank U
    have r6 := Submodule.finrank_mono hU
    have r7 : finrank k H = finrank k U + (finrank k (V ⧸ U) - 1) := by omega
    rw [r7, pow_add]
    field_simp
  · simp

theorem sum_submodule_le_hyperplane {k V : Type} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
    [Fintype (Submodule k V)] (H : Submodule k V) [Fintype (Submodule k H)] (G : ℕ → ℚ)
    (hH : finrank k H + 1 = finrank k V) :
    ∑ U : Submodule k V, (if U ≤ H then G (finrank k (V ⧸ U) - 1) else 0)
      = ∑ U : Submodule k H, G (finrank k (H ⧸ U)) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun U => U.comap H.subtype) (fun U => U.map H.subtype) ?_ ?_ ?_ ?_ ?_
  · intro U _; simp
  · intro U _; simp [Submodule.map_subtype_le]
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hU]
  · intro U _
    exact Submodule.comap_map_eq_of_injective H.injective_subtype U
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    have e := Submodule.finrank_map_subtype_eq H (U.comap H.subtype)
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hU] at e
    have r1 := Submodule.finrank_quotient_add_finrank U
    have r2 := Submodule.finrank_quotient_add_finrank (U.comap H.subtype)
    congr 1
    omega
