import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialDescent.Wronskian

namespace AbsoluteGrothendieck.HolonomyTower.Desc
open AbsoluteGrothendieck.HolonomyTower
noncomputable section
variable {k : Type} [Field k] {E : k → k} {R : ℕ}

def conjugateSubspace (σ : k ≃+* k) (A : Submodule k (Fin R → k)) : Submodule k (Fin R → k) where
  carrier := {v | vectorMap σ v ∈ A}
  add_mem' := fun {a b} ha hb => by
    change vectorMap σ (a + b) ∈ A
    rw [vectorMap_add]; exact A.add_mem ha hb
  zero_mem' := by
    change vectorMap σ 0 ∈ A
    rw [vectorMap_zero]; exact A.zero_mem
  smul_mem' := fun c v hv => by
    change vectorMap σ (c • v) ∈ A
    rw [vectorMap_smul]; exact A.smul_mem _ hv

theorem mem_conjugateSubspace {σ : k ≃+* k} {A : Submodule k (Fin R → k)} {v : Fin R → k} :
    v ∈ conjugateSubspace σ A ↔ vectorMap σ v ∈ A := Iff.rfl

theorem pre_st {σ : k ≃+* k} (h : Comm E σ) {B : Matrix (Fin R) (Fin R) k} (hB : ∀ i j, σ (B i j) = B i j)
    {A : Submodule k (Fin R → k)} (hA : IsStableSubmodule₈ (nb E B) A) : IsStableSubmodule₈ (nb E B) (conjugateSubspace σ A) := fun v hv => by
  rw [mem_conjugateSubspace, ← connection_vectorMap h hB]
  exact hA _ hv

theorem pre_min {σ : k ≃+* k} (h : Comm E σ) {B : Matrix (Fin R) (Fin R) k} (hB : ∀ i j, σ (B i j) = B i j)
    {A : Submodule k (Fin R → k)} (hA : ∀ A0, IsStableSubmodule₈ (nb E B) A0 → A0 ≤ A → A0 = ⊥ ∨ A ≤ A0)
    (A0 : Submodule k (Fin R → k)) (h0 : IsStableSubmodule₈ (nb E B) A0) (hle : A0 ≤ conjugateSubspace σ A) : A0 = ⊥ ∨ conjugateSubspace σ A ≤ A0 := by
  have h1 : conjugateSubspace σ.symm A0 ≤ A := fun v hv => by
    have h2 := mem_conjugateSubspace.mp (hle (mem_conjugateSubspace.mp hv))
    rwa [vectorMap_vectorMap_symm] at h2
  rcases hA _ (pre_st (comm_ringEquiv_symm₂ h) (fun i j => fix_symm (hB i j)) h0) h1 with h2 | h2
  · left
    rw [Submodule.eq_bot_iff] at h2 ⊢
    intro v hv
    have h3 := h2 (vectorMap σ v) (by rw [mem_conjugateSubspace, vectorMap_symm_vectorMap]; exact hv)
    rw [← vectorMap_symm_vectorMap σ v, h3, vectorMap_zero]
  · right
    intro v hv
    have h3 := mem_conjugateSubspace.mp (h2 (mem_conjugateSubspace.mp hv))
    rwa [vectorMap_symm_vectorMap] at h3

theorem exists_stable_isCompl_of_iSup_simple {Θ : (Fin R → k) → (Fin R → k)} (h0 : Θ 0 = 0) (ha : ∀ v w, Θ (v + w) = Θ v + Θ w)
    {ι : Type} (S : ι → Submodule k (Fin R → k)) (hS : ∀ i, IsStableSubmodule₈ Θ (S i))
    (hm : ∀ i A0, IsStableSubmodule₈ Θ A0 → A0 ≤ S i → A0 = ⊥ ∨ S i ≤ A0) (htop : ⨆ i, S i = ⊤)
    (N : Submodule k (Fin R → k)) (hN : IsStableSubmodule₈ Θ N) : ∃ A', IsStableSubmodule₈ Θ A' ∧ IsCompl N A' := by
  obtain ⟨A', ⟨hA', hd⟩, hmax⟩ := (wellFounded_gt (α := Submodule k (Fin R → k))).has_min
    {A' | IsStableSubmodule₈ Θ A' ∧ N ⊓ A' = ⊥} ⟨⊥, st_bot h0, inf_bot_eq N⟩
  refine ⟨A', hA', disjoint_iff.mpr hd, codisjoint_iff.mpr ?_⟩
  rw [eq_top_iff, ← htop]
  refine iSup_le fun i => ?_
  rcases hm i _ (stable_inf_submodule (hS i) (stable_sup_of_additive ha hN hA')) inf_le_left with h | h
  · have h1 : N ⊓ (A' ⊔ S i) = ⊥ := by
      rw [Submodule.eq_bot_iff] at h hd ⊢
      rintro x ⟨hx, hx'⟩
      obtain ⟨a, ha1, p, hp, rfl⟩ := Submodule.mem_sup.mp hx'
      have h2 : p ∈ N ⊔ A' := by
        have h3 := Submodule.sub_mem _ (Submodule.mem_sup_left (T := A') hx) (Submodule.mem_sup_right ha1)
        simpa using h3
      have h4 := h p ⟨hp, h2⟩
      subst h4
      rw [add_zero] at hx ⊢
      exact hd a ⟨hx, ha1⟩
    have h5 := hmax (A' ⊔ S i) ⟨stable_sup_of_additive ha hA' (hS i), h1⟩
    have h6 : A' ⊔ S i = A' := by
      by_contra h7
      exact h5 (lt_of_le_of_ne le_sup_left (Ne.symm h7))
    exact (le_sup_right.trans h6.le).trans le_sup_right
  · exact h.trans inf_le_right

variable {Γ : Type} [Group Γ] {τ : Γ → (k ≃+* k)}

theorem stable_eq_bot_or_top_of_horizontal_scalar (hE : Der E) (hc : ∀ γ, Comm E (τ γ)) (hm : ∀ γ γ' a, τ (γ * γ') a = τ γ (τ γ' a))
    {B : Matrix (Fin R) (Fin R) k} (hB : ∀ γ i j, τ γ (B i j) = B i j)
    (hirr : ∀ W : Submodule k (Fin R → k), IsStableSubmodule₈ (nb E B) W → isGroupStableSubspace τ W → W = ⊥ ∨ W = ⊤)
    (hsc : ∀ P, isHorizontalMatrix E B P → ∃ x : k, ∀ v, P.mulVec v = x • v)
    (N : Submodule k (Fin R → k)) (hN : IsStableSubmodule₈ (nb E B) N) : N = ⊥ ∨ N = ⊤ := by
  by_cases hN0 : N = ⊥
  · exact Or.inl hN0
  right
  obtain ⟨A, ⟨hA, hA0⟩, hmin⟩ := (wellFounded_lt (α := Submodule k (Fin R → k))).has_min
    {A | IsStableSubmodule₈ (nb E B) A ∧ A ≠ ⊥} ⟨N, hN, hN0⟩
  have hA1 : ∀ A0, IsStableSubmodule₈ (nb E B) A0 → A0 ≤ A → A0 = ⊥ ∨ A ≤ A0 := by
    intro A0 h1 h2
    by_cases h3 : A0 = ⊥
    · exact Or.inl h3
    · right
      by_contra h4
      exact hmin A0 ⟨h1, h3⟩ (lt_of_le_not_ge h2 h4)
  have hS : ∀ γ, IsStableSubmodule₈ (nb E B) (conjugateSubspace (τ γ) A) := fun γ => pre_st (hc γ) (hB γ) hA
  have htop : ⨆ γ, conjugateSubspace (τ γ) A = ⊤ := by
    refine (hirr _ ?_ ?_).resolve_left ?_
    · intro v hv
      induction hv using Submodule.iSup_induction' with
      | mem γ x hx => exact Submodule.mem_iSup_of_mem γ (hS γ x hx)
      | zero => rw [connection_zero hE]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [connection_add hE]; exact Submodule.add_mem _ hx hy
    · intro δ v hv
      induction hv using Submodule.iSup_induction' with
      | mem γ x hx =>
        refine Submodule.mem_iSup_of_mem (γ * δ⁻¹) ?_
        rw [mem_conjugateSubspace, ← vectorMap_mul hm, inv_mul_cancel_right]
        exact hx
      | zero => rw [vectorMap_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [vectorMap_add]; exact Submodule.add_mem _ hx hy
    · intro h
      apply hA0
      rw [eq_bot_iff, ← h]
      intro v hv
      refine Submodule.mem_iSup_of_mem 1 ?_
      rw [mem_conjugateSubspace, vectorMap_one hm]
      exact hv
  obtain ⟨A', hA', hcp⟩ := exists_stable_isCompl_of_iSup_simple (connection_zero hE B) (connection_add hE B) _ hS
    (fun γ => pre_min (hc γ) (hB γ) hA1) htop N hN
  obtain ⟨x, hx⟩ := hsc (LinearMap.toMatrix' (N.projection A' hcp)) (fun v => by
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    have h1 := hA' _ (Submodule.sub_projection_mem hcp v)
    rw [← Submodule.projection_apply_eq_zero_iff hcp, connection_sub hE, map_sub, sub_eq_zero,
      Submodule.projection_apply_of_mem_left hcp (hN _ (Submodule.projection_apply_mem hcp v))] at h1
    exact h1)
  simp only [LinearMap.toMatrix'_mulVec] at hx
  obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff N).mp hN0
  have hx1 : x = 1 := by
    have h1 := hx n
    rw [Submodule.projection_apply_of_mem_left hcp hn] at h1
    have h2 : (x - 1) • n = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hn0)
  rw [eq_top_iff]
  intro v _
  have h3 := Submodule.projection_apply_mem hcp v
  rwa [hx, hx1, one_smul] at h3

end
end AbsoluteGrothendieck.HolonomyTower.Desc
