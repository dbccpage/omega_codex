import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.GenericDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CochainLinearForms
open Module

variable {k Γ : Type} [Field k] {N : ℕ}

def cochainsVanishingFrom (n : ℕ) : Submodule k (Γ → Fin N → k) where
  carrier := {z | ∀ g (l : Fin N), n ≤ l.val → z g l = 0}
  add_mem' {a b} ha hb g l h := by simp [ha g l h, hb g l h]
  zero_mem' _ _ _ := rfl
  smul_mem' c a ha g l h := by simp [ha g l h]

theorem mem_cochainsVanishingFrom {n : ℕ} {z : Γ → Fin N → k} : z ∈ (cochainsVanishingFrom n : Submodule k (Γ → Fin N → k)) ↔ ∀ g (l : Fin N), n ≤ l.val → z g l = 0 :=
  Iff.rfl

def coordL (j : Fin N) : (Γ → Fin N → k) →ₗ[k] (Γ → k) where
  toFun z g := z g j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordL_apply (j : Fin N) (z : Γ → Fin N → k) : coordL j z = fun g => z g j := rfl

theorem cochainsVanishingFrom_zero : (cochainsVanishingFrom 0 : Submodule k (Γ → Fin N → k)) = ⊥ := by
  ext z
  rw [mem_cochainsVanishingFrom, Submodule.mem_bot]
  constructor
  · intro h; funext g l; exact h g l (Nat.zero_le _)
  · rintro rfl g l _; rfl

theorem cochainsVanishingFrom_top : (cochainsVanishingFrom N : Submodule k (Γ → Fin N → k)) = ⊤ := by
  ext z
  rw [mem_cochainsVanishingFrom]
  simp only [Submodule.mem_top, iff_true]
  intro g l h; exact absurd l.isLt (by omega)

theorem finrank_step (W : Submodule k (Γ → Fin N → k)) [FiniteDimensional k W] (j : Fin N) :
    finrank k ↥(W ⊓ cochainsVanishingFrom (j.val + 1)) = finrank k ↥(W ⊓ cochainsVanishingFrom j.val) + finrank k ↥((W ⊓ cochainsVanishingFrom (j.val + 1)).map (coordL j)) := by
  set S := W ⊓ cochainsVanishingFrom (j.val + 1) with hS
  let φ := (coordL (k := k) (Γ := Γ) j).comp S.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have hr : LinearMap.range φ = S.map (coordL j) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hk : (LinearMap.ker φ).map S.subtype = W ⊓ cochainsVanishingFrom j.val := by
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_ker, φ, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mem_inf, mem_cochainsVanishingFrom]
    constructor
    · rintro ⟨⟨x, hx⟩, h0, rfl⟩
      rw [hS, Submodule.mem_inf, mem_cochainsVanishingFrom] at hx
      refine ⟨hx.1, fun g l hl => ?_⟩
      rcases Nat.lt_or_ge j.val l.val with h | h
      · exact hx.2 g l h
      · have : l = j := Fin.ext (by omega)
        subst this
        exact congrFun h0 g
    · intro hz
      refine ⟨⟨z, ?_⟩, funext fun g => hz.2 g _ le_rfl, rfl⟩
      rw [hS, Submodule.mem_inf, mem_cochainsVanishingFrom]
      exact ⟨hz.1, fun g l hl => hz.2 g l (by omega)⟩
  have hk' : finrank k ↥(LinearMap.ker φ) = finrank k ↥(W ⊓ cochainsVanishingFrom j.val) := by
    rw [← hk]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ S.injective_subtype _)).trans rfl
  rw [← hr, ← hk', add_comm]
  exact h1.symm

theorem finrank_filt (W : Submodule k (Γ → Fin N → k)) [FiniteDimensional k W] :
    ∀ n ≤ N, finrank k ↥(W ⊓ cochainsVanishingFrom n) = ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < n),
      finrank k ↥((W ⊓ cochainsVanishingFrom (j.val + 1)).map (coordL j)) := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [cochainsVanishingFrom_zero, inf_bot_eq, finrank_bot]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    simp at hj
  | succ n ih =>
    intro hn
    have e := finrank_step W ⟨n, by omega⟩
    simp only at e
    rw [e, ih (by omega)]
    have : (Finset.univ.filter fun j : Fin N => j.val < n + 1) = insert ⟨n, by omega⟩ (Finset.univ.filter fun j : Fin N => j.val < n) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [this, Finset.sum_insert (by simp), add_comm]

theorem graded_le (W : Submodule k (Γ → Fin N → k)) [FiniteDimensional k W] (i : Fin N) (L : ℕ)
    (low : ∀ j : Fin N, j ≠ i → L ≤ finrank k ↥((W ⊓ cochainsVanishingFrom (j.val + 1)).map (coordL j))) :
    finrank k ↥((W ⊓ cochainsVanishingFrom (i.val + 1)).map (coordL i)) + (N - 1) * L ≤ finrank k W := by
  have h := finrank_filt W N le_rfl
  rw [cochainsVanishingFrom_top, inf_top_eq] at h
  have hf : (Finset.univ.filter fun j : Fin N => j.val < N) = Finset.univ := by
    ext j; simp
  rw [hf, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  rw [h]
  refine Nat.add_le_add_left ?_ _
  have hc : (Finset.univ.erase i).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [← hc, ← smul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ fun j hj => low j (Finset.ne_of_mem_erase hj)

end ArtinAllFieldsProofs.CochainLinearForms
