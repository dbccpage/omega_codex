import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.CyclotomicTwistNorm

theorem lt_card_iff {n : ℕ} (lam : Fin n → ℕ) (ha : Antitone lam) (j : ℕ) (l : Fin n) :
    l.val < (Finset.univ.filter fun l' => j < lam l').card ↔ j < lam l := by
  constructor
  · intro h
    by_contra hj
    push Not at hj
    have hsub : (Finset.univ.filter fun l' => j < lam l') ⊆ Finset.Iio l := by
      intro l' hl'
      rw [Finset.mem_filter] at hl'
      rw [Finset.mem_Iio]
      by_contra hl
      push Not at hl
      exact absurd (lt_of_lt_of_le hl'.2 (ha hl)) (not_lt.2 hj)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have hsub : Finset.Iic l ⊆ (Finset.univ.filter fun l' => j < lam l') := by
      intro l' hl'
      rw [Finset.mem_Iic] at hl'
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, lt_of_lt_of_le h (ha hl')⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

theorem card_lt_fin (K m : ℕ) (h : m ≤ K) : (Finset.univ.filter fun j : Fin K => j.val < m).card = m := by
  have e : (Finset.univ.filter fun j : Fin K => j.val < m).map Fin.valEmbedding = Finset.range m := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hx
      exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, e, Finset.card_range]

theorem steps_exist {T : Type} [Fintype T] [DecidableEq T] (n K : ℕ) (lam : T → Fin n → ℕ)
    (hanti : ∀ τ, Antitone (lam τ)) (hK : ∀ τ l, lam τ l ≤ K) :
    ∃ (N : ℕ) (st : Fin N → T × ℕ),
      (∀ τ (l : Fin n), (Finset.univ.filter fun i => (st i).1 = τ ∧ l.val < (st i).2).card = lam τ l) ∧
      (∀ i j, i < j → (st i).1 = (st j).1 → (st j).2 ≤ (st i).2) := by
  classical
  let e := Fintype.equivFin T
  let a : T → ℕ → ℕ := fun τ j => (Finset.univ.filter fun l => j < lam τ l).card
  let st : Fin (Fintype.card T * K) → T × ℕ := fun i =>
    (e.symm (finProdFinEquiv.symm i).1, a (e.symm (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2)
  refine ⟨Fintype.card T * K, st, fun τ l => ?_, fun i j hij hτ => ?_⟩
  ·
    have h1 : (Finset.univ.filter fun i => (st i).1 = τ ∧ l.val < (st i).2) =
        ((Finset.univ.filter fun j : Fin K => j.val < lam τ l).image fun j => finProdFinEquiv (e τ, j)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, st]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(finProdFinEquiv.symm i).2, ?_, ?_⟩
        · rw [h1] at h2
          exact (lt_card_iff (lam τ) (hanti τ) _ l).1 h2
        · subst h1
          rw [Equiv.apply_symm_apply]
          exact finProdFinEquiv.apply_symm_apply i
      · rintro ⟨j, hj, hji⟩
        subst hji
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact ⟨rfl, (lt_card_iff _ (hanti τ) j l).2 hj⟩
    have hinj : Function.Injective fun j : Fin K => finProdFinEquiv (e τ, j) := fun x y hxy => by
      have := finProdFinEquiv.injective hxy
      simpa using this
    rw [h1, Finset.card_image_of_injective _ hinj]
    exact card_lt_fin K (lam τ l) (hK τ l)
  ·
    have e1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 := e.symm.injective hτ
    have hle : (finProdFinEquiv.symm i).2 < (finProdFinEquiv.symm j).2 := by
      have hi := finProdFinEquiv.apply_symm_apply i
      have hj := finProdFinEquiv.apply_symm_apply j
      rw [Fin.lt_def] at hij ⊢
      rw [← hi, ← hj, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val, e1] at hij
      omega
    show a _ _ ≤ a _ _
    rw [← e1]
    apply Finset.card_le_card
    intro l hl
    rw [Finset.mem_filter] at hl ⊢
    exact ⟨hl.1, lt_trans (by exact_mod_cast hle) hl.2⟩

theorem map_rev {n : ℕ} {α : Type} (g : Fin n → α) :
    (Finset.univ.val.map fun l => g (Fin.rev l)) = Finset.univ.val.map g := by
  have h : (Finset.univ.map Fin.revPerm.toEmbedding) = (Finset.univ : Finset (Fin n)) := Finset.map_univ_equiv _
  conv_rhs => rw [← h]
  rw [Finset.map_val, Multiset.map_map]
  rfl

end ArtinAllFieldsProofs.CyclotomicTwistNorm
