import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.OpenCell.Entries

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorOpenCell
open GeneralLinearForms.SpinorDefinitions

variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

theorem vecMul_generator_mul_generator_apply (q : Fin (2 ^ n) → R) {a b : Fin n} (hab : a < b) (C : Finset (Fin n)) (hC : C.card ≤ 2) :
    (q ᵥ* (fM R a * fM R b)) (ix n C) = if C = {a, b} then q (ix n ∅) else 0 := by
  rw [← vecMul_vecMul, vf]
  by_cases hC2 : C = {a, b}
  · subst hC2
    have e1 : ({a, b} : Finset (Fin n)).erase b = {a} := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact h2
        · exact absurd h2 h1
      · rintro rfl; exact ⟨hab.ne, Or.inl rfl⟩
    rw [if_pos rfl, if_pos (by simp), e1, vf, if_pos (Finset.mem_singleton_self a),
      Finset.erase_singleton]
    simp [Finset.filter_singleton, not_lt.2 hab.le]
  · rw [if_neg hC2]
    split_ifs with hb
    · rw [vf, if_neg, mul_zero]
      intro ha
      apply hC2
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_of_mem_erase ha
        · exact hb
      · rw [Finset.card_pair hab.ne]; exact hC
    · rfl

theorem step (hff : ∀ i : Fin n, fM R i * fM R i = 0) (q : Fin (2 ^ n) → R) (α : RadicalRoot d n) (c : R)
    (C : Finset (Fin n)) (hC : C.card ≤ 2) :
    (q ᵥ* (1 + c • (fM R α.1.1 * fM R α.1.2))) (ix n C) =
      q (ix n C) + if C = {α.1.1, α.1.2} ∧ α.1.1 < α.1.2 then c * q (ix n ∅) else 0 := by
  rw [vecMul_add, vecMul_one, vecMul_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  rcases α.2 with h | ⟨h, _⟩
  · rw [vecMul_generator_mul_generator_apply q h C hC]
    by_cases hC2 : C = {α.1.1, α.1.2} <;> simp [hC2, h]
  · rw [h, hff, vecMul_zero]; simp

theorem entry_mul_list_prod_root_elements (hff : ∀ i : Fin n, fM R i * fM R i = 0) (y : RadicalRoot d n → R) (l : List (RadicalRoot d n))
    (hl : l.Nodup) (q : Fin (2 ^ n) → R) (C : Finset (Fin n)) (hC : C.card ≤ 2) :
    (q ᵥ* (l.map fun α => 1 + y α • (fM R α.1.1 * fM R α.1.2)).prod) (ix n C) =
      q (ix n C) + ∑ α ∈ l.toFinset,
        if C = {α.1.1, α.1.2} ∧ α.1.1 < α.1.2 then y α * q (ix n ∅) else 0 := by
  induction l generalizing q with
  | nil => simp
  | cons α l ih =>
    have hn := List.nodup_cons.1 hl
    rw [List.map_cons, List.prod_cons, ← vecMul_vecMul, ih hn.2, step hff _ α _ C hC,
      step hff _ α _ ∅ (by simp), List.toFinset_cons,
      Finset.sum_insert (by simpa using hn.1)]
    have : ¬ ((∅ : Finset (Fin n)) = {α.1.1, α.1.2} ∧ α.1.1 < α.1.2) := fun h =>
      Finset.insert_ne_empty _ _ h.1.symm
    rw [if_neg this, add_zero, add_assoc]

theorem pair_eq {a b c e : Fin n} (h1 : a < b) (h2 : c < e)
    (h : ({a, b} : Finset (Fin n)) = {c, e}) : a = c ∧ b = e := by
  have ha : a ∈ ({c, e} : Finset (Fin n)) := by rw [← h]; simp
  have hb : b ∈ ({c, e} : Finset (Fin n)) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl
  · rcases hb with rfl | rfl
    · exact absurd h1 (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
  · rcases hb with rfl | rfl
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd h1 (lt_irrefl _)

theorem sum_pair (y : RadicalRoot d n → R) (w : R) {a b : Fin n} (hab : a < b) :
    (∑ α : RadicalRoot d n, if ({a, b} : Finset (Fin n)) = {α.1.1, α.1.2} ∧ α.1.1 < α.1.2 then y α * w
      else 0) = y ⟨(a, b), .inl hab⟩ * w := by
  rw [Finset.sum_eq_single ⟨(a, b), .inl hab⟩]
  · rw [if_pos ⟨rfl, hab⟩]
  · intro β _ hβ
    rw [if_neg]
    rintro ⟨h1, h2⟩
    obtain ⟨e1, e2⟩ := pair_eq hab h2 h1
    exact hβ (Subtype.ext (Prod.ext e1.symm e2.symm))
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sum_small (y : RadicalRoot d n → R) (w : R) (C : Finset (Fin n)) (hC : C.card ≤ 1) :
    (∑ α : RadicalRoot d n, if C = {α.1.1, α.1.2} ∧ α.1.1 < α.1.2 then y α * w else 0) = 0 := by
  refine Finset.sum_eq_zero fun α _ => if_neg ?_
  rintro ⟨h1, h2⟩
  rw [h1, Finset.card_pair h2.ne] at hC
  omega

theorem vlc (q : Fin (2 ^ n) → R) (γ : Fin n → SpinorMatrix R n) (s : Fin n → R) :
    q ᵥ* lc γ s = ∑ i, s i • (q ᵥ* γ i) := by
  rw [lc, vecMul_sum]; simp only [vecMul_smul]

theorem short (q : Fin (2 ^ n) → R) (s : Fin n → R) :
    (q ᵥ* (1 - lc (fM R) s * pM R n)) (ix n ∅) = q (ix n ∅) ∧
    ∀ m, (q ᵥ* (1 - lc (fM R) s * pM R n)) (ix n {m}) = q (ix n {m}) + s m * q (ix n ∅) := by
  have key : ∀ C, (q ᵥ* (1 - lc (fM R) s * pM R n)) (ix n C) =
      q (ix n C) - (∑ i, s i * (q ᵥ* fM R i) (ix n C)) * (-1) ^ C.card := by
    intro C
    rw [vecMul_sub, vecMul_one, ← vecMul_vecMul, pM, Pi.sub_apply, vecMul_diagonal, vlc,
      Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply]
  refine ⟨by rw [key]; simp [vf], fun m => ?_⟩
  rw [key, Finset.sum_eq_single m]
  · rw [vf, if_pos (Finset.mem_singleton_self m), Finset.erase_singleton]
    simp only [Finset.filter_empty, Finset.card_empty, pow_zero, one_mul, Finset.card_singleton,
      pow_one]
    ring
  · intro i _ hi; rw [vf, if_neg (by simpa using hi), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end GeneralLinearForms.Proofs₂.SpinorOpenCell
