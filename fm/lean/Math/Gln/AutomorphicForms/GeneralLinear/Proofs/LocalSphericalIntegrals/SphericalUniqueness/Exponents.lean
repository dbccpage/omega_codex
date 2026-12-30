import Mathlib

open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalSphericalUniqueness

variable {n : ℕ}

def ind (I : Finset (Fin n)) : Fin n → ℤ := fun j => if j ∈ I then 1 else 0

theorem sq_sum (l : Fin n → ℤ) (I : Finset (Fin n)) :
    ∑ j, (l + ind I) j ^ 2 = ∑ j, l j ^ 2 + 2 * ∑ j ∈ I, l j + I.card := by
  have h : ∀ j, (l + ind I) j ^ 2 = l j ^ 2 + (2 * (if j ∈ I then l j else 0) + if j ∈ I then 1 else 0) := fun j => by
    simp only [Pi.add_apply, ind]; split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]; ring

theorem sum_ind (l : Fin n → ℤ) (I : Finset (Fin n)) : ∑ j, (l + ind I) j = ∑ j, l j + I.card := by
  simp only [Pi.add_apply, ind, Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem top (l : Fin n → ℤ) (I I0 : Finset (Fin n)) (h0 : ∀ j, 0 ≤ l j) (hoff : ∀ j ∉ I0, l j = 0) :
    ∑ j ∈ I, l j ≤ ∑ j ∈ I0, l j ∧ (∑ j ∈ I, l j = ∑ j ∈ I0, l j → ∀ j ∈ I0, j ∉ I → l j = 0) := by
  have e1 : ∑ j ∈ I ∩ I0, l j = ∑ j ∈ I, l j :=
    Finset.sum_subset Finset.inter_subset_left fun x hx hx' => hoff x fun h => hx' (Finset.mem_inter.2 ⟨hx, h⟩)
  have e2 := Finset.sum_sdiff (f := l) (Finset.inter_subset_right : I ∩ I0 ⊆ I0)
  have hnn : 0 ≤ ∑ j ∈ I0 \ (I ∩ I0), l j := Finset.sum_nonneg fun j _ => h0 j
  refine ⟨by linarith, fun heq j hj hjI => ?_⟩
  have hz : ∑ j ∈ I0 \ (I ∩ I0), l j = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h0 j).1 hz j
    (Finset.mem_sdiff.2 ⟨hj, fun h => hjI (Finset.mem_inter.1 h).1⟩)

theorem swp (s : (Fin n → ℤ) → ℂ) (hsym : ∀ (σ : Equiv.Perm (Fin n)) l, s (l ∘ σ) = s l) (l : Fin n → ℤ)
    (I0 : Finset (Fin n)) (hoff : ∀ j ∉ I0, l j = 0) :
    ∀ m : ℕ, ∀ I : Finset (Fin n), (I \ I0).card = m → I.card = I0.card → (∀ j ∈ I0, j ∉ I → l j = 0) →
      s (l + ind I) = s (l + ind I0) := by
  intro m
  induction m with
  | zero =>
    intro I hm hc _
    have hsub : I ⊆ I0 := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hm)
    rw [Finset.eq_of_subset_of_card_le hsub hc.ge]
  | succ m ih =>
    intro I hm hc hin
    obtain ⟨b, hb⟩ : (I \ I0).Nonempty := Finset.card_pos.1 (by omega)
    have e1 := Finset.card_sdiff_add_card_inter I I0
    have e2 := Finset.card_sdiff_add_card_inter I0 I
    rw [Finset.inter_comm] at e2
    obtain ⟨a, ha⟩ : (I0 \ I).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨hbI, hbI0⟩ := Finset.mem_sdiff.1 hb
    obtain ⟨haI0, haI⟩ := Finset.mem_sdiff.1 ha
    have hab : a ≠ b := fun h => hbI0 (h ▸ haI0)
    set I' := insert a (I.erase b) with hI'
    have haE : a ∉ I.erase b := fun h => haI (Finset.mem_of_mem_erase h)
    have hc' : I'.card = I0.card := by
      rw [hI', Finset.card_insert_of_notMem haE, Finset.card_erase_of_mem hbI]
      have : 0 < I.card := Finset.card_pos.2 ⟨b, hbI⟩
      omega
    have hs' : I' \ I0 = (I \ I0).erase b := by
      ext j
      simp only [hI', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨h1 | ⟨h1, h2⟩, h3⟩
        · exact absurd (h1 ▸ haI0) h3
        · exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
    have hm' : (I' \ I0).card = m := by rw [hs', Finset.card_erase_of_mem hb, hm]; rfl
    have hin' : ∀ j ∈ I0, j ∉ I' → l j = 0 := fun j hj hj' => by
      apply hin j hj
      intro hjI
      apply hj'
      rw [hI', Finset.mem_insert, Finset.mem_erase]
      right; exact ⟨fun h => hbI0 (h ▸ hj), hjI⟩
    rw [← ih I' hm' hc' hin', ← hsym (Equiv.swap a b) (l + ind I)]
    congr 1
    funext j
    have hla : l a = 0 := hin a haI0 haI
    have hlb : l b = 0 := hoff b hbI0
    simp only [Function.comp_apply, Pi.add_apply, ind]
    by_cases hja : j = a
    · subst hja
      rw [Equiv.swap_apply_left, if_pos hbI, if_pos (Finset.mem_insert_self _ _), hla, hlb]
    by_cases hjb : j = b
    · subst hjb
      rw [Equiv.swap_apply_right, if_neg haI, if_neg, hla, hlb]
      rw [hI', Finset.mem_insert, Finset.mem_erase]; push Not; exact ⟨Ne.symm hab, fun h => absurd rfl h⟩
    rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
    have : j ∈ I ↔ j ∈ I' := by
      rw [hI', Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro h; exact Or.inr ⟨hjb, h⟩
      · rintro (h | ⟨-, h⟩); exact absurd h hja; exact h
    simp only [this]

end GeneralLinearForms.Proofs₂.LocalSphericalUniqueness
