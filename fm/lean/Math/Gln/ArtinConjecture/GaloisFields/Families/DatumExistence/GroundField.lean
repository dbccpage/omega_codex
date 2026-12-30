import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.QuadraticCharacter
set_option autoImplicit false
open DworkFamily.St (Fld Qb AbsGaloisRat Gal)
open ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.F0_join

theorem gal_anti {A B : Fld} (h : A ≤ B) : Gal B ≤ Gal A :=
  IntermediateField.fixingSubgroup_antitone h

theorem tower_le {p : ℕ} {T T' : Finset ℕ} {Fs F0 : Fld} {m : ℕ} {t : ℕ → Fld}
    (h : Tower p T T' Fs F0 m t) : F0 ≤ t m := by
  obtain ⟨h0, hs⟩ := h
  have : ∀ i ≤ m, F0 ≤ t i := by
    intro i
    induction i with
    | zero => intro _; exact h0 ▸ le_rfl
    | succ i ih =>
      intro hi
      exact le_trans (ih (by omega)) (hs i (by omega)).1.1
  exact this m le_rfl

theorem ground_le {F Ω F' : Fld} (h : Ground F Ω F') : F ≤ F' := by
  obtain ⟨m, t, h0, hm, hs⟩ := h
  have : ∀ i ≤ m, F ≤ t i := by
    intro i
    induction i with
    | zero => intro _; exact h0 ▸ le_rfl
    | succ i ih =>
      intro hi
      obtain ⟨e, he⟩ := (hs i (by omega)).2
      exact le_trans (ih (by omega)) he.1
  exact hm ▸ this m le_rfl

theorem le_of_ground {F Ω F' : Fld} (hFΩ : F ≤ Ω) (h : Ground F Ω F') : F' ≤ Ω := by
  obtain ⟨m, t, h0, hm, hs⟩ := h
  rcases Nat.eq_zero_or_pos m with h' | h'
  · subst h'; rw [← hm, h0]; exact hFΩ
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [← hm]; exact (hs k (by omega)).1

end ArtinGaloisProofs.F0_join
