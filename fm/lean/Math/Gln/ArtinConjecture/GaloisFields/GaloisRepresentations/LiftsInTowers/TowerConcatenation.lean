import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.B3pre2

theorem tower_mono {p : ℕ} {T T' : Finset ℕ} {Fs F0 : Fld} {m : ℕ} {t : ℕ → Fld}
    (h : Tower p T T' Fs F0 m t) : ∀ i ≤ m, F0 ≤ t i := by
  intro i
  induction i with
  | zero => intro _; rw [h.1]
  | succ i ih =>
    intro hi
    exact (ih (by omega)).trans (h.2 i (by omega)).1.1

def cat (m : ℕ) (t t' : ℕ → Fld) : ℕ → Fld := fun i => if i ≤ m then t i else t' (i - m)

theorem tower_cat {p : ℕ} {T T' : Finset ℕ} {Fs F0 : Fld} {m m' : ℕ} {t t' : ℕ → Fld}
    (h : Tower p T T' Fs F0 m t) (h' : Tower p T T' (Fs ⊔ t m) (t m) m' t') :
    Tower p T T' Fs F0 (m + m') (cat m t t') ∧ cat m t t' (m + m') = t' m' := by
  have hmono := tower_mono h'
  refine ⟨⟨by simp [cat, h.1], fun i hi => ?_⟩, ?_⟩
  · by_cases him : i < m
    · have e1 : cat m t t' i = t i := by simp [cat, show i ≤ m by omega]
      have e2 : cat m t t' (i + 1) = t (i + 1) := by simp [cat, show i + 1 ≤ m by omega]
      rw [e1, e2]; exact h.2 i him
    · have e1 : cat m t t' i = t' (i - m) := by
        by_cases hi0 : i = m
        · subst hi0; simp [cat, h'.1]
        · simp [cat, show ¬ i ≤ m by omega]
      have e2 : cat m t t' (i + 1) = t' (i - m + 1) := by
        simp only [cat, show ¬ i + 1 ≤ m by omega, if_false]; congr 1; omega
      have hs := h'.2 (i - m) (by omega)
      have hle : t m ≤ t' (i - m) := hmono (i - m) (by omega)
      rw [e1, e2]
      have : Fs ⊔ t m ⊔ t' (i - m) = Fs ⊔ t' (i - m) := by
        rw [sup_assoc, sup_eq_right.mpr hle]
      rw [this] at hs; exact hs
  · by_cases hm : m' = 0
    · subst hm; simp [cat, h'.1]
    · simp [cat, show ¬ m + m' ≤ m by omega]

end ArtinGaloisProofs.B3pre2
