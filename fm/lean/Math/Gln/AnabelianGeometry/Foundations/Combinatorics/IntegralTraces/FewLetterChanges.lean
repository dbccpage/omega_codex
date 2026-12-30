import Mathlib

namespace PadicSections
namespace G

def posWordsChanges {Sg : Type} [DecidableEq Sg] {K : ℕ} (w : Fin K → Sg) : ℕ :=
  ((Finset.univ : Finset (Fin K)).filter
    (fun i => ∃ h : i.val + 1 < K, w i ≠ w ⟨i.val + 1, h⟩)).card

structure PosWordsHyp (Sg : Type) [DecidableEq Sg] (L : (K : ℕ) → Finset (Fin K → Sg))
    (C : ℕ) : Prop where
  card_le : ∀ K, (L K).card ≤ C * (K + 1) ^ 2
  ext : ∀ (s K : ℕ) (e : Fin s ↪o Fin K), ∀ w ∈ L s, ∃ w' ∈ L K, w' ∘ e = w

def LogarithmicLetterChanges : Prop :=
  ∀ (Sg : Type) [DecidableEq Sg] (L : (K : ℕ) → Finset (Fin K → Sg)) (C : ℕ),
    PosWordsHyp Sg L C → ∃ A : ℕ, ∀ K, ∀ w ∈ L K, posWordsChanges w ≤ A * Nat.log 2 (K + 2)

def PosWordsSixLeaf : Prop :=
  ∀ (Sg : Type) [DecidableEq Sg] (L : (K : ℕ) → Finset (Fin K → Sg)) (C : ℕ),
    PosWordsHyp Sg L C →
    (∃ A : ℕ, ∀ K, ∀ w ∈ L K, posWordsChanges w ≤ A * Nat.log 2 (K + 2)) →
    ∀ w ∈ L 6, ¬ (w 0 ≠ w 1 ∧ w 2 ≠ w 3 ∧ w 4 ≠ w 5)

theorem posWords_six (hA : LogarithmicLetterChanges) (hB : PosWordsSixLeaf)
    (Sg : Type) [DecidableEq Sg] (L : (K : ℕ) → Finset (Fin K → Sg)) (C : ℕ)
    (h : PosWordsHyp Sg L C) : ∀ w ∈ L 6, ¬ (w 0 ≠ w 1 ∧ w 2 ≠ w 3 ∧ w 4 ≠ w 5) :=
  hB Sg L C h (hA Sg L C h)

end G
end PadicSections
