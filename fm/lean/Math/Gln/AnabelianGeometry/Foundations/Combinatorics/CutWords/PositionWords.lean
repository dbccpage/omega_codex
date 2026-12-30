import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PositionWordConcatenation

variable {α : Type}

open Classical in
def wordAtPosition {J : ℕ} (q ℓ : Fin J → ℕ) (U : Fin J → List α) (e : ℕ → α) (y : ℕ) : List α :=
  if h : ∃ j, q j = y then U h.choose else if ∃ j, q j < y ∧ y < q j + ℓ j then [] else [e y]

def ConcatPositionWords (mw : ℕ → List α) (a b : ℕ) : List α := (List.range (b - a)).flatMap (fun z => mw (a + z))

def LettersBetweenPositions (e : ℕ → α) (a b : ℕ) : List α := (List.range (b - a)).map (fun z => e (a + z))

theorem gm_split (mw : ℕ → List α) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    ConcatPositionWords mw a c = ConcatPositionWords mw a b ++ ConcatPositionWords mw b c := by
  unfold ConcatPositionWords
  rw [show c - a = (b - a) + (c - b) by omega, List.range_add, List.flatMap_append,
    List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro z _
  congr 1
  omega

theorem positionWord_append (e : ℕ → α) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    LettersBetweenPositions e a c = LettersBetweenPositions e a b ++ LettersBetweenPositions e b c := by
  unfold LettersBetweenPositions
  rw [show c - a = (b - a) + (c - b) by omega, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply]
  congr 1
  omega

variable {J : ℕ} (q ℓ : Fin J → ℕ) (U : Fin J → List α) (e : ℕ → α)

theorem wordAtPosition_start (h1 : ∀ j, 1 ≤ ℓ j)
    (hdis : ∀ j j', j ≠ j' → ∀ y, q j ≤ y → y < q j + ℓ j → q j' ≤ y → y < q j' + ℓ j' → False)
    (j : Fin J) : wordAtPosition q ℓ U e (q j) = U j := by
  have h : ∃ j', q j' = q j := ⟨j, rfl⟩
  unfold wordAtPosition
  rw [dif_pos h]
  have hc := h.choose_spec
  by_cases hj : h.choose = j
  · rw [hj]
  · exact absurd (hdis _ _ hj (q j) (by omega) (by have := h1 h.choose; omega) le_rfl
      (by have := h1 j; omega)) id

theorem wordAtPosition_eq_nil_of_interior (h1 : ∀ j, 1 ≤ ℓ j)
    (hdis : ∀ j j', j ≠ j' → ∀ y, q j ≤ y → y < q j + ℓ j → q j' ≤ y → y < q j' + ℓ j' → False)
    (j : Fin J) (y : ℕ) (hy1 : q j < y) (hy2 : y < q j + ℓ j) : wordAtPosition q ℓ U e y = [] := by
  unfold wordAtPosition
  have hno : ¬ ∃ j', q j' = y := by
    rintro ⟨j', hj'⟩
    by_cases hjj : j = j'
    · subst hjj; omega
    · exact hdis j j' hjj y (by omega) hy2 (by omega) (by have := h1 j'; omega)
  rw [dif_neg hno, if_pos ⟨j, hy1, hy2⟩]

theorem wordAtPosition_eq_singleton_of_outside (h1 : ∀ j, 1 ≤ ℓ j) (y : ℕ) (hy : ∀ j, ¬ (q j ≤ y ∧ y < q j + ℓ j)) : wordAtPosition q ℓ U e y = [e y] := by
  unfold wordAtPosition
  have hno : ¬ ∃ j', q j' = y := by
    rintro ⟨j', rfl⟩
    exact hy j' ⟨le_rfl, by have := h1 j'; omega⟩
  rw [dif_neg hno, if_neg]
  rintro ⟨j', h1, h2⟩
  exact hy j' ⟨h1.le, h2⟩

theorem gm_copy (h1 : ∀ j, 1 ≤ ℓ j)
    (hdis : ∀ j j', j ≠ j' → ∀ y, q j ≤ y → y < q j + ℓ j → q j' ≤ y → y < q j' + ℓ j' → False)
    (j : Fin J) : ConcatPositionWords (wordAtPosition q ℓ U e) (q j) (q j + ℓ j) = U j := by
  unfold ConcatPositionWords
  obtain ⟨l, hl⟩ : ∃ l, ℓ j = l + 1 := ⟨ℓ j - 1, by have := h1 j; omega⟩
  rw [show q j + ℓ j - q j = l + 1 by omega, List.range_succ_eq_map, List.flatMap_cons,
    Nat.add_zero, wordAtPosition_start q ℓ U e h1 hdis j]
  have : (List.map Nat.succ (List.range l)).flatMap (fun z => wordAtPosition q ℓ U e (q j + z)) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro z hz
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
    rw [List.mem_range] at hz'
    exact wordAtPosition_eq_nil_of_interior q ℓ U e h1 hdis j _ (by omega) (by omega)
  rw [this, List.append_nil]

theorem gm_free (h1 : ∀ j, 1 ≤ ℓ j) (a b : ℕ) (hf : ∀ y, a ≤ y → y < b → ∀ j, ¬ (q j ≤ y ∧ y < q j + ℓ j)) :
    ConcatPositionWords (wordAtPosition q ℓ U e) a b = LettersBetweenPositions e a b := by
  unfold ConcatPositionWords LettersBetweenPositions
  have key : ∀ l : List ℕ, (∀ z ∈ l, wordAtPosition q ℓ U e (a + z) = [e (a + z)]) →
      l.flatMap (fun z => wordAtPosition q ℓ U e (a + z)) = l.map (fun z => e (a + z)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x l ih =>
      intro h
      rw [List.flatMap_cons, List.map_cons, h x (by simp), ih (fun z hz => h z (by simp [hz]))]
      rfl
  apply key
  intro z hz
  rw [List.mem_range] at hz
  exact wordAtPosition_eq_singleton_of_outside q ℓ U e h1 _ (hf _ (by omega) (by omega))

end PositionWordConcatenation
end G
end PadicSections
