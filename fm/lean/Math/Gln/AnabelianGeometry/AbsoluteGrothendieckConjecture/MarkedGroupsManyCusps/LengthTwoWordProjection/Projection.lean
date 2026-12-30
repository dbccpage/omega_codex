import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.IntermediateStatements

namespace AbsoluteGrothendieck.MagnusFoxCusps.LengthTwoWordProjection

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def isKeptWord (n : ℕ) {h : ℕ} : List (Fin h) → Bool
  | [k, _] => decide ((k : ℕ) < n)
  | _ => true

def keptWordProjection (n : ℕ) {h : ℕ} : nonemptyWordLe h 2 → nonemptyWordLe h 2 → ℤ_[p] :=
  fun w w' => if w = w' ∧ isKeptWord n w.1 = true then 1 else 0

theorem sum_keptWordProjection_mul (n : ℕ) {h : ℕ} (F : nonemptyWordLe h 2 → ℂ_[p]) (j : nonemptyWordLe h 2) :
    ∑ i', padicIntToComplexPadic p (keptWordProjection p n j i') * F i' = if isKeptWord n j.1 = true then F j else 0 := by
  classical
  have e : ∀ i', padicIntToComplexPadic p (keptWordProjection p n j i') * F i' =
      if j = i' then (if isKeptWord n j.1 = true then F j else 0) else 0 := by
    intro i'
    unfold keptWordProjection
    by_cases h1 : j = i'
    · subst h1
      by_cases hk : isKeptWord n j.1 = true <;> simp [hk]
    · rw [if_neg (fun h' => h1 h'.1), if_neg h1]
      simp
  rw [Finset.sum_congr rfl fun i' _ => e i']
  simp

theorem sum_mul_keptWordProjection (n : ℕ) {h : ℕ} (F : nonemptyWordLe h 2 → ℂ_[p]) (i : nonemptyWordLe h 2) :
    ∑ j', F j' * padicIntToComplexPadic p (keptWordProjection p n j' i) = if isKeptWord n i.1 = true then F i else 0 := by
  classical
  have e : ∀ j', F j' * padicIntToComplexPadic p (keptWordProjection p n j' i) =
      if j' = i then (if isKeptWord n i.1 = true then F i else 0) else 0 := by
    intro j'
    unfold keptWordProjection
    by_cases h1 : j' = i
    · subst h1
      by_cases hk : isKeptWord n j'.1 = true <;> simp [hk]
    · rw [if_neg (fun h' => h1 h'.1), if_neg h1]
      simp
  rw [Finset.sum_congr rfl fun j' _ => e j']
  simp

theorem eq_handle_or_eq_cusp {g m : ℕ} (l : Fin (g * 2 + m)) : (∃ i, l = ab m i) ∨ ∃ c, l = cu g c :=
  Fin.addCases (motive := fun l => (∃ i, l = ab m i) ∨ ∃ c, l = cu g c)
    (fun i => Or.inl ⟨i, rfl⟩) (fun c => Or.inr ⟨c, rfl⟩) l

theorem isKeptWord_wordOfLetter (n : ℕ) {h : ℕ} (l : Fin h) : isKeptWord n (wordOfLetter l).1 = true := rfl

theorem isKeptWord_wordOfPair_handle {g m : ℕ} (i : Fin (g * 2)) (l : Fin (g * 2 + m)) :
    isKeptWord (g * 2) (wordOfPair (ab m i) l).1 = true := by
  show decide (((Fin.castAdd m i : Fin (g * 2 + m)) : ℕ) < g * 2) = true
  simp

theorem isKeptWord_wordOfPair_cusp {g m : ℕ} (c : Fin m) (l : Fin (g * 2 + m)) :
    isKeptWord (g * 2) (wordOfPair (cu g c) l).1 = false := by
  show decide (((Fin.natAdd (g * 2) c : Fin (g * 2 + m)) : ℕ) < g * 2) = false
  simp

end

end AbsoluteGrothendieck.MagnusFoxCusps.LengthTwoWordProjection
