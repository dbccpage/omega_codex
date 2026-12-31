import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntermediateStatements

namespace AbsoluteGrothendieck.ConfigurationProductFibres.TA

variable {Y : Type} [Fintype Y] [DecidableEq Y]

def smallerOfSelfCompl (X : Finset Y) : Finset Y := if 2 * X.card ≤ Fintype.card Y then X else Xᶜ

theorem fl_disjoint_or_subset (P Q : Finset Y) (h : Disjoint P Q ∨ P ⊆ Q ∨ Q ⊆ P) :
    Disjoint (smallerOfSelfCompl P) (smallerOfSelfCompl Q) ∨ smallerOfSelfCompl P ⊆ smallerOfSelfCompl Q ∨ smallerOfSelfCompl Q ⊆ smallerOfSelfCompl P := by
  unfold smallerOfSelfCompl
  split_ifs with hP hQ hQ
  · exact h
  · rcases h with h | h | h
    · exact Or.inr (Or.inl (le_compl_iff_disjoint_right.2 h))
    · exact Or.inl (disjoint_compl_right_iff.2 h)
    · have := Finset.card_le_card h; omega
  · rcases h with h | h | h
    · exact Or.inr (Or.inr (le_compl_iff_disjoint_right.2 h.symm))
    · have := Finset.card_le_card h; omega
    · exact Or.inl (disjoint_compl_left_iff.2 h)
  · rcases h with h | h | h
    · have h1 := Finset.card_union_of_disjoint h
      have h2 := Finset.card_le_univ (P ∪ Q)
      omega
    · exact Or.inr (Or.inr (compl_le_compl h))
    · exact Or.inr (Or.inl (compl_le_compl h))

theorem fl_card_bounds (X : Finset Y) (h2 : 2 ≤ X.card) (h3 : X.card + 2 ≤ Fintype.card Y) :
    2 ≤ (smallerOfSelfCompl X).card ∧ 2 * (smallerOfSelfCompl X).card ≤ Fintype.card Y := by
  unfold smallerOfSelfCompl
  split_ifs with h
  · exact ⟨h2, h⟩
  · rw [Finset.card_compl]; omega

theorem fl_sum_mul_sum (X : Finset Y) (z z' : Y → ℝ) (hz : ∑ y, z y = 0) (hz' : ∑ y, z' y = 0) :
    (∑ y ∈ smallerOfSelfCompl X, z y) * ∑ y ∈ smallerOfSelfCompl X, z' y = (∑ y ∈ X, z y) * ∑ y ∈ X, z' y := by
  unfold smallerOfSelfCompl
  split_ifs with h
  · rfl
  · have e1 := Finset.sum_compl_add_sum X z
    have e2 := Finset.sum_compl_add_sum X z'
    rw [hz] at e1
    rw [hz'] at e2
    have f1 : ∑ y ∈ Xᶜ, z y = -∑ y ∈ X, z y := by linarith
    have f2 : ∑ y ∈ Xᶜ, z' y = -∑ y ∈ X, z' y := by linarith
    rw [f1, f2]; ring

end AbsoluteGrothendieck.ConfigurationProductFibres.TA
