import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthGluing.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.MarkedPlaces

noncomputable section

namespace PadicSections
namespace G
namespace OpenFrattiniSequence

open B FrattiniFrame LabelledGroupData LevelPointProjections CurveSequenceStatements

variable {p l m b n s : ℕ} {Q : Type} [Group Q]

theorem addedPoints_succ_eq_snoc (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (N : ℕ) :
    AppendedPlaces c.P z (N + 1) = (Fin.snoc (AppendedPlaces c.P z N) (z N) : Fin (s + N + 1) → HPlace c.k c.L) := rfl

theorem labelledPlaces_PZ_succ_eq_insert (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (N : ℕ) :
    labelledPlaces c.S (AppendedPlaces c.P z (N + 1)) = insert (z N) (labelledPlaces c.S (AppendedPlaces c.P z N)) :=
  LabelledPlacesSnoc.labelledPlaces_snoc c.S (AppendedPlaces c.P z N) (z N)

theorem labelledPlaces_curve_PZ_subset (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) :
    ∀ N, labelledPlaces c.S (AppendedPlaces c.P z N) ⊆ labelledPlaces c.S c.P ∪ {x | ∃ i < N, x = z i}
  | 0 => Set.subset_union_left
  | N + 1 => by
    rw [labelledPlaces_PZ_succ_eq_insert]
    intro x hx
    rcases hx with rfl | hx
    · exact Or.inr ⟨N, Nat.lt_succ_self N, rfl⟩
    · rcases labelledPlaces_curve_PZ_subset c z N hx with h | ⟨i, hi, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩

theorem monotone_labelledPlaces_PZ (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) :
    Monotone (fun N => labelledPlaces c.S (AppendedPlaces c.P z N)) := by
  refine monotone_nat_of_le_succ fun N => ?_
  show labelledPlaces c.S (AppendedPlaces c.P z N) ⊆ labelledPlaces c.S (AppendedPlaces c.P z (N + 1))
  rw [labelledPlaces_PZ_succ_eq_insert]; exact Set.subset_insert _ _

theorem z_not_mem (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (hz : NewSeq c z) (N : ℕ) :
    z N ∉ labelledPlaces c.S (AppendedPlaces c.P z N) := by
  intro h
  rcases labelledPlaces_curve_PZ_subset c z N h with h | ⟨i, hi, hEq⟩
  · exact hz.2 N h
  · exact (Nat.ne_of_gt hi) (hz.1 hEq)

theorem dHyp_PZ_of_newSeq (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (hz : NewSeq c z) :
    ∀ N, FramedObjectHypotheses (A := c.A) l m b c.S c.nu c.ze (AppendedPlaces c.P z N)
  | 0 => c.hyp.1
  | N + 1 => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, hinj, hoff, h10, h11, h12⟩ := dHyp_PZ_of_newSeq c z hz N
    have hx := z_not_mem c z hz N
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_, h10, h11, h12⟩
    · show Function.Injective (Fin.snoc (AppendedPlaces c.P z N) (z N) : Fin (s + N + 1) → HPlace c.k c.L)
      refine Fin.snoc_injective_of_injective hinj ?_
      exact fun hm => hx (Or.inr hm)
    · intro a c'
      show (Fin.snoc (AppendedPlaces c.P z N) (z N) : Fin (s + N + 1) → HPlace c.k c.L) a ≠ c.S c'
      refine Fin.lastCases (n := s + N) (motive := fun a : Fin (s + N + 1) =>
        (Fin.snoc (AppendedPlaces c.P z N) (z N) : Fin (s + N + 1) → HPlace c.k c.L) a ≠ c.S c') ?_ (fun a => ?_) a
      · rw [Fin.snoc_last]; exact fun h => hx (Or.inl ⟨c', h.symm⟩)
      · rw [Fin.snoc_castSucc]; exact hoff a c'

theorem l_ne_p (c : Curve p l m b n s Q) : l ≠ p := by
  obtain ⟨⟨-, -, -, -, -, hl, -⟩, hp, -⟩ := c.hyp
  intro h
  subst h
  exact hl (CharP.cast_eq_zero c.k l)

theorem curve_towerRestrictionHypotheses (c : Curve p l m b n s Q) : TowerRestriction.TowerRestrictionHypotheses c.k c.L c.A l := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, -⟩, -⟩ := c.hyp
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem isOpen_frattiniSeries_labelledPlaces_PZ (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L)
    (N j : ℕ) :
    IsOpen (frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z N))) l j :
      Set (towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z N)))) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, -⟩, hp, hpp⟩ := c.hyp
  exact hOp c.k c.L c.A p l h1 hp hpp h5 (l_ne_p c) h2 h3 h4 _ (LabelledPlacesSnoc.labelledPlaces_finite _ _) j

end OpenFrattiniSequence
end G
end PadicSections
