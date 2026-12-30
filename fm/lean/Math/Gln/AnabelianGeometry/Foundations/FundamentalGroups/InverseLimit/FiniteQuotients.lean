import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InverseLimit.DescentStep
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.RestrictionTransitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.FrattiniImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Existence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Uniqueness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G
namespace SequenceProjection

open B FrattiniFrame LabelledGroupData LevelPointProjections DatumProjection CurveSequenceStatements OpenFrattiniSequence SequenceDescentStep

variable {p l m b n s : ℕ} {Q : Type} [Group Q]

def prZ (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (N : ℕ) :
    fullTowerGaloisGroup c.k c.L c.A l →* (addedPointsDatum c z N N).Gp :=
  (QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z N))) l (max N m))).comp
    (res l (labelledPlaces c.S (AppendedPlaces c.P z N)) Set.univ)

theorem res_cs (c : Curve p l m b n s Q) {S₀ S₁ : Set (HPlace c.k c.L)} (h : S₀ ⊆ S₁) :
    Continuous (res l S₀ S₁ : towerGaloisGroup₂ c.k c.L c.A l S₁ →* towerGaloisGroup₂ c.k c.L c.A l S₀) ∧
      Function.Surjective (res l S₀ S₁ : towerGaloisGroup₂ c.k c.L c.A l S₁ →* towerGaloisGroup₂ c.k c.L c.A l S₀) :=
  RestrictionFrattini.res_cont_surj RestrictionExistence₂.resEx_holds RestrictionUniqueProof.resUniq_holds l (curve_towerRestrictionHypotheses c) h

theorem frattiniProjection_surjective (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (N : ℕ) :
    Function.Surjective (prZ c z N) :=
  (QuotientGroup.mk'_surjective _).comp (res_cs c (Set.subset_univ _)).2

theorem ker_frattiniProjection (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (N : ℕ) :
    (prZ c z N).ker = (frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z N))) l (max N m)).comap
      (res l (labelledPlaces c.S (AppendedPlaces c.P z N)) Set.univ) := by
  ext g
  rw [Subgroup.mem_comap]
  exact MonoidHom.mem_ker.trans (QuotientGroup.eq_one_iff _)

theorem isOpen_ker_frattiniProjection (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (N : ℕ) :
    IsOpen ((prZ c z N).ker : Set (fullTowerGaloisGroup c.k c.L c.A l)) := by
  rw [ker_frattiniProjection, Subgroup.coe_comap]
  exact (isOpen_frattiniSeries_labelledPlaces_PZ hOp c z N _).preimage (res_cs c (Set.subset_univ _)).1

theorem finite_addedPointsDatum_group (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L)
    (N : ℕ) : Finite (addedPointsDatum c z N N).Gp := by
  have := (compact_totallyDisconnected_towerGroup c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z N))).1
  exact Subgroup.quotient_finite_of_isOpen _ (isOpen_frattiniSeries_labelledPlaces_PZ hOp c z N _)

end SequenceProjection
end G
end PadicSections
