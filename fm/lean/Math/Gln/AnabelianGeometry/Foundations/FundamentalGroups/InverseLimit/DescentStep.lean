import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InverseLimit.OpenFrattini
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.Isomorphism
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Images

noncomputable section

namespace PadicSections
namespace G
namespace SequenceDescentStep

open B FrattiniFrame LabelledGroupData LevelPointProjections DatumProjection CurveSequenceStatements OpenFrattiniSequence

variable {p l m b n s : ℕ} {Q : Type} [Group Q]

def piZ (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (N : ℕ) :
    (addedPointsDatum c z (N + 1) (N + 1)).Gp →* (addedPointsDatum c z N N).Gp :=
  (piPt c.k c.L c.A l m b N c.S c.nu c.ze (AppendedPlaces c.P z N) (z N)).comp
    (piLev c.k c.L c.A l m b N c.S c.nu c.ze (AppendedPlaces c.P z (N + 1)))

theorem down_lev (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L)
    (hz : NewSeq c z) (N : ℕ) :
    Down (addedPointsDatum c z (N + 1) (N + 1)) (dat c.k c.L c.A l m b N c.S c.nu c.ze (AppendedPlaces c.P z (N + 1)))
      (piLev c.k c.L c.A l m b N c.S c.nu c.ze (AppendedPlaces c.P z (N + 1)))
      (groupFrattiniSeries _ l (max N m)) Set.univ :=
  ProjectionTheorems.dnLev_holds c.k c.L c.A l m b N n (s + (N + 1)) Q c.S c.nu c.ze (AppendedPlaces c.P z (N + 1))
    (dHyp_PZ_of_newSeq c z hz (N + 1)) (isOpen_frattiniSeries_labelledPlaces_PZ hOp c z (N + 1) _)

theorem down_pt (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L)
    (hz : NewSeq c z) (N : ℕ) :
    Down (dat c.k c.L c.A l m b N c.S c.nu c.ze (AppendedPlaces c.P z (N + 1))) (addedPointsDatum c z N N)
      (piPt c.k c.L c.A l m b N c.S c.nu c.ze (AppendedPlaces c.P z N) (z N))
      (stabilizerNormalClosure _ (n + (s + N))) {i | i ≠ n + (s + N)} :=
  ProjectionTheorems.dnPt_holds c.k c.L c.A l m b N n (s + N) Q c.S c.nu c.ze (AppendedPlaces c.P z N) (z N)
    (dHyp_PZ_of_newSeq c z hz (N + 1)) (isOpen_frattiniSeries_labelledPlaces_PZ hOp c z (N + 1) _)

theorem descend_step (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (c c' : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L)
    (z' : ℕ → HPlace c'.k c'.L) (hz : NewSeq c z) (hz' : NewSeq c' z') (N : ℕ) :
    ∀ e ∈ IsoSet (addedPointsDatum c z (N + 1) (N + 1)) (addedPointsDatum c' z' (N + 1) (N + 1)),
      ∃ e' ∈ IsoSet (addedPointsDatum c z N N) (addedPointsDatum c' z' N N), ∀ x, e' (piZ c z N x) = piZ c' z' N (e x) := by
  intro e he
  obtain ⟨e1, he1, h1⟩ := IsoDescent.descend_holds Q _ _ _ _ _ _ _ _ _
    (down_lev hOp c z hz N) (down_lev hOp c' z' hz' N) e he (FrattiniNormalClosureImage.groupFrattiniSeries_map _ _ e l _)
  obtain ⟨e2, he2, h2⟩ := IsoDescent.descend_holds Q _ _ _ _ _ _ _ _ _
    (down_pt hOp c z hz N) (down_pt hOp c' z' hz' N) e1 he1 (FrattiniNormalClosureImage.stabilizerNormalClosureMap_holds Q _ _ e1 he1 _)
  refine ⟨e2, he2, fun x => (h2 (piLev c.k c.L c.A l m b N c.S c.nu c.ze (AppendedPlaces c.P z (N + 1)) x)).trans ?_⟩
  exact congrArg (piPt c'.k c'.L c'.A l m b N c'.S c'.nu c'.ze (AppendedPlaces c'.P z' N) (z' N)) (h1 x)

end SequenceDescentStep
end G
end PadicSections
