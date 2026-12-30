import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InverseLimit.FiniteQuotients
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.Levels

noncomputable section

namespace PadicSections
namespace G
namespace SequenceProjectionComp

open B FrattiniFrame LabelledGroupData LevelPointProjections DatumProjection CurveSequenceStatements OpenFrattiniSequence SequenceDescentStep SequenceProjection

variable {p l m b n s : ℕ} {Q : Type} [Group Q]

theorem lev_mk (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (N : ℕ)
    (y : towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z (N + 1)))) :
    piLev c.k c.L c.A l m b N c.S c.nu c.ze (AppendedPlaces c.P z (N + 1))
        (QuotientGroup.mk y : towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z (N + 1))) ⧸
          frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z (N + 1)))) l (max (N + 1) m)) =
      (QuotientGroup.mk y : towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z (N + 1))) ⧸
          frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z (N + 1)))) l (max N m)) := by
  have h : frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z (N + 1)))) l (max (N + 1) m) ≤
      frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z (N + 1)))) l (max N m) :=
    FrattiniSeriesMap.frattiniSeries_antitone l (max_le_max (Nat.le_succ N) le_rfl)
  unfold piLev
  exact LevelMapProjection.dite_hom_apply _ h _

theorem pt_mk (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (N : ℕ)
    (y : towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z (N + 1)))) :
    piPt c.k c.L c.A l m b N c.S c.nu c.ze (AppendedPlaces c.P z N) (z N)
        (QuotientGroup.mk y : towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z (N + 1))) ⧸
          frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z (N + 1)))) l (max N m)) =
      (QuotientGroup.mk (res l (labelledPlaces c.S (AppendedPlaces c.P z N)) (labelledPlaces c.S (AppendedPlaces c.P z (N + 1))) y) :
        towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z N)) ⧸
          frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z N))) l (max N m)) := by
  have hsub : labelledPlaces c.S (AppendedPlaces c.P z N) ⊆ labelledPlaces c.S (AppendedPlaces c.P z (N + 1)) := monotone_labelledPlaces_PZ c z (Nat.le_succ N)
  have h : frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z (N + 1)))) l (max N m) ≤
      (frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z N))) l (max N m)).comap
        (res l (labelledPlaces c.S (AppendedPlaces c.P z N)) (labelledPlaces c.S (AppendedPlaces c.P z (N + 1)))) :=
    Subgroup.map_le_iff_le_comap.1
      (RestrictionFrattini.frattiniSeries_map_res_eq RestrictionExistence₂.resEx_holds RestrictionUniqueProof.resUniq_holds l (curve_towerRestrictionHypotheses c) hsub _).le
  have h' : frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (Fin.snoc (AppendedPlaces c.P z N) (z N) : Fin (s + N + 1) → HPlace c.k c.L))) l (max N m) ≤
      (frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z N))) l (max N m)).comap
        (res l (labelledPlaces c.S (AppendedPlaces c.P z N)) (labelledPlaces c.S (Fin.snoc (AppendedPlaces c.P z N) (z N) : Fin (s + N + 1) → HPlace c.k c.L))) := h
  unfold piPt
  exact LevelMapProjection.dite_hom_apply _ h' _

theorem frattiniProjection_eq_comp_succ (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (N : ℕ) :
    prZ c z N = (piZ c z N).comp (prZ c z (N + 1)) := by
  have hsub : labelledPlaces c.S (AppendedPlaces c.P z N) ⊆ labelledPlaces c.S (AppendedPlaces c.P z (N + 1)) := monotone_labelledPlaces_PZ c z (Nat.le_succ N)
  have ht := RestrictionFrattini.res_trans RestrictionExistence₂.resEx_holds RestrictionUniqueProof.resUniq_holds RestrictionUniqueProof.resTrans_holds l
    (curve_towerRestrictionHypotheses c) hsub (Set.subset_univ _)
  refine MonoidHom.ext fun g => ?_
  have hC := congrArg (fun f => f g) ht
  simp only [MonoidHom.comp_apply] at hC
  have hA := lev_mk c z N (res l (labelledPlaces c.S (AppendedPlaces c.P z (N + 1))) Set.univ g)
  have hB := pt_mk c z N (res l (labelledPlaces c.S (AppendedPlaces c.P z (N + 1))) Set.univ g)
  rw [hC] at hB
  exact hB.symm.trans (congrArg (piPt c.k c.L c.A l m b N c.S c.nu c.ze (AppendedPlaces c.P z N) (z N)) hA.symm)

end SequenceProjectionComp
end G
end PadicSections
