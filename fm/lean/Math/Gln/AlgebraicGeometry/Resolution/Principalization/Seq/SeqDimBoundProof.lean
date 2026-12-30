import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupDim
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNCUnit
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimDrop
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

private theorem schemeDim_eq_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) :
    schemeDim X = schemeDim Y := by
  have f : ↥X ≃ₜ ↥Y := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)
  rw [schemeDim_eq, schemeDim_eq, topologicalKrullDim_eq_of_homeomorph f]

theorem seqDimBound : SeqDimBound.{u} := by
  intro T hT s i
  induction i with
  | zero =>
      intro _
      exact le_of_eq (schemeDim_eq_of_iso s.toBlowupSeq.isoZero)
  | succ n ih =>
      intro hi
      have hlt : n < s.toBlowupSeq.length := hi
      have hn : n ≤ s.toBlowupSeq.length := Nat.le_of_lt hlt
      have hvalid := MarkedTriple.Valid.level effectiveCartierNoComponent hT s n hn
      have hft : AlgebraicGeometry.LocallyOfFiniteType (s.stageMap n) :=
        hvalid.locallyOfFiniteType
      have hqc : AlgebraicGeometry.QuasiCompact (s.stageMap n) :=
        hvalid.quasiCompact
      have hsnc : CoordinatesDef1 (s.stageMap n) (s.toBlowupSeq.center n) (s.boundary n) := by
        rw [MarkedBlowupSeq.stageMap_eq]
        exact s.markedOrderReductionField1 n hlt
      have hb : schemeDim (s.toBlowupSeq.obj (n + 1)) ≤ schemeDim (s.toBlowupSeq.obj n) :=
        charts_lemma13 (s.stageMap n) (s.toBlowupSeq.blowupMap n)
          (s.toBlowupSeq.center n) (s.boundary n) hsnc
          (s.toBlowupSeq.isBlowup_blowupMap n hlt)
      exact le_trans hb (ih hn)

private theorem nontrivialPart_eq_nonUnitPart {X : Scheme.{u}} (E : List X.IdealSheafData) :
    MarkedTriple.nontrivialPart E = nonUnitPart E := by
  unfold MarkedTriple.nontrivialPart nonUnitPart
  apply List.filter_congr
  intro D _
  simp

namespace MarkedTriple

theorem validBoundaryReplacement : MarkedTriple.ValidBoundaryReplacement.{u} := by
  intro T E hV hEq
  have hsm : AlgebraicGeometry.Smooth T.structMap := hV.smooth
  have h : nonUnitPart T.boundary = nonUnitPart E := by
    rw [← nontrivialPart_eq_nonUnitPart, ← nontrivialPart_eq_nonUnitPart]
    exact (MarkedTriple.boundaryEquiv_iff T.boundary E).mp hEq
  exact ⟨hV.charZero, hV.locallyOfFiniteType, hV.nonzeroOnComponents, hV.one_le_mult,
    hV.quasiCompact, hV.smooth,
    coordinates_lemma30 T.structMap T.boundary E h hV.snc⟩

end MarkedTriple

end Hironaka

end
