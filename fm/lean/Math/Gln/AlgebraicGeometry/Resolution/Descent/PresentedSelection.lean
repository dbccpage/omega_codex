import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupFlat
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Descent.AffineSpaceFieldBaseChange
import Gln.AlgebraicGeometry.Resolution.Descent.ChartPresentation
import Gln.AlgebraicGeometry.Resolution.Descent.EmbeddedAlgorithm
import Gln.AlgebraicGeometry.Resolution.Descent.FlatTopology
import Gln.AlgebraicGeometry.Resolution.Descent.GoodChart
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.ForMathlib.KerFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

structure PresentedSelection where
  sel : EmbeddedSelection.{u}
  pres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], EmbeddingPresentation (sel k Y p)
  basePres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (K : Type u) [Field K] [CharZero K] [Algebra k K]
    (hker : NonzeroOnComponents (Scheme.Hom.ker ((sel k Y p).baseChangeEmb K)))
    (hsnc : CoordinatesDef2 (baseChangeStructMap (sel k Y p).ambientStruct K) []),
    EmbeddingPresentation ((sel k Y p).baseChangeDatum K hker hsnc)

theorem isFieldExtCompatible_toAffineRule_of_presented (R : EmbeddedRule.{u})
    (C : PresentedSelection.{u}) (hinv : R.IsGoodDatumInvariant)
    (hfield : R.IsFieldExtCompatible)
    (hsnc : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → CoordinatesDef2 q []) :
    IsFieldExtCompatible (R.toAffineRule C.sel) := by
  intro k _ _ Y p _ _ _ _ K _ _ _ _ _
  have hlft : AlgebraicGeometry.LocallyOfFiniteType (baseChangeStructMap p K) :=
    locallyOfFiniteType_baseChangeStructMap p K
  have hqcb : AlgebraicGeometry.QuasiCompact (baseChangeStructMap p K) :=
    quasiCompact_baseChangeStructMap p K
  have hsncK : CoordinatesDef2
      (baseChangeStructMap (C.sel k Y p).ambientStruct K)
      ([] : List (baseChange (C.sel k Y p).ambientStruct K).IdealSheafData) :=
    hsnc K (baseChange (C.sel k Y p).ambientStruct K)
      (baseChangeStructMap (C.sel k Y p).ambientStruct K)
      (EmbeddingDatum.smooth_baseChangeAmbientStruct (C.sel k Y p) K)
  have hsq : IsPullback (baseChangeProj p K) ((C.sel k Y p).baseChangeEmb K)
      (C.sel k Y p).emb (baseChangeProj (C.sel k Y p).ambientStruct K) :=
    (EmbeddingDatum.isPullback_baseChangeEmb (C.sel k Y p) K).flip
  have hflat : AlgebraicGeometry.Flat (baseChangeProj (C.sel k Y p).ambientStruct K) :=
    inferInstance
  have hqc1 : AlgebraicGeometry.QuasiCompact (C.sel k Y p).emb := inferInstance
  have hqc2 : AlgebraicGeometry.QuasiCompact ((C.sel k Y p).baseChangeEmb K) :=
    quasiCompact_of_isPullback hsq
  have hkerK : NonzeroOnComponents (Scheme.Hom.ker ((C.sel k Y p).baseChangeEmb K)) := by
    rw [ker_eq_comap_ker_of_isPullback hsq]
    exact NonzeroOnComponents.comap_of_flat (C.sel k Y p).nonzeroOnComponents_ker _
  exact IsStrictPullbackSeq.equiv_upper (hfield k Y p (C.sel k Y p) K hkerK hsncK)
    (hinv K (baseChange p K) (baseChangeStructMap p K)
      ((C.sel k Y p).baseChangeDatum K hkerK hsncK)
      (C.sel K (baseChange p K) (baseChangeStructMap p K))
      (C.basePres k Y p K hkerK hsncK)
      (C.pres K (baseChange p K) (baseChangeStructMap p K)))

def affineSpacePresentedSelection (hemb : AffineEmbedsInAffineSpace.{u})
    (hsncE : DescentDef1.{u}) (hsm : AffineSpaceIsSmooth.{u}) :
    PresentedSelection.{u} where
  sel := affineSpaceSelection hemb hsncE hsm
  pres := fun k _ _ Y p _ _ _ _ => affineSpaceChartPresentation hemb hsncE hsm k Y p
  basePres := fun k _ _ Y p _ _ _ _ K _ _ _ hker hsncK =>
    affineSpaceChartBaseChangePresentation hemb hsncE hsm k K Y p hker hsncK

@[simp]
theorem descent_lemma1 (hemb : AffineEmbedsInAffineSpace.{u})
    (hsncE : DescentDef1.{u}) (hsm : AffineSpaceIsSmooth.{u}) :
    (affineSpacePresentedSelection hemb hsncE hsm).sel = affineSpaceSelection hemb hsncE hsm :=
  rfl

end Hironaka

end
