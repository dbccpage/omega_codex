import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.Prune
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Descent.ChartExtractFlat
import Gln.AlgebraicGeometry.Resolution.Descent.ChartFlatCompare
import Gln.AlgebraicGeometry.Resolution.Descent.EmbeddedAlgorithm
import Gln.AlgebraicGeometry.Resolution.Descent.FieldExtChart
import Gln.AlgebraicGeometry.Resolution.Descent.StrictPullbackCriterion
import Gln.AlgebraicGeometry.Resolution.ForMathlib.KerFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Hironaka

private theorem princAlg_toBlowupSeq_congr (A : PrincAlg.{u}) (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I J : X.IdealSheafData) (hIJ : I = J)
    (hI : NonzeroOnComponents I) (hJ : NonzeroOnComponents J)
    (E : List X.IdealSheafData) (hE hE' : CoordinatesDef2 p E) :
    (A k X p I hI E hE).toBlowupSeq = (A k X p J hJ E hE').toBlowupSeq := by
  subst hIJ
  rfl

private theorem isPullbackSeq_congr_left {X X' : Scheme.{u}} {φ : X' ⟶ X}
    {s1 s2 : BlowupSeq X'} {t : BlowupSeq X} (h : s1 = s2) (H : IsPullbackSeq φ s1 t) :
    IsPullbackSeq φ s2 t := by
  subst h
  exact H

theorem embeddedRuleOfPrinc_isPullbackSeq_of_smooth
    (A : PrincAlg.{u}) (hA : IsPrincAlg A) (hw : ChartExtractionWorks A)
    (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : EmbeddingDatum k Y p) (D' : EmbeddingDatum k Y' p')
    (φ : D'.ambient ⟶ D.ambient) [AlgebraicGeometry.Smooth φ] (ψ : Y' ⟶ Y)
    (hφ : φ ≫ D.ambientStruct = D'.ambientStruct)
    (hsq : IsPullback D'.emb ψ φ D.emb) :
    IsPullbackSeq ψ (embeddedRuleOfPrinc A hw k Y' p' D')
      (embeddedRuleOfPrinc A hw k Y p D) := by
  have : AlgebraicGeometry.Flat φ := inferInstance
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact D'.emb := inferInstance
  have hker : D'.emb.ker = D.emb.ker.comap φ :=
    ker_eq_comap_ker_of_isPullback hsq.flip
  have hI' : NonzeroOnComponents (D.emb.ker.comap φ) := hker ▸ D'.nonzeroOnComponents_ker
  have hE' : CoordinatesDef2 D'.ambientStruct
      (List.map (fun Z => Z.comap φ) ([] : List D.ambient.IdealSheafData)) := D'.sncEmpty
  have h0 := hA.smooth_pullback k D.ambient D.ambientStruct D.emb.ker
      D.nonzeroOnComponents_ker [] D.sncEmpty D'.ambient D'.ambientStruct φ hφ hI' hE'
  have hpb : IsPullbackSeq φ (D'.toChartSetup A).ambientSeq (D.toChartSetup A).ambientSeq := by
    rw [EmbeddingDatum.toChartSetup_ambientSeq, EmbeddingDatum.toChartSetup_ambientSeq]
    exact isPullbackSeq_congr_left
      (princAlg_toBlowupSeq_congr A k D'.ambient D'.ambientStruct
        (D.emb.ker.comap φ) D'.emb.ker hker.symm hI' _ [] hE' _) h0
  have hflat2 : AlgebraicGeometry.Flat
      (show (D'.toChartSetup A).ambient ⟶ (D.toChartSetup A).ambient from φ) :=
    (inferInstance : AlgebraicGeometry.Flat φ)
  rw [embeddedRuleOfPrinc_apply, embeddedRuleOfPrinc_apply]
  exact (chartBaseChangeOfPullbackSeq (D.toChartSetup A) (D'.toChartSetup A) φ ψ
    hsq.flip hpb).isPullbackSeq_prunedSeq _ _

theorem embeddedRuleOfPrinc_isSmoothAmbientCompatible
    (A : PrincAlg.{u}) (hA : IsPrincAlg A) (hw : ChartExtractionWorks A) :
    EmbeddedRule.IsSmoothAmbientCompatible (embeddedRuleOfPrinc A hw) := by
  intro k _ _ Y Y' p p' _ _ _ _ _ _ _ _ D D' φ _ ψ hφ hsq
  exact embeddedRuleOfPrinc_isPullbackSeq_of_smooth A hA hw k Y Y' p p' D D' φ ψ hφ hsq

theorem embeddedRuleOfPrinc_isStrictPullbackSeq_baseChange
    (A : PrincAlg.{u}) (hA : IsPrincAlg A) (hw : ChartExtractionWorks A)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    (D : EmbeddingDatum k Y p) (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (baseChange p K)]
    (hker : NonzeroOnComponents (D.baseChangeEmb K).ker)
    (hsnc : CoordinatesDef2 (baseChangeStructMap D.ambientStruct K)
      ([] : List (baseChange D.ambientStruct K).IdealSheafData)) :
    haveI : AlgebraicGeometry.IsAffine (baseChange p K) := isAffine_baseChange p K
    haveI : AlgebraicGeometry.LocallyOfFiniteType (baseChangeStructMap p K) :=
      locallyOfFiniteType_baseChangeStructMap p K
    haveI : AlgebraicGeometry.QuasiCompact (baseChangeStructMap p K) :=
      quasiCompact_baseChangeStructMap p K
    IsStrictPullbackSeq (baseChangeProj p K)
      (embeddedRuleOfPrinc A hw K (baseChange p K) (baseChangeStructMap p K)
        (D.baseChangeDatum K hker hsnc))
      (embeddedRuleOfPrinc A hw k Y p D) := by
  have : AlgebraicGeometry.IsAffine (baseChange p K) := isAffine_baseChange p K
  have : AlgebraicGeometry.LocallyOfFiniteType (baseChangeStructMap p K) :=
    locallyOfFiniteType_baseChangeStructMap p K
  have : AlgebraicGeometry.QuasiCompact (baseChangeStructMap p K) :=
    quasiCompact_baseChangeStructMap p K
  have : AlgebraicGeometry.IsAffine (baseChange D.ambientStruct K) :=
    EmbeddingDatum.isAffine_baseChangeAmbient D K
  have : AlgebraicGeometry.Smooth (baseChangeStructMap D.ambientStruct K) :=
    EmbeddingDatum.smooth_baseChangeAmbientStruct D K
  have : AlgebraicGeometry.LocallyOfFiniteType (baseChangeStructMap D.ambientStruct K) :=
    EmbeddingDatum.locallyOfFiniteType_baseChangeAmbientStruct D K
  have : AlgebraicGeometry.QuasiCompact (baseChangeStructMap D.ambientStruct K) :=
    EmbeddingDatum.quasiCompact_baseChangeAmbientStruct D K
  have : AlgebraicGeometry.Flat (baseChangeProj D.ambientStruct K) := inferInstance
  have : AlgebraicGeometry.Surjective (baseChangeProj p K) := inferInstance
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact (D.baseChangeEmb K) := inferInstance
  show IsStrictPullbackSeq (baseChangeProj p K)
      (embeddedRuleOfPrinc A hw K (baseChange p K) (baseChangeStructMap p K)
        (D.baseChangeDatum K hker hsnc))
      (embeddedRuleOfPrinc A hw k Y p D)
  have hkerbc : (D.baseChangeEmb K).ker
      = D.emb.ker.comap (baseChangeProj D.ambientStruct K) :=
    ker_eq_comap_ker_of_isPullback (D.isPullback_baseChangeEmb K).flip
  have hI' : NonzeroOnComponents (D.emb.ker.comap (baseChangeProj D.ambientStruct K)) :=
    hkerbc ▸ hker
  have hE' : CoordinatesDef2 (baseChangeStructMap D.ambientStruct K)
      (List.map (fun Z => Z.comap (baseChangeProj D.ambientStruct K))
        ([] : List D.ambient.IdealSheafData)) := hsnc
  have h0 := hA.base_change k D.ambient D.ambientStruct D.emb.ker D.nonzeroOnComponents_ker
      [] D.sncEmpty K (algebraMap k K) hI' hE'
  have hpb : IsPullbackSeq (baseChangeProj D.ambientStruct K)
      ((D.baseChangeDatum K hker hsnc).toChartSetup A).ambientSeq
      (D.toChartSetup A).ambientSeq := by
    rw [EmbeddingDatum.toChartSetup_ambientSeq, EmbeddingDatum.toChartSetup_ambientSeq]
    exact isPullbackSeq_congr_left
      (princAlg_toBlowupSeq_congr A K (baseChange D.ambientStruct K)
        (baseChangeStructMap D.ambientStruct K)
        (D.emb.ker.comap (baseChangeProj D.ambientStruct K)) (D.baseChangeEmb K).ker
        hkerbc.symm hI' _ [] hE' _) h0
  have hflat2 : AlgebraicGeometry.Flat
      (show ((D.baseChangeDatum K hker hsnc).toChartSetup A).ambient ⟶
          (D.toChartSetup A).ambient from baseChangeProj D.ambientStruct K) :=
    (inferInstance : AlgebraicGeometry.Flat (baseChangeProj D.ambientStruct K))
  rw [embeddedRuleOfPrinc_apply, embeddedRuleOfPrinc_apply]
  refine IsPullbackSeq.isStrictPullbackSeq_of_surjective ?_ ?_
  · exact (chartBaseChangeOfPullbackSeq (D.toChartSetup A)
      ((D.baseChangeDatum K hker hsnc).toChartSetup A) (baseChangeProj D.ambientStruct K)
      (baseChangeProj p K) (D.isPullback_baseChangeEmb K).flip hpb).isPullbackSeq_prunedSeq _ _
  · intro i hi
    exact BlowupSeq.prune_center_ne_top ((D.toChartSetup A).rawSeq _) hi

theorem embeddedRuleOfPrinc_isFieldExtCompatible
    (A : PrincAlg.{u}) (hA : IsPrincAlg A) (hw : ChartExtractionWorks A) :
    EmbeddedRule.IsFieldExtCompatible (embeddedRuleOfPrinc A hw) := by
  intro k _ _ Y p _ _ _ _ D K _ _ _ _ hker hsnc
  exact embeddedRuleOfPrinc_isStrictPullbackSeq_baseChange A hA hw k Y p D K hker hsnc

end Hironaka
