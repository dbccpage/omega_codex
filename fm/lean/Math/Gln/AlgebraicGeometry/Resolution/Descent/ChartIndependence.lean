import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.AffineSpaceCoordinates
import Gln.AlgebraicGeometry.Resolution.Coordinates.ConstantCodim
import Gln.AlgebraicGeometry.Resolution.Coordinates.LocalConstCodim
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNCEmpty
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Descent.ChartEnlarge
import Gln.AlgebraicGeometry.Resolution.Descent.ChartExtractFlat
import Gln.AlgebraicGeometry.Resolution.Descent.ChartFlatCompare
import Gln.AlgebraicGeometry.Resolution.Descent.EmbeddedAlgorithm
import Gln.AlgebraicGeometry.Resolution.Descent.ExtractLocality
import Gln.AlgebraicGeometry.Resolution.Descent.GoodChart
import Gln.AlgebraicGeometry.Resolution.Descent.LinearEmbeddings
import Gln.AlgebraicGeometry.Resolution.ForMathlib.KerFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

private def affineSpaceReindexIso (k : Type u) [Field k] {N M : Type u} (σ : N ≃ M) :
    affineSpaceIdx k M ≅ affineSpaceIdx k N where
  hom := AffineSpace.reindex σ (Spec (CommRingCat.of k))
  inv := AffineSpace.reindex σ.symm (Spec (CommRingCat.of k))
  hom_inv_id := by
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        AffineSpace.reindex_appTop_coord, Equiv.apply_symm_apply]
      simp
  inv_hom_id := by
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        AffineSpace.reindex_appTop_coord, Equiv.symm_apply_apply]
      simp

private def ulSumEquiv (n m : ℕ) :
    ULift.{u, 0} (Fin (n + m)) ≃ ULift.{u, 0} (Fin n ⊕ Fin m) :=
  Equiv.ulift.trans (finSumFinEquiv.symm.trans Equiv.ulift.symm)

private theorem locallyOfFiniteType_affineSpaceIdxStructOf (k : Type u) [Field k] (N : Type u)
    [Finite N] : AlgebraicGeometry.LocallyOfFiniteType (affineSpaceIdxStruct k N) := by
  unfold affineSpaceIdxStruct
  infer_instance

private theorem quasiCompact_affineSpaceIdxStructOf (k : Type u) [Field k] (N : Type u) :
    AlgebraicGeometry.QuasiCompact (affineSpaceIdxStruct k N) := by
  unfold affineSpaceIdxStruct
  infer_instance

private theorem irreducibleSpace_affineSpaceIdx (k : Type u) [Field k] (N : Type u) :
    IrreducibleSpace ↥(affineSpaceIdx k N) := by
  have : IrreducibleSpace ↥(Spec (CommRingCat.of k)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum k))
  infer_instance

private theorem flat_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : CategoryTheory.IsIso f) :
    AlgebraicGeometry.Flat f := by
  have := hf
  have : AlgebraicGeometry.IsOpenImmersion f := inferInstance
  infer_instance

private theorem princAlg_toBlowupSeq_congr (Alg : PrincAlg.{u}) (k : Type u) [Field k]
    [CharZero k] (X : Scheme.{u}) (q : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (I J : X.IdealSheafData) (hI : NonzeroOnComponents I)
    (hJ : NonzeroOnComponents J) (E F : List X.IdealSheafData) (hE : CoordinatesDef2 q E)
    (hF : CoordinatesDef2 q F) (hIJ : I = J) (hEF : E = F) :
    (Alg k X q I hI E hE).toBlowupSeq = (Alg k X q J hJ F hF).toBlowupSeq := by
  subst hIJ
  subst hEF
  rfl

theorem smooth_affineSpaceIdxStruct_finSumFin (hsm : AffineSpaceIsSmooth.{u}) (k : Type u)
    [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (affineSpaceIdxStruct k (ULift.{u, 0} (Fin n ⊕ Fin m))) := by
  have hs : AlgebraicGeometry.Smooth (affineSpaceIdxStruct k (ULift.{u, 0} (Fin (n + m)))) :=
    hsm k (n + m)
  have h : AffineSpace.reindex (ulSumEquiv n m) (Spec (CommRingCat.of k)) ≫
      affineSpaceIdxStruct k (ULift.{u, 0} (Fin (n + m))) =
      affineSpaceIdxStruct k (ULift.{u, 0} (Fin n ⊕ Fin m)) := by
    simp [affineSpaceIdxStruct]
  have : CategoryTheory.IsIso (AffineSpace.reindex (ulSumEquiv n m) (Spec (CommRingCat.of k))) :=
    ⟨AffineSpace.reindex (ulSumEquiv n m).symm (Spec (CommRingCat.of k)),
      (affineSpaceReindexIso k (ulSumEquiv n m)).hom_inv_id,
      (affineSpaceReindexIso k (ulSumEquiv n m)).inv_hom_id⟩
  have hiso : AlgebraicGeometry.Smooth
      (AffineSpace.reindex (ulSumEquiv n m) (Spec (CommRingCat.of k))) :=
    inferInstance
  rw [← h]
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth) _ _ hiso hs

theorem equiv_embeddedRuleOfPrinc_of_ambientIso (Alg : PrincAlg.{u}) (hAlg : IsPrincAlg Alg)
    (hw : ChartExtractionWorks Alg) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] (D D' : EmbeddingDatum k Y p)
    (Φ : D.ambient ≅ D'.ambient) (hΦ : Φ.hom ≫ D'.ambientStruct = D.ambientStruct)
    (hemb : D.emb ≫ Φ.hom = D'.emb) :
    (embeddedRuleOfPrinc Alg hw k Y p D).Equiv (embeddedRuleOfPrinc Alg hw k Y p D') := by
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact D'.emb := inferInstance
  have hiso : CategoryTheory.IsIso Φ.inv := ⟨Φ.hom, Φ.inv_hom_id, Φ.hom_inv_id⟩
  have : AlgebraicGeometry.Flat Φ.inv := flat_of_isIso Φ.inv hiso
  have : AlgebraicGeometry.Smooth Φ.inv := inferInstance
  have hsq : D'.emb ≫ Φ.inv = D.emb := by
    rw [← hemb, Category.assoc, Φ.hom_inv_id, Category.comp_id]
  have hpbk : IsPullback (𝟙 Y) D'.emb D.emb Φ.inv :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, hsq]⟩
  have hker : D'.emb.ker = D.emb.ker.comap Φ.inv := ker_eq_comap_ker_of_isPullback hpbk
  have hφp : Φ.inv ≫ D.ambientStruct = D'.ambientStruct := by
    rw [← hΦ, ← Category.assoc, Φ.inv_hom_id, Category.id_comp]
  have hI' : NonzeroOnComponents (D.emb.ker.comap Φ.inv) := by
    rw [← hker]
    exact D'.nonzeroOnComponents_ker
  have hpbseq := hAlg.smooth_pullback k D.ambient D.ambientStruct D.emb.ker
    D.nonzeroOnComponents_ker ([] : List D.ambient.IdealSheafData) D.sncEmpty
    D'.ambient D'.ambientStruct Φ.inv hφp hI' D'.sncEmpty
  have hseq : (Alg k D'.ambient D'.ambientStruct D'.emb.ker D'.nonzeroOnComponents_ker
        ([] : List D'.ambient.IdealSheafData) D'.sncEmpty).toBlowupSeq =
      (Alg k D'.ambient D'.ambientStruct (D.emb.ker.comap Φ.inv) hI'
        (List.map (fun Z => Z.comap Φ.inv) ([] : List D.ambient.IdealSheafData))
        D'.sncEmpty).toBlowupSeq :=
    princAlg_toBlowupSeq_congr Alg k D'.ambient D'.ambientStruct _ _ _ _ _ _ _ _ hker rfl
  have hpb2 : IsPullbackSeq Φ.inv (D'.toChartSetup Alg).ambientSeq
      (D.toChartSetup Alg).ambientSeq := by
    rw [EmbeddingDatum.toChartSetup_ambientSeq, EmbeddingDatum.toChartSetup_ambientSeq, hseq]
    exact hpbseq
  have hpbemb : IsPullback (𝟙 Y) (D'.toChartSetup Alg).emb (D.toChartSetup Alg).emb Φ.inv :=
    hpbk
  have hisoC : CategoryTheory.IsIso
      (show (D'.toChartSetup Alg).ambient ⟶ (D.toChartSetup Alg).ambient from Φ.inv) :=
    ⟨Φ.hom, Φ.inv_hom_id, Φ.hom_inv_id⟩
  have hflatC : AlgebraicGeometry.Flat
      (show (D'.toChartSetup Alg).ambient ⟶ (D.toChartSetup Alg).ambient from Φ.inv) :=
    flat_of_isIso _ hisoC
  have hres : IsPullbackSeq (𝟙 Y) (embeddedRuleOfPrinc Alg hw k Y p D')
      (embeddedRuleOfPrinc Alg hw k Y p D) :=
    ChartBaseChange.isPullbackSeq_prunedSeq
      (chartBaseChangeOfPullbackSeq (D.toChartSetup Alg) (D'.toChartSetup Alg) Φ.inv (𝟙 Y)
        hpbemb hpb2) (hw k Y p D) (hw k Y p D')
  exact (equiv_of_isPullbackSeq_id _ _ hres
    (hasProperCenters_embeddedRuleOfPrinc Alg hw k Y p D)).symm

def LocallyConstCodimGivesConstantCodim : Prop :=
  ∀ (k : Type u) [Field k] (X X' : Scheme.{u}) (q : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ] (c : ℕ),
    LocallyConstCodim q τ c → HasConstantCodim q τ c

def LinEmbsLocallyConstCodim : Prop :=
  ∀ (k : Type u) [Field k] (n m : ℕ),
    LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin n ⊕ Fin m)))
        (linEmbLeft k n m) m ∧
      LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin n ⊕ Fin m)))
        (linEmbRight k n m) n

theorem equiv_embeddedRuleOfPrinc_of_presentations (Alg : PrincAlg.{u}) (hAlg : IsPrincAlg Alg)
    (hw : ChartExtractionWorks Alg) (hsm : AffineSpaceIsSmooth.{u})
    (hcmp : TwoEmbeddingsComparable.{u}) (hcod : LocallyConstCodimGivesConstantCodim.{u})
    (hlin : LinEmbsLocallyConstCodim.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] (D D' : EmbeddingDatum k Y p)
    (P : EmbeddingPresentation D) (P' : EmbeddingPresentation D') :
    (embeddedRuleOfPrinc Alg hw k Y p D).Equiv (embeddedRuleOfPrinc Alg hw k Y p D') := by
  have hsA : AlgebraicGeometry.Smooth (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim))) :=
    hsm k P.dim
  have hsA' : AlgebraicGeometry.Smooth (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P'.dim))) :=
    hsm k P'.dim
  have hsB : AlgebraicGeometry.Smooth
      (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))) :=
    smooth_affineSpaceIdxStruct_finSumFin hsm k P.dim P'.dim
  have := locallyOfFiniteType_affineSpaceIdxStructOf k (ULift.{u, 0} (Fin P.dim))
  have := locallyOfFiniteType_affineSpaceIdxStructOf k (ULift.{u, 0} (Fin P'.dim))
  have := locallyOfFiniteType_affineSpaceIdxStructOf k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have := quasiCompact_affineSpaceIdxStructOf k (ULift.{u, 0} (Fin P.dim))
  have := quasiCompact_affineSpaceIdxStructOf k (ULift.{u, 0} (Fin P'.dim))
  have := quasiCompact_affineSpaceIdxStructOf k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have := irreducibleSpace_affineSpaceIdx k (ULift.{u, 0} (Fin P.dim))
  have := irreducibleSpace_affineSpaceIdx k (ULift.{u, 0} (Fin P'.dim))
  have := irreducibleSpace_affineSpaceIdx k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have hciL : AlgebraicGeometry.IsClosedImmersion (linEmbLeft k P.dim P'.dim) :=
    isClosedImmersion_linEmbLeft k P.dim P'.dim
  have hciR : AlgebraicGeometry.IsClosedImmersion (linEmbRight k P.dim P'.dim) :=
    isClosedImmersion_linEmbRight k P.dim P'.dim
  have : AlgebraicGeometry.IsClosedImmersion (D.emb ≫ P.toAffine) := inferInstance
  have : AlgebraicGeometry.IsClosedImmersion (D'.emb ≫ P'.toAffine) := inferInstance
  have hker1 : NonzeroOnComponents (Scheme.Hom.ker (D.emb ≫ P.toAffine)) :=
    nonzeroOnComponents_ker_comp D.emb P.toAffine D.nonzeroOnComponents_ker
  have hker1' : NonzeroOnComponents (Scheme.Hom.ker (D'.emb ≫ P'.toAffine)) :=
    nonzeroOnComponents_ker_comp D'.emb P'.toAffine D'.nonzeroOnComponents_ker
  have hsnc1 : CoordinatesDef2 (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim)))
      ([] : List (affineSpaceIdx k (ULift.{u, 0} (Fin P.dim))).IdealSheafData) :=
    coordinates_lemma29 (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim)))
  have hsnc1' : CoordinatesDef2 (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P'.dim)))
      ([] : List (affineSpaceIdx k (ULift.{u, 0} (Fin P'.dim))).IdealSheafData) :=
    coordinates_lemma29 (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P'.dim)))
  have hsncB : CoordinatesDef2 (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      ([] : List
        (affineSpaceIdx k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))).IdealSheafData) :=
    coordinates_lemma29 (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
  have hcd1 : HasConstantCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim)))
      P.toAffine P.codimBound :=
    hcod k D.ambient (affineSpaceIdx k (ULift.{u, 0} (Fin P.dim)))
      (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.codimBound
      P.locallyConstCodim
  have hcd1' : HasConstantCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P'.dim)))
      P'.toAffine P'.codimBound :=
    hcod k D'.ambient (affineSpaceIdx k (ULift.{u, 0} (Fin P'.dim)))
      (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.codimBound
      P'.locallyConstCodim
  have hker2 : NonzeroOnComponents
      (Scheme.Hom.ker ((D.emb ≫ P.toAffine) ≫ linEmbLeft k P.dim P'.dim)) :=
    nonzeroOnComponents_ker_comp (D.emb ≫ P.toAffine) (linEmbLeft k P.dim P'.dim) hker1
  have hker2' : NonzeroOnComponents
      (Scheme.Hom.ker ((D'.emb ≫ P'.toAffine) ≫ linEmbRight k P.dim P'.dim)) :=
    nonzeroOnComponents_ker_comp (D'.emb ≫ P'.toAffine) (linEmbRight k P.dim P'.dim) hker1'
  have hcd2 : HasConstantCodim
      (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (linEmbLeft k P.dim P'.dim) P'.dim :=
    hcod k (affineSpaceIdx k (ULift.{u, 0} (Fin P.dim)))
      (affineSpaceIdx k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (linEmbLeft k P.dim P'.dim) P'.dim (hlin k P.dim P'.dim).1
  have hcd2' : HasConstantCodim
      (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (linEmbRight k P.dim P'.dim) P.dim :=
    hcod k (affineSpaceIdx k (ULift.{u, 0} (Fin P'.dim)))
      (affineSpaceIdx k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (linEmbRight k P.dim P'.dim) P.dim (hlin k P.dim P'.dim).2
  have hciL2 : AlgebraicGeometry.IsClosedImmersion
      (show (D.enlarge (affineSpaceIdx k (ULift.{u, 0} (Fin P.dim)))
            (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.toAffine_comp
            hker1 hsnc1).ambient ⟶
          affineSpaceIdx k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)) from
        linEmbLeft k P.dim P'.dim) :=
    isClosedImmersion_linEmbLeft k P.dim P'.dim
  have hciR2 : AlgebraicGeometry.IsClosedImmersion
      (show (D'.enlarge (affineSpaceIdx k (ULift.{u, 0} (Fin P'.dim)))
            (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.toAffine_comp
            hker1' hsnc1').ambient ⟶
          affineSpaceIdx k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)) from
        linEmbRight k P.dim P'.dim) :=
    isClosedImmersion_linEmbRight k P.dim P'.dim
  have e1 := D.equiv_embeddedRuleOfPrinc_enlarge Alg hAlg hw
    (affineSpaceIdx k (ULift.{u, 0} (Fin P.dim)))
    (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.toAffine_comp hker1 hsnc1
    P.codimBound P.one_le_codimBound hcd1
  have e2 := (D.enlarge (affineSpaceIdx k (ULift.{u, 0} (Fin P.dim)))
      (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.toAffine_comp hker1
      hsnc1).equiv_embeddedRuleOfPrinc_enlarge Alg hAlg hw
      (affineSpaceIdx k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (linEmbLeft k P.dim P'.dim) (linEmbLeft_comp_struct k P.dim P'.dim) hker2 hsncB
      P'.dim P'.one_le_dim hcd2
  have e1' := D'.equiv_embeddedRuleOfPrinc_enlarge Alg hAlg hw
    (affineSpaceIdx k (ULift.{u, 0} (Fin P'.dim)))
    (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.toAffine_comp hker1'
    hsnc1' P'.codimBound P'.one_le_codimBound hcd1'
  have e2' := (D'.enlarge (affineSpaceIdx k (ULift.{u, 0} (Fin P'.dim)))
      (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.toAffine_comp hker1'
      hsnc1').equiv_embeddedRuleOfPrinc_enlarge Alg hAlg hw
      (affineSpaceIdx k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (linEmbRight k P.dim P'.dim) (linEmbRight_comp_struct k P.dim P'.dim) hker2' hsncB
      P.dim P.one_le_dim hcd2'
  have hc1 : (D.emb ≫ P.toAffine) ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim)) = p := by
    rw [Category.assoc, P.toAffine_comp, D.comp_eq]
  have hc2 : (D'.emb ≫ P'.toAffine) ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin P'.dim)) = p := by
    rw [Category.assoc, P'.toAffine_comp, D'.comp_eq]
  obtain ⟨Φ, hΦ1, hΦ2⟩ :=
    hcmp k Y p P.dim P'.dim (D.emb ≫ P.toAffine) (D'.emb ≫ P'.toAffine) hc1 hc2
  have hembL : (D.emb ≫ P.toAffine) ≫ linEmbLeft k P.dim P'.dim =
      AffineSpace.homOfVector p (coordVectorLeft P.dim P'.dim (D.emb ≫ P.toAffine)) :=
    comp_linEmbLeft P.dim P'.dim p (D.emb ≫ P.toAffine) hc1
  have hembR : (D'.emb ≫ P'.toAffine) ≫ linEmbRight k P.dim P'.dim =
      AffineSpace.homOfVector p (coordVectorRight P.dim P'.dim (D'.emb ≫ P'.toAffine)) :=
    comp_linEmbRight P.dim P'.dim p (D'.emb ≫ P'.toAffine) hc2
  have hfin : ((D.emb ≫ P.toAffine) ≫ linEmbLeft k P.dim P'.dim) ≫ Φ.hom =
      (D'.emb ≫ P'.toAffine) ≫ linEmbRight k P.dim P'.dim := by
    rw [hembL, hembR]
    exact hΦ2
  have e3 := equiv_embeddedRuleOfPrinc_of_ambientIso Alg hAlg hw k Y p
    ((D.enlarge (affineSpaceIdx k (ULift.{u, 0} (Fin P.dim)))
        (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.toAffine_comp hker1
        hsnc1).enlarge (affineSpaceIdx k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (linEmbLeft k P.dim P'.dim) (linEmbLeft_comp_struct k P.dim P'.dim) hker2 hsncB)
    ((D'.enlarge (affineSpaceIdx k (ULift.{u, 0} (Fin P'.dim)))
        (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.toAffine_comp hker1'
        hsnc1').enlarge (affineSpaceIdx k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (affineSpaceIdxStruct k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (linEmbRight k P.dim P'.dim) (linEmbRight_comp_struct k P.dim P'.dim) hker2' hsncB)
    Φ hΦ1 hfin
  exact e1.trans (e2.trans (e3.trans (e1'.trans e2').symm))

theorem isGoodDatumInvariant_embeddedRuleOfPrinc (Alg : PrincAlg.{u}) (hAlg : IsPrincAlg Alg)
    (hw : ChartExtractionWorks Alg) (hsm : AffineSpaceIsSmooth.{u})
    (hcmp : TwoEmbeddingsComparable.{u}) (hcod : LocallyConstCodimGivesConstantCodim.{u})
    (hlin : LinEmbsLocallyConstCodim.{u}) :
    (embeddedRuleOfPrinc Alg hw).IsGoodDatumInvariant := by
  intro k _ _ Y p _ _ _ _ D D' P P'
  exact equiv_embeddedRuleOfPrinc_of_presentations Alg hAlg hw hsm hcmp hcod hlin k Y p D D' P P'

end Hironaka

end
