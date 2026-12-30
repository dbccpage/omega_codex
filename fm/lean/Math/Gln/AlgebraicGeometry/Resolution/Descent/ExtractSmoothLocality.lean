import Mathlib
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Descent.AmbientSmoothPullback
import Gln.AlgebraicGeometry.Resolution.Descent.ChartIndependenceInputs
import Gln.AlgebraicGeometry.Resolution.Descent.ChartLocality
import Gln.AlgebraicGeometry.Resolution.Descent.EmbeddedAlgorithm
import Gln.AlgebraicGeometry.Resolution.Descent.ExtractLocality
import Gln.AlgebraicGeometry.Resolution.Descent.GraphChartPresentation
import Gln.AlgebraicGeometry.Resolution.Descent.GraphChartProof
import Gln.AlgebraicGeometry.Resolution.Descent.PresentedSelection
import Gln.AlgebraicGeometry.Resolution.Descent.PresentedSmoothBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

theorem smoothPullbackAmbientChart_of_affineSpaceSmooth (hsm : AffineSpaceIsSmooth.{u}) :
    SmoothPullbackAmbientChart.{u} :=
  smoothPullbackAmbientChart_of_graphChart hsm smoothPullbackGraphChart

theorem isOpenImmersionCompatible_extractedAffineRule_of_smoothPullbackAmbientChart
    (A : PrincAlg.{u})
    (hAlg : IsPrincAlg A) (hw : ChartExtractionWorks A)
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsncE : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (hex : ExtractionWorks A hemb hsncE hsm)
    (hcmp : TwoEmbeddingsComparable.{u}) (hS : SmoothPullbackAmbientChart.{u}) :
    IsOpenImmersionCompatible (extractedAffineRule A hemb hsncE hsm hex) := by
  have h := isOpenImmersionCompatible_toAffineRule_of_presented (embeddedRuleOfPrinc A hw)
    (affineSpacePresentedSelection hemb hsncE hsm)
    (isGoodDatumInvariant_embeddedRuleOfPrinc_of_inputs A hAlg hw hsm hcmp)
    (embeddedRuleOfPrinc_isSmoothAmbientCompatible A hAlg hw)
    (hasProperCenters_embeddedRuleOfPrinc A hw) hS hsm descent_lemma16
  rw [descent_lemma1,
    toAffineRule_embeddedRuleOfPrinc A hw hemb hsncE hsm hex] at h
  exact h

theorem isEtaleCoverCompatible_extractedAffineRule_of_smoothPullbackAmbientChart
    (A : PrincAlg.{u})
    (hAlg : IsPrincAlg A) (hw : ChartExtractionWorks A)
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsncE : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (hex : ExtractionWorks A hemb hsncE hsm)
    (hcmp : TwoEmbeddingsComparable.{u}) (hS : SmoothPullbackAmbientChart.{u}) :
    IsEtaleCoverCompatible (extractedAffineRule A hemb hsncE hsm hex) := by
  have h := isEtaleCoverCompatible_toAffineRule_of_presented (embeddedRuleOfPrinc A hw)
    (affineSpacePresentedSelection hemb hsncE hsm)
    (isGoodDatumInvariant_embeddedRuleOfPrinc_of_inputs A hAlg hw hsm hcmp)
    (embeddedRuleOfPrinc_isSmoothAmbientCompatible A hAlg hw)
    (hasProperCenters_embeddedRuleOfPrinc A hw) hS hsm descent_lemma16
  rw [descent_lemma1,
    toAffineRule_embeddedRuleOfPrinc A hw hemb hsncE hsm hex] at h
  exact h

theorem isOpenImmersionCompatible_extractedAffineRule (A : PrincAlg.{u})
    (hAlg : IsPrincAlg A) (hw : ChartExtractionWorks A)
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsncE : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (hex : ExtractionWorks A hemb hsncE hsm)
    (hcmp : TwoEmbeddingsComparable.{u}) :
    IsOpenImmersionCompatible (extractedAffineRule A hemb hsncE hsm hex) :=
  isOpenImmersionCompatible_extractedAffineRule_of_smoothPullbackAmbientChart A hAlg hw hemb hsncE
    hsm hex hcmp (smoothPullbackAmbientChart_of_affineSpaceSmooth hsm)

theorem isEtaleCoverCompatible_extractedAffineRule (A : PrincAlg.{u})
    (hAlg : IsPrincAlg A) (hw : ChartExtractionWorks A)
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsncE : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (hex : ExtractionWorks A hemb hsncE hsm)
    (hcmp : TwoEmbeddingsComparable.{u}) :
    IsEtaleCoverCompatible (extractedAffineRule A hemb hsncE hsm hex) :=
  isEtaleCoverCompatible_extractedAffineRule_of_smoothPullbackAmbientChart A hAlg hw hemb hsncE
    hsm hex hcmp (smoothPullbackAmbientChart_of_affineSpaceSmooth hsm)

theorem isFieldExtCompatible_extractedAffineRule (A : PrincAlg.{u})
    (hAlg : IsPrincAlg A) (hw : ChartExtractionWorks A)
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsncE : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (hex : ExtractionWorks A hemb hsncE hsm)
    (hcmp : TwoEmbeddingsComparable.{u}) :
    IsFieldExtCompatible (extractedAffineRule A hemb hsncE hsm hex) := by
  have h := isFieldExtCompatible_toAffineRule_of_presented (embeddedRuleOfPrinc A hw)
    (affineSpacePresentedSelection hemb hsncE hsm)
    (isGoodDatumInvariant_embeddedRuleOfPrinc_of_inputs A hAlg hw hsm hcmp)
    (embeddedRuleOfPrinc_isFieldExtCompatible A hAlg hw) descent_lemma16
  rw [descent_lemma1,
    toAffineRule_embeddedRuleOfPrinc A hw hemb hsncE hsm hex] at h
  exact h

theorem isPullbackSeq_extractedAffineRule_of_smooth (A : PrincAlg.{u})
    (hAlg : IsPrincAlg A) (hw : ChartExtractionWorks A)
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsncE : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (hex : ExtractionWorks A hemb hsncE hsm)
    (hcmp : TwoEmbeddingsComparable.{u})
    (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) (pV : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType pY] [AlgebraicGeometry.QuasiCompact pY]
    [AlgebraicGeometry.LocallyOfFiniteType pV] [AlgebraicGeometry.QuasiCompact pV]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ pY = pV) :
    IsPullbackSeq u (extractedAffineRule A hemb hsncE hsm hex k V pV)
      (extractedAffineRule A hemb hsncE hsm hex k Y pY) := by
  have h := isPullbackSeq_presentedChart_of_smooth (embeddedRuleOfPrinc A hw)
    (affineSpacePresentedSelection hemb hsncE hsm)
    (isGoodDatumInvariant_embeddedRuleOfPrinc_of_inputs A hAlg hw hsm hcmp)
    (embeddedRuleOfPrinc_isSmoothAmbientCompatible A hAlg hw)
    (hasProperCenters_embeddedRuleOfPrinc A hw)
    (smoothPullbackAmbientChart_of_affineSpaceSmooth hsm) hsm descent_lemma16
    k Y V pY pV u r hu
  rw [descent_lemma1] at h
  rw [← toAffineRule_embeddedRuleOfPrinc A hw hemb hsncE hsm hex,
    EmbeddedRule.toAffineRule_apply, EmbeddedRule.toAffineRule_apply]
  exact h

end Hironaka
