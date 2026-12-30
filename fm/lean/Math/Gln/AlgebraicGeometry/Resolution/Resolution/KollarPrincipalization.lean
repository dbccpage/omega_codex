import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProper
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupSubscheme
import Gln.AlgebraicGeometry.Resolution.Coordinates.AffineSpaceCoordinates
import Gln.AlgebraicGeometry.Resolution.Descent.ChartLocality
import Gln.AlgebraicGeometry.Resolution.Descent.EmbeddedAlgorithm
import Gln.AlgebraicGeometry.Resolution.Descent.GluingExistence
import Gln.AlgebraicGeometry.Resolution.Descent.SmoothChartBaseChange
import Gln.AlgebraicGeometry.Resolution.Isolation.ChartInputs
import Gln.AlgebraicGeometry.Resolution.Isolation.ChartIsolationStep
import Gln.AlgebraicGeometry.Resolution.Isolation.Step
import Gln.AlgebraicGeometry.Resolution.Isolation.VanishingConcrete
import Gln.AlgebraicGeometry.Resolution.Isolation.VanishingInput
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.ClosedEmbeddingCodim
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedCorrect
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarRulesCorrect
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincAssembly
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.RadicalCenter
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineCase
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineEmbedding
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineSpaceInputs
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartBlowup
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Resolution.ExtractBlowup
import Gln.AlgebraicGeometry.Resolution.Resolution.StrongResolution

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem kollarRules_correct :
    (kollarRules blowupRestrictsToClosedSubscheme.{u}).Correct :=
  correct_kollarRules blowupRestrictsToClosedSubscheme

noncomputable abbrev kollarPrincipalization : PrincAlg.{u} :=
  kollarPrincipalizationOf blowupRestrictsToClosedSubscheme radicalCenterProp.{u}

theorem extractionIsolates_of_chartIsolation (A : PrincAlg.{u}) (h : ChartIsolation.{u} A) :
    ExtractionIsolates.{u} A affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth := by
  intro k _ _ Y pY _ _ _ _ i hi
  exact h k Y pY
    (affineSpaceChart affineEmbedsInAffineSpace resolution_lemma35
      affineSpaceIsSmooth k Y pY) i hi

theorem chartIsolationInputs_kollarPrincipalization :
    Isolation.ChartIsolationInputs Isolation.vanishingRule.{u} kollarPrincipalization.{u} := by
  have h : Isolation.reducedVanishing.{u} = Isolation.vanishingRule.{u} := by
    funext X T
    rw [Isolation.vanishingRule_apply]
    rfl
  have h2 := Isolation.chartIsolationInputs_reducedVanishing kollarPrincipalization.{u}
  rwa [h] at h2

theorem chartIsolation_kollarPrincipalization :
    ChartIsolation.{u} kollarPrincipalization.{u} :=
  Isolation.chartIsolation_kollarPrincipalizationOf Isolation.vanishingGeomInput.{u}
    blowupRestrictsToClosedSubscheme.{u} kollarRules_correct radicalCenterProp.{u}
    chartIsolationInputs_kollarPrincipalization.{u}

theorem chartExtractionWorks_kollarPrincipalization :
    ChartExtractionWorks kollarPrincipalization.{u} :=
  chartExtractionWorks_of_chartIsolation kollarPrincipalization.{u}
    chartIsolation_kollarPrincipalization

theorem extractionWorks_kollarPrincipalization :
    ExtractionWorks kollarPrincipalization.{u} affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth :=
  extractionWorks_of_extractionIsolates kollarPrincipalization.{u} affineEmbedsInAffineSpace
    resolution_lemma35 affineSpaceIsSmooth
    (extractionIsolates_of_chartIsolation kollarPrincipalization.{u}
      chartIsolation_kollarPrincipalization)
    (extractAmbientNoetherian kollarPrincipalization.{u} affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth)
    blowupRestrictsToClosedSubscheme

theorem isPrincAlg_kollarPrincipalization : IsPrincAlg kollarPrincipalization.{u} :=
  isPrincAlg_kollarPrincipalizationOf blowupRestrictsToClosedSubscheme kollarRules_correct
    radicalCenterProp
    (closedEmbeddingCompat (kollarRules blowupRestrictsToClosedSubscheme) kollarRules_correct)

noncomputable def kollarAffineRule : AffineRule.{u} :=
  extractedAffineRule kollarPrincipalization.{u} affineEmbedsInAffineSpace
    resolution_lemma35 affineSpaceIsSmooth extractionWorks_kollarPrincipalization

end Hironaka
