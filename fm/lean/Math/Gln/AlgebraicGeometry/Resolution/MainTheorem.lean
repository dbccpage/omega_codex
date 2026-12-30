import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProper
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNCClopenRestrict
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineCase
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineCentersSing
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineEmbedding
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineExtractInputs
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineFrozenConditions
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineSpaceInputs
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineTowerFacts
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Resolution.ExtractComponents
import Gln.AlgebraicGeometry.Resolution.Resolution.ExtractSingBoundary
import Gln.AlgebraicGeometry.Resolution.Resolution.GlobalFromAffineRelDim
import Gln.AlgebraicGeometry.Resolution.Resolution.KollarPrincipalization
import Gln.AlgebraicGeometry.Resolution.Resolution.StrongResolution
import Gln.AlgebraicGeometry.Resolution.Resolution.TwoEmbeddings
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

theorem isStrongResolution_kollarAffineRule (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] :
    IsStrongResolution k Y p (kollarAffineRule k Y p) := by
  have hiso : ExtractionIsolates kollarPrincipalization.{u} affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth :=
    extractionIsolates_of_chartIsolation kollarPrincipalization.{u}
      chartIsolation_kollarPrincipalization
  have hSmooth : AffineFrozenSmooth kollarPrincipalization.{u} affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth :=
    affineFrozenSmooth kollarPrincipalization.{u} affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth
  have hCenters : AffineCentersOverSing kollarPrincipalization.{u} affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth extractionWorks_kollarPrincipalization :=
    affineCentersOverSing_kollarPrincipalization
  show IsStrongResolution k Y p
    (extractedAffineRule kollarPrincipalization.{u} affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth extractionWorks_kollarPrincipalization k Y p)
  exact isStrongResolution_prunedSeq kollarPrincipalization.{u} affineEmbedsInAffineSpace
    resolution_lemma35 affineSpaceIsSmooth extractionWorks_kollarPrincipalization
    (resolution_lemma1 kollarPrincipalization.{u}
      isPrincAlg_kollarPrincipalization affineEmbedsInAffineSpace resolution_lemma35
      affineSpaceIsSmooth)
    hSmooth
    (affineFrozenDense kollarPrincipalization.{u} affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth)
    hCenters
    (affineFrozenClopenInCenter kollarPrincipalization.{u} affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth)
    (affineFrozenOffBoundary kollarPrincipalization.{u} affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth)
    (affineFrozenSingEqBoundary kollarPrincipalization.{u} affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth hiso hSmooth
      extractionWorks_kollarPrincipalization hCenters)
    (resolution_lemma3 kollarPrincipalization.{u} affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth)
    (affineLevelsSmooth kollarPrincipalization.{u} affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth)
    (resolution_lemma2 kollarPrincipalization.{u} affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth)
    sncRestrictsToClopen blowupIsProper k Y p

theorem strongResolutionOfSingularitiesCharZeroRelDim_holds :
    StrongResolutionOfSingularitiesCharZeroRelDim.{u} :=
  strongResolutionOfSingularitiesCharZeroRelDim_of_princAlg kollarPrincipalization.{u}
    affineEmbedsInAffineSpace resolution_lemma35 affineSpaceIsSmooth
    isPrincAlg_kollarPrincipalization
    chartExtractionWorks_kollarPrincipalization
    extractionWorks_kollarPrincipalization
    twoEmbeddingsComparable
    isStrongResolution_kollarAffineRule

theorem weakResolutionOfSingularitiesCharZero_holds :
    WeakResolutionOfSingularitiesCharZero.{u} := by
  obtain ⟨R, hR, _, _⟩ := strongResolutionOfSingularitiesCharZeroRelDim_holds.{u}
  intro k _ _ X f _ _ _
  exact ⟨(R k X f).top, (R k X f).topMap, (hR k X f).1, (hR k X f).2.1,
    (hR k X f).2.2.1, (hR k X f).2.2.2.1⟩

end Hironaka
