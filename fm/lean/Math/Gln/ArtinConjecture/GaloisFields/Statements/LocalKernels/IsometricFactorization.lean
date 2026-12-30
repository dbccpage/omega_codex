import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.FactorizationAtPlace
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.IsometricOrbitalFactorisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

section glob
variable {k : Fld} [NumberField k] [IsCMField k]
def HFactB {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r' : ℕ) : Prop :=
  ∀ v (D D' : FiniteLocalData g n), D.IsAdmissibleLocalData₂ → D'.IsAdmissibleLocalData₂ → (∀ w ≠ v, D.AgreeAtPlace₂ D' w) →
    ∃ H₀ : RamanujanSelberg.G k (r' + 1) → ℂ, (∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v, ∀ y a, H₀ (a * RamanujanSelberg.finitePlaceEmbedding w y) = H₀ a) ∧
      (∀ h : (places k).split v, ∃ e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K,
        Continuous e ∧ Continuous e.symm ∧ (∀ y, ‖e y‖ = ‖y‖) ∧
        (∀ a : k, e (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a)) ∧
        ∀ a : RamanujanSelberg.G k (r' + 1),
          g.H (2 * n + 1) (r' + 1) (S.Φa * D.Φ) ab a = H₀ a * (g.Qs v h).SplitSliceIntegral (2 * n + 1) (r' + 1) (D.Φs v h)
            (cpt (g.Qs v h).w a) (Matrix.GeneralLinearGroup.map e.toRingHom (cpt (conjOf (g.Qs v h).w) a)) ∧
          g.H (2 * n + 1) (r' + 1) (S.Φa * D'.Φ) ab a = H₀ a * (g.Qs v h).SplitSliceIntegral (2 * n + 1) (r' + 1) (D'.Φs v h)
            (cpt (g.Qs v h).w a) (Matrix.GeneralLinearGroup.map e.toRingHom (cpt (conjOf (g.Qs v h).w) a))) ∧
      (∀ h : ¬ (places k).split v, ∀ a : RamanujanSelberg.G k (r' + 1),
        g.H (2 * n + 1) (r' + 1) (S.Φa * D.Φ) ab a = H₀ a * (g.Qi v h).InertSliceIntegral (2 * n + 1) (r' + 1) (D.Φi v h)
          (cpt (g.Qi v h).w a) ∧
        g.H (2 * n + 1) (r' + 1) (S.Φa * D'.Φ) ab a = H₀ a * (g.Qi v h).InertSliceIntegral (2 * n + 1) (r' + 1) (D'.Φi v h)
          (cpt (g.Qi v h).w a))
end glob

def KernelFactorizationIsometric : Prop := ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftIntegralIndepOfPlaces → ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftB → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → IsobaricDataBorel → ArtinGalois.PW.TwNorm →
  ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SatakeBoundAndDual → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.PerPlaceLocalIdentityUnitary → SliceN' → SMa' →
  MeasurableDensitySpectralMeasure → TrMeas → TrEx → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → Unimod → PsiLoc →
  ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => ∀ r', r = r' + 1 → HFactB T gc g n O κ Tw S M r'
end ArtinGalois.AutomorphicHeckeAnalysis.IsometricOrbitalFactorisation
