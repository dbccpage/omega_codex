import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SliceRegularity
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.KernelFactorizationAtPlace₂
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
        Continuous e ∧ Continuous e.symm ∧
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

def KernelFactorizationAtPlace : Prop := ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftIntegralIndepOfPlaces → ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftB → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → IsobaricDataBorel → ArtinGalois.PW.TwNorm →
  ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SatakeBoundAndDual → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.PerPlaceLocalIdentityUnitary → SliceN' → SMa' →
  MeasurableDensitySpectralMeasure → TrMeas → TrEx → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → Unimod → PsiLoc →
  ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => ∀ r', r = r' + 1 → HFactB T gc g n O κ Tw S M r'

def SplitLocalKernelFiniteSlices : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions fun F k _ _ _ _ _ => ∀ (G : Glob F k) (Q : QS G) (m r' : ℕ) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → 2 * (r' + 1) < m + 1 →
  ∃ (J : Finset ℤ) (U₁ : Subgroup (Q.x.G (r' + 1))), IsOpen (U₁ : Set (Q.x.G (r' + 1))) ∧
    IsCompact (U₁ : Set (Q.x.G (r' + 1))) ∧
    (∀ t ∉ J, ∀ a₁ a₂ : Q.x.G (r' + 1), ‖a₁.val.det‖ * ‖a₂.val.det‖ = (Q.x.q : ℝ) ^ t →
      Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a₁ a₂ = 0) ∧
    (∀ a₁ a₂ p₁ p₂ : Q.x.G (r' + 1), p₁ ∈ U₁ → p₂ ∈ U₁ → Q.SplitSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p₁) (a₂ * p₂) = Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a₁ a₂) ∧
    Continuous (fun a : Q.x.G (r' + 1) × Q.x.G (r' + 1) => Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a.1 a.2) ∧
    ∀ t : ℤ, HasCompactSupport (fun a : Q.x.G (r' + 1) × Q.x.G (r' + 1) =>
      if ‖a.1.val.det‖ * ‖a.2.val.det‖ = (Q.x.q : ℝ) ^ t then Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a.1 a.2 else 0)

def InertLocalKernelFiniteSlices : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions fun F k _ _ _ _ _ => ∀ (G : Glob F k) (Q : QL G) (m r' : ℕ) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → 2 * (r' + 1) < m + 1 →
  ∃ (J : Finset ℤ) (U₁ : Subgroup (Q.x.G (r' + 1))), IsOpen (U₁ : Set (Q.x.G (r' + 1))) ∧
    IsCompact (U₁ : Set (Q.x.G (r' + 1))) ∧
    (∀ t ∉ J, ∀ a : Q.x.G (r' + 1), ‖a.val.det‖ = (Q.x.q : ℝ) ^ t → Q.InertSliceIntegral (m + 1) (r' + 1) Φ a = 0) ∧
    (∀ a p : Q.x.G (r' + 1), p ∈ U₁ → Q.InertSliceIntegral (m + 1) (r' + 1) Φ (a * p) = Q.InertSliceIntegral (m + 1) (r' + 1) Φ a) ∧
    Continuous (fun a : Q.x.G (r' + 1) => Q.InertSliceIntegral (m + 1) (r' + 1) Φ a) ∧
    ∀ t : ℤ, HasCompactSupport (fun a : Q.x.G (r' + 1) =>
      if ‖a.val.det‖ = (Q.x.q : ℝ) ^ t then Q.InertSliceIntegral (m + 1) (r' + 1) Φ a else 0)
end ArtinGalois.AutomorphicHeckeAnalysis.KernelFactorizationAtPlace₂
