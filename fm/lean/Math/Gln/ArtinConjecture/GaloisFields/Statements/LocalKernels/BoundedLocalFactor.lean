import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardSystems
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.UnitaryCentralCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.AdelicFubini
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8
def Bdd {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {n : ℕ} (v : (places k).V) (D : FiniteLocalData g n) : Prop :=
  ∃ B : ℝ, ∀ s : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → ‖if h : (places k).split v then D.Φs v h (cpt (g.Qs v h).w s).val
    else D.Φi v h (cpt (g.Qi v h).w s).val‖ ≤ B
section body
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
  (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ)
def BoundedLocalFactorComparisonAt (Mv : LocalMeanFamily T g n r) : Prop :=
  ∀ (P : Finset (places k).V) v (D D' : FiniteLocalData g n), v ∈ P → D.IsAdmissibleLocalData₂ → D'.IsAdmissibleLocalData₂ → (∀ w ≠ v, D.AgreeAtPlace₂ D' w) → Bdd v D → Bdd v D' → HasLocalMean T g n r M v D → HasLocalMean T g n r M v D' →
    (∀ c, Continuous (Mv v D c) ∧ Continuous (Mv v D' c)) → ∀ Λ Λ' : ConfigurationMeasure k,
    IsLamP g _ r (S.Φa * D.Φ) M P Λ → IsLamP g _ r (S.Φa * D'.Φ) M P Λ' →
    ∀ (c : Cf (base T) r) (F : (Fin c.1 → ℝ) → ℂ), Continuous F → HasCompactSupport F →
      ∫ t, F t * Mv v D' c t * Λ.d c.2.1 t ∂Λ.ν c.2.1 = ∫ t, F t * Mv v D c t * Λ'.d c.2.1 t ∂Λ'.ν c.2.1
end body
def BoundedLocalFactorComparison : Prop := ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => BoundedLocalFactorComparisonAt (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) (MvC T g n r M)
def PerPlaceLocalIdentityUnitary : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions fun F k _ _ _ _ _ => ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  InertLocalIdentityUnitary G m r' ∧ SplitLocalIdentityUnitary G m r'
def BoundedLocalVariation : Prop := ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftIntegralIndepOfPlaces → ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftB → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → IsobaricDataBorel → ArtinGalois.PW.TwNorm → ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso →
  Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SatakeBoundAndDual → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → PerPlaceLocalIdentityUnitary → SliceN' → SMa' → MeasurableDensitySpectralMeasure → TrMeas → TrEx → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → Unimod → PsiLoc → BoundedLocalFactorComparison
def MeanLimitOfUnitaryLocalIdentity : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SatakeBoundAndDual → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → PerPlaceLocalIdentityUnitary → L6 → ArtinGalois.AutomorphicHeckeAnalysis.L6.MeanFactorsOverPlaces → ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalMeanContinuationBound → TrEx → TrMeas →
  ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ArtinGalois.PW.MemShape → ArtinGalois.DeligneLocalConstants.Loc → ArtinGalois.AutomorphicHeckeAnalysis.L10.StandardSystemMeanProductLimit
def J : Prop := BoundedLocalFactorComparison → ArtinGalois.AutomorphicHeckeAnalysis.L10.StandardSystemMeanProductLimit → ArtinGalois.AutomorphicHeckeAnalysis.L10.StandardSystemTruncationsExist → ArtinGalois.AutomorphicHeckeAnalysis.L10.StandardSystemTruncationsConverge → ArtinGalois.AutomorphicHeckeAnalysis.L10.StandardSystemTruncationsAgree → ArtinGalois.AutomorphicHeckeAnalysis.L10.StandardSystemEstimate
end ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor
