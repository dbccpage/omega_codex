import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalAveraging
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces

section glob
variable {k : Fld} [NumberField k] [IsCMField k]

def PlacesAbove₄ (g : GlobalChoices k) (v : (places k).V) : Finset (RamanujanSelberg.Pl k) :=
  if h : (places k).split v then {(g.Qs v h).w, conjOf (g.Qs v h).w} else {(g.Qi v h).w}

def IsRegularSliceOffPlace {r : ℕ} (Z : Fix k r) (Sg T : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k r → ℂ) : Prop :=
  T ⊆ Sg ∧ Z.Unr Sg ∧ Measurable h₀ ∧
  (∀ j : ℕ, ∀ h : GT T r → ℂ, IsLocallyConstant h → HasCompactSupport h → ∃ L B, 0 < L ∧ 0 ≤ B ∧
    Z.InPoincareClosure Sg (Z.P fun g => h₀ g * h (prT T g)) ∧ Lev L (Z.P fun g => h₀ g * h (prT T g)) ∧
    Z.Sob j B (Z.P fun g => h₀ g * h (prT T g)) ∧
    ∀ g, IntegrableOn (fun u : AdelicUpperUnipotent k r => ∑' a : RationalGeneralLinear k r, ‖h₀ (u.1⁻¹ * a.1 * g) * h (prT T (u.1⁻¹ * a.1 * g))‖) Z.DU Z.μU ∧
      ∀ u : AdelicUpperUnipotent k r, Summable fun a : RationalGeneralLinear k r => ‖h₀ (u.1⁻¹ * a.1 * g) * h (prT T (u.1⁻¹ * a.1 * g))‖) ∧
  (∀ u : AdelicUpperUnipotent k r, (∀ w ∉ T, cpt w u.1 = 1) → (∀ i j, (u.1.val i j).1 = if i = j then 1 else 0) → ∀ g, h₀ (u.1 * g) = h₀ g)

def SliceRegularityAtSystem {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r' : ℕ) : Prop :=
  ∀ (P : Finset (places k).V) v (D D' : FiniteLocalData g n), v ∈ P → D.IsAdmissibleLocalData₂ → D'.IsAdmissibleLocalData₂ → (∀ w ≠ v, D.AgreeAtPlace₂ D' w) →
    ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D' → ∀ u : ValuationSlice k, (∀ w ∈ u.support, w ∈ P) → u v = 0 →
    ∀ (h₀ : RamanujanSelberg.G k (r' + 1) → ℂ) (hD hD' : ℤ → GT (PlacesAbove₄ g v) (r' + 1) → ℂ),
      (∀ j, slice g (2 * n + 1) (r' + 1) (S.Φa * D.Φ) M (u + Finsupp.single v j) =
        fun a => h₀ a * hD j (prT (PlacesAbove₄ g v) a)) →
      (∀ j, slice g (2 * n + 1) (r' + 1) (S.Φa * D'.Φ) M (u + Finsupp.single v j) =
        fun a => h₀ a * hD' j (prT (PlacesAbove₄ g v) a)) →
      (∀ w ∈ PlacesAbove₄ g v, ∀ y g', h₀ (g' * RamanujanSelberg.finitePlaceEmbedding w y) = h₀ g') →
      (∃ j y, hD j y ≠ 0 ∨ hD' j y ≠ 0) →
      ∃ Sg : Finset (RamanujanSelberg.Pl k), IsRegularSliceOffPlace (g.Z (r' + 1)) Sg (PlacesAbove₄ g v) h₀
end glob

def Reg : Prop := ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftIntegralIndepOfPlaces → ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftB → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → IsobaricDataBorel → ArtinGalois.PW.TwNorm →
  ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SatakeBoundAndDual → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.PerPlaceLocalIdentityUnitary → SliceN' → SMa' →
  MeasurableDensitySpectralMeasure → TrMeas → TrEx → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → Unimod → PsiLoc →
  ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => ∀ r', r = r' + 1 → SliceRegularityAtSystem T gc g n O κ Tw S M r'
end ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity
