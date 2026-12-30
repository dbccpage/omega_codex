import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SliceRegularity
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.BoundedSobolevRegularity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity

section glob
variable {k : Fld} [NumberField k] [IsCMField k]

def IsRegularPartBoundedSobolevOrder {r : ℕ} (Z : Fix k r) (M : ℝ) (Sg T : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k r → ℂ) : Prop :=
  T ⊆ Sg ∧ Z.Unr Sg ∧ Measurable h₀ ∧
  (∀ j : ℕ, (j : ℝ) ≤ M → ∀ h : GT T r → ℂ, IsLocallyConstant h → HasCompactSupport h → ∃ L B, 0 < L ∧ 0 ≤ B ∧
    Z.InPoincareClosure Sg (Z.P fun g => h₀ g * h (prT T g)) ∧ Lev L (Z.P fun g => h₀ g * h (prT T g)) ∧
    Z.Sob j B (Z.P fun g => h₀ g * h (prT T g)) ∧
    ∀ g, IntegrableOn (fun u : AdelicUpperUnipotent k r => ∑' a : RationalGeneralLinear k r, ‖h₀ (u.1⁻¹ * a.1 * g) * h (prT T (u.1⁻¹ * a.1 * g))‖) Z.DU Z.μU ∧
      ∀ u : AdelicUpperUnipotent k r, Summable fun a : RationalGeneralLinear k r => ‖h₀ (u.1⁻¹ * a.1 * g) * h (prT T (u.1⁻¹ * a.1 * g))‖) ∧
  (∀ u : AdelicUpperUnipotent k r, (∀ w ∉ T, cpt w u.1 = 1) → (∀ i j, (u.1.val i j).1 = if i = j then 1 else 0) → ∀ g, h₀ (u.1 * g) = h₀ g)

def IsSchwartzBruhatAt {g : GlobalChoices k} {n : ℕ} (v : (places k).V) (D : FiniteLocalData g n) : Prop :=
  (∀ h, IsLocallyConstant (D.Φs v h) ∧ HasCompactSupport (D.Φs v h)) ∧
  ∀ h, IsLocallyConstant (D.Φi v h) ∧ HasCompactSupport (D.Φi v h)

def LSum (g : GlobalChoices k) (n r : ℕ) (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ) (D : FiniteLocalData g n) (M : ℝ) (u : ValuationSlice k) (v : (places k).V)
    (J : Finset ℤ) (a : RamanujanSelberg.G k r) : ℂ :=
  ∑ j ∈ J, slice g (2 * n + 1) r (Φa * D.Φ) M (u + Finsupp.single v j) a

def SlLocB {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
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
      Measurable h₀ ∧ ∀ h : GT (PlacesAbove₄ g v) (r' + 1) → ℂ, IsLocallyConstant h → HasCompactSupport h →
        ∃ (D₁ : FiniteLocalData g n) (J : Finset ℤ), (∀ w ≠ v, D₁.AgreeAtPlace₂ D w) ∧ IsSchwartzBruhatAt v D₁ ∧
          (fun a => h₀ a * h (prT (PlacesAbove₄ g v) a)) = LSum g n (r' + 1) S.Φa D₁ M u v J

def SlSumB {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r' : ℕ) : Prop :=
  ∀ (P : Finset (places k).V) v (D : FiniteLocalData g n), v ∈ P → D.IsAdmissibleLocalData₂ → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D →
    ∀ u : ValuationSlice k, (∀ w ∈ u.support, w ∈ P) → u v = 0 → ∃ Sg : Finset (RamanujanSelberg.Pl k), (g.Z (r' + 1)).Unr Sg ∧
      ∀ (D₁ : FiniteLocalData g n) (J : Finset ℤ), (∀ w ≠ v, D₁.AgreeAtPlace₂ D w) → IsSchwartzBruhatAt v D₁ →
        ∀ j : ℕ, (j : ℝ) ≤ M → ∃ L B, 0 < L ∧ 0 ≤ B ∧
          (g.Z (r' + 1)).InPoincareClosure Sg ((g.Z (r' + 1)).P (LSum g n (r' + 1) S.Φa D₁ M u v J)) ∧
          Lev L ((g.Z (r' + 1)).P (LSum g n (r' + 1) S.Φa D₁ M u v J)) ∧
          (g.Z (r' + 1)).Sob j B ((g.Z (r' + 1)).P (LSum g n (r' + 1) S.Φa D₁ M u v J)) ∧
          ∀ x, IntegrableOn (fun u' : AdelicUpperUnipotent k (r' + 1) => ∑' a : RationalGeneralLinear k (r' + 1),
              ‖LSum g n (r' + 1) S.Φa D₁ M u v J (u'.1⁻¹ * a.1 * x)‖) (g.Z (r' + 1)).DU (g.Z (r' + 1)).μU ∧
            ∀ u' : AdelicUpperUnipotent k (r' + 1), Summable fun a : RationalGeneralLinear k (r' + 1) => ‖LSum g n (r' + 1) S.Φa D₁ M u v J (u'.1⁻¹ * a.1 * x)‖

def SliceRegularityBoundedSobolevAt {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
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
      ∃ Sg : Finset (RamanujanSelberg.Pl k), IsRegularPartBoundedSobolevOrder (g.Z (r' + 1)) M Sg (PlacesAbove₄ g v) h₀
end glob

def SlLoc : Prop := ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => ∀ r', r = r' + 1 → SlLocB T gc g n O κ Tw S M r'
def SlSum : Prop := ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => ∀ r', r = r' + 1 → SlSumB T gc g n O κ Tw S M r'

def SliceRegularityBoundedSobolev : Prop := SlLoc → SlSum → ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftIntegralIndepOfPlaces → ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftB → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → IsobaricDataBorel → ArtinGalois.PW.TwNorm →
  ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SatakeBoundAndDual → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.PerPlaceLocalIdentityUnitary → SliceN' → SMa' →
  MeasurableDensitySpectralMeasure → TrMeas → TrEx → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → Unimod → PsiLoc →
  ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => ∀ r', r = r' + 1 → SliceRegularityBoundedSobolevAt T gc g n O κ Tw S M r'
end ArtinGalois.AutomorphicHeckeAnalysis.BoundedSobolevRegularity
