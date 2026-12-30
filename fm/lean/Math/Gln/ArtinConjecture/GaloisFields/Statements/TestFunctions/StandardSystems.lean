import Gln.ArtinConjecture.GaloisFields.Statements.Slices.SliceMeasureTransport
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.SystemExistenceDeep
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.L10
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8
def IsStandardSystemDatum {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) (E₀ : Finset (places k).V) (t : RamanujanSelberg.G k (2 * n + 1))
    (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) (D : FiniteLocalData g n) : Prop :=
  ∃ f, (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => (W0 T Tw n gc).x i p x) μ) ∧ (∀ v, (∀ p ∈ μ.support, pl p ≠ v) → f v = 1) ∧
    IsUniformPureDatum T Tw n gc g i f (S.Φf i μ) D.Φs D.Φi ∧
    (∀ v, ∃ B : ℝ, ∀ s : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → ‖if h : (places k).split v then D.Φs v h (cpt (g.Qs v h).w s).val
      else D.Φi v h (cpt (g.Qi v h).w s).val‖ ≤ B) ∧ ∀ v ∉ (W0 T Tw n gc).S, (∀ p ∈ μ.support, pl p ≠ v) → ∃ c : ℂ, c ≠ 0 ∧ (v ∉ E₀ → c = 1) ∧
      ∀ s : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → let s' := g.act s t⁻¹
      let x := if h : (places k).split v then D.Φs v h (cpt (g.Qs v h).w s').val else D.Φi v h (cpt (g.Qi v h).w s').val
      (cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → x = c) ∧ (x ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
        cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO v.1 _ ∧ cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO (conjOf v.1) _)
def EOk {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) (x : Finset (places k).V × RamanujanSelberg.G k (2 * n + 1)) : Prop :=
  (∀ v ∈ (W0 T Tw n gc).S, v ∈ x.1) ∧ g.bar x.2 = x.2 ∧ (∀ a b, (x.2.val a b).1 = if a = b then 1 else 0) ∧ x.2.val.IsDiag ∧
  (∀ v : (places k).V, v ∉ x.1 ∨ v ∈ (W0 T Tw n gc).S → cpt v.1 x.2 = 1 ∧ cpt (conjOf v.1) x.2 = 1) ∧
  (∀ r, (g.Z r).Unr (x.1.image (·.1) ∪ x.1.image fun v => conjOf v.1)) ∧ ∀ i μ, IsSupportedOffS T Tw n gc μ → ∃ D, IsStandardSystemDatum S x.1 x.2 i μ D
def IsStandardSystem {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L9.HasStandardSupport S ∧ ∃ E₀, EOk S E₀
def E0 {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) : Finset (places k).V := if h : ∃ x, EOk S x then h.choose.1 else ∅
def T0 {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) : RamanujanSelberg.G k (2 * n + 1) := if h : ∃ x, EOk S x then h.choose.2 else 1
def DsW {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) : FiniteLocalData g n :=
  if h : ∃ D, IsStandardSystemDatum S (E0 S) (T0 S) i μ D then h.choose else ⟨fun _ _ _ => 1, fun _ _ _ => 1⟩
def ForLargeStandardSystems (B : B7) : Prop :=
  ForallTwistData fun k _ _ k' L K _ _ hS T gc => ∀ (g : GlobalChoices k) (R : ℕ), ∃ n₀, ∀ n ≥ n₀, ∀ O, ∃ M₁ : ℝ, ∀ M₀ ≥ M₁,
    ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) M, IsStandardSystem S → M₀ < M → M < 2 * M₀ →
      ∀ r ∈ Finset.Icc 1 R, B k k' L K hS T gc g R n O κ Tw S M r

def SysEx4 : Prop := ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n, 1 ≤ n → ∃ (O : ℝ) (κ₀ : ℕ), ∀ (κ : ℕ) (Tw : Tower2 k),
  Tw.N = 2 * n + 1 → κ₀ ≤ κ → κ ≤ Tw.Gap → ∃ S : Sys T Tw n gc g κ O, IsStandardSystem S
def StandardSystemEstimate : Prop := ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) (R : ℕ), ∃ n₀, ∀ n ≥ n₀, ∀ O, ∃ M₁ : ℝ, ∀ M₀ ≥ M₁,
  ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) M, IsStandardSystem S → M₀ < M → M < 2 * M₀ →
    ∀ r ∈ Finset.Icc 1 R, ∀ i i' μ μ' (Λ Λ' : ConfigurationMeasure k), IsSupportedOffS T Tw n gc μ → IsSupportedOffS T Tw n gc μ' → IsLam g _ r (S.Φ i μ) M Λ →
      IsLam g _ r (S.Φ i' μ') M Λ' → ∀ (c : Cf (base T) r) (F : (Fin c.1 → ℝ) → ℂ), Continuous F → HasCompactSupport F →
      ∫ t, F t * ((∏ a, eps Tw i' (c.2.1 a) (line M t a)) * ContinuedMean (W0 T Tw n gc) (th R) i' (mon T Tw n gc i' μ') c.2.1 (line M t)) *
          Λ.d c.2.1 t ∂Λ.ν c.2.1 =
        ∫ t, F t * ((∏ a, eps Tw i (c.2.1 a) (line M t a)) * ContinuedMean (W0 T Tw n gc) (th R) i (mon T Tw n gc i μ) c.2.1 (line M t)) *
          Λ'.d c.2.1 t ∂Λ'.ν c.2.1
def GeometricSideOfStandardSystems : Prop := Coef → GlEx → SysEx4 → SpectralSideExpansion → ArtinGalois.AutomorphicHeckeAnalysis.L9.StandardDatumOrbitSum → LamN → ArtinGalois.AutomorphicHeckeAnalysis.L9.StandardLocalDatumBound → StandardSystemEstimate → ArtinGalois.AutomorphicHeckeAnalysis.L9.MassN3 → L6 → L6H → FamilyFunctionalEquation₃ → Geo

def StandardSystemMeanProductLimit : Prop := ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => LocalMeanProductLimit₂ (T := T) (gc := gc) (g := g) (R := R) (n := n) (Tw := Tw) (M := M) (r := r) (MvC T g n r M) (DsW S)
def StandardSystemTruncationsExist : Prop := ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => TruncatedMeasuresExist (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) (DsW S)
def StandardSystemTruncationsConverge : Prop := ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => TruncatedMeasuresConverge₂ (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) (DsW S)
def StandardSystemTruncationsAgree : Prop := ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => ∀ i μ i' μ', IsSupportedOffS T Tw n gc μ → IsSupportedOffS T Tw n gc μ' →
  ∀ (P Q : Finset (places k).V) (Λ Λ' : ConfigurationMeasure k) (c : Cf (base T) r) (F : (Fin c.1 → ℝ) → ℂ), Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) →
  (IsLamP g _ r (S.Φa * (FiniteLocalData.mix P (DsW S i' μ') (DsW S i μ)).Φ) M Q Λ → IsLamP g _ r (S.Φa * (FiniteLocalData.mix P (DsW S i' μ') (DsW S i μ)).Φ) M Q Λ' →
    ∫ t, F t * Λ.d c.2.1 t ∂Λ.ν c.2.1 = ∫ t, F t * Λ'.d c.2.1 t ∂Λ'.ν c.2.1) ∧
  (E0 S ⊆ P → (∀ p ∈ μ.support, pl p ∈ P) → (∀ p ∈ μ'.support, pl p ∈ P) →
    IsLamP g _ r (S.Φa * (FiniteLocalData.mix P (DsW S i' μ') (DsW S i μ)).Φ) M P Λ → IsLamP g _ r (S.Φa * (DsW S i' μ').Φ) M P Λ' →
    ∫ t, F t * Λ.d c.2.1 t ∂Λ.ν c.2.1 = ∫ t, F t * Λ'.d c.2.1 t ∂Λ'.ν c.2.1)
def MixSize : Prop := ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => ∀ i μ i' μ', IsSupportedOffS T Tw n gc μ → IsSupportedOffS T Tw n gc μ' →
  ∀ P : Finset (places k).V, ∃ (B : ℝ) (Lv : ℕ) (y : ℕ → ℝ), 1 ≤ B ∧ Size g (FiniteLocalData.mix P (DsW S i' μ') (DsW S i μ)).Φ B Lv y
def StandardSystemMeanLimitOfInputs : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SatakeBoundAndDual → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → PerPlaceLocalIdentity → L6 → ArtinGalois.AutomorphicHeckeAnalysis.L6.MeanFactorsOverPlaces → ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalMeanContinuationBound → TrEx → TrMeas →
  ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ArtinGalois.PW.MemShape → ArtinGalois.DeligneLocalConstants.Loc → StandardSystemMeanProductLimit
def StandardSystemMixSizeOfConjugation : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → MixSize
def StandardSystemTruncationOfTransport : Prop := ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.SliceSpectralMeasureExists → ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftB → ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftIntegralIndepOfPlaces → Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SliceN' → SMa' → LamN → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → PsiLoc → TrMeas → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → IsobaricDataBorel → MixSize →
  StandardSystemTruncationsExist ∧ StandardSystemTruncationsConverge
def StandardSystemAgreementOfTransport : Prop := ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftIntegralIndepOfPlaces → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → IsobaricDataBorel → Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SliceN' → SMa' → TrMeas → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → PsiLoc → Unimod → MixSize → StandardSystemTruncationsAgree
def J : Prop := DensityChangeOfMeasureHolds → StandardSystemMeanProductLimit → StandardSystemTruncationsExist → StandardSystemTruncationsConverge → StandardSystemTruncationsAgree → StandardSystemEstimate
def StandardSystemGeometricSideOfMoments : Prop := ArtinGalois.PW.PlAx → ArtinGalois.PW.CompactGroupMomentBounds → SatakeBoundAndDual → GeometricSideOfStandardSystems
def XSysEx : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → Unimod → PsiLoc → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic →
  ArtinGalois.PW.MemShape → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform → ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS →
  (ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions fun F k _ _ _ _ _ => DeepTestFunctionWindowSize (F := F) (k := k)) → ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → ArtinGalois.EllipticPrimeRank.E1 → AsaiContinuation → SysEx4
end ArtinGalois.AutomorphicHeckeAnalysis.L10
namespace ArtinGalois.AutomorphicHeckeAnalysis.Sv
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers
def SliceContinuity : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k →
  ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∃ C : ℝ, ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n, ∀ t : ValuationSlice k, Continuous (slice g _ r (Φa * Φf) M t)
def SliceInClosureOfContinuity : Prop := SliceThetaMajorantBound → SliceContinuity → SliceInClosureOfSupportDecay
def SliceDerivativeConjunction : Prop := SliceDerivativeOfMajorant ∧ (SliceSupportBound → SliceDecayBound → Unimod → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AutomorphicHeckeAnalysis.Th.ArchReg → SliceContinuity)
def SliceSumOfContinuity : Prop := SliceContinuity → SliceSumOfUniformMajorant
end ArtinGalois.AutomorphicHeckeAnalysis.Sv
