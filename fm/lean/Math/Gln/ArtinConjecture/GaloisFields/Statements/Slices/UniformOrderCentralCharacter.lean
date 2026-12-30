import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.SystemExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.WhittakerFunctional
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.SliceCentralCharacter
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs
def SliceN' : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k → ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∀ j : ℕ, (j : ℝ) ≤ M → ∃ C : ℝ, ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n,
    (∀ t : ValuationSlice k, slice g _ r (Φa * Φf) M t ≠ 0 → (y r)⁻¹ ≤ t.Q ∧ ∃ (L' : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)), 0 < L' ∧ (L' : ℝ) ≤ C * (Lv * max 1 t.Q) ^ O' ∧
      (g.Z r).Unr Sg ∧ (g.Z r).InPoincareClosure Sg ((g.Z r).P (slice g _ r (Φa * Φf) M t)) ∧ Lev L' ((g.Z r).P (slice g _ r (Φa * Φf) M t)) ∧
      (g.Z r).Sob j (C * B * (Lv * max 1 t.Q) ^ O' * t.Q ^ (-M)) ((g.Z r).P (slice g _ r (Φa * Φf) M t))) ∧
    (∀ x ≥ (1 : ℝ), {t : ValuationSlice k | slice g _ r (Φa * Φf) M t ≠ 0 ∧ t.Q ≤ x}.Finite ∧
      ({t : ValuationSlice k | slice g _ r (Φa * Φf) M t ≠ 0 ∧ t.Q ≤ x}.ncard : ℝ) ≤ C * (Lv * x) ^ O') ∧
    HasSum (fun t : ValuationSlice k => (g.Z r).WhittakerCoefficientAt ((g.Z r).P (slice g _ r (Φa * Φf) M t)) 1) (GeometricRankTerm g _ r (Φa * Φf))
def SysCen : Prop := ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ (S : Sys T Tw n gc g κ O) i, (∃ ω, (∀ t ∈ i.2.1, ∀ f, Tw.Member i.1 t f → HasCentralCharacter₂ f ω) ∧ ∀ μ s z, IsSupportedOffS T Tw n gc μ → g.InAdelicSymmetricSpace s →
    S.Φ i μ (g.act s (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z)) = ω z * S.Φ i μ s) ∧
  ∀ μ s (z : kˣ), IsSupportedOffS T Tw n gc μ → g.InAdelicSymmetricSpace s → z.val * IsCMField.complexConj k z.val = 1 →
    S.Φ i μ (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = S.Φ i μ s
end ArtinGalois.SliceCentralCharacter
namespace ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter
def KSlice : Prop := SliceN'
def KSysCen : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.PW.MemShape → SpanLoc → SysCen
def SliceMeasureOfUniformSlices : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SliceN' → SMa' → LamN
def LevelConductorOfSlices : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → TrMeas → SliceN' → SMa' → SMb' → SMc' → L4N
def SpectralMeasureLemmaOfSlices : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SatakeBoundAndDual → LocalWhittakerBounds → SliceN' → SMa' → SMk → TrMeas → WeylSU → WeylIntegrationSymplectic → ArtinGalois.PW.MemShape → L6 → L7N
def SpectralSideOfCentralCharacter : Prop := SysCen → SpanLoc → GSpecN
def OrbitSideOfCentralCharacter : Prop := SysCen → OrbitSumOfRelevantOrbits
end ArtinGalois.BaseChangeLemmaOfInputs
