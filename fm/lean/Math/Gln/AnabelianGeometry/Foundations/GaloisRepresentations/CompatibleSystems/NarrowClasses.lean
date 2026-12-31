import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleSystems.Weight
import Gln.AnabelianGeometry.Foundations.Statements.HeckeCongruence.Part02

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace CompatibleSystemConstruction

open Classical NumberField Finset MeasureTheory
open RealQuadraticModularity (Fx Qb sr)

section
variable {F : Type} [Field F] [NumberField F]
def pz (p : (HilbertQuasimodularForms.T F → ℝ) × (HilbertQuasimodularForms.T F → ℝ)) : HilbertQuasimodularForms.T F → ℂ := fun τ => (p.1 τ : ℂ) + Complex.I * (p.2 τ : ℂ)
def nq (V : HilbertQuasimodularForms.T F → ℤ) (f : (HilbertQuasimodularForms.T F → ℂ) → ℂ) (E : Set (HilbertQuasimodularForms.T F → ℂ)) : ENNReal :=
  ∫⁻ p in pz ⁻¹' E, ENNReal.ofReal (HilbertQuasimodularForms.ph V f (pz p) ^ 2 / ∏ τ : HilbertQuasimodularForms.T F, p.2 τ ^ 2)
def Bd (V : HilbertQuasimodularForms.T F → ℤ) (f : (HilbertQuasimodularForms.T F → ℂ) → ℂ) : Prop := (∃ Δ, HilbertQuasimodularForms.IsFiniteIndexInModularGroup Δ ∧ HilbertQuasimodularForms.IsHilbertModular Δ V f) ∧ ∃ B : ℝ, ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F, HilbertQuasimodularForms.ph V f z ≤ B
def sc (V : HilbertQuasimodularForms.T F → ℤ) (μ : F) (f : (HilbertQuasimodularForms.T F → ℂ) → ℂ) : (HilbertQuasimodularForms.T F → ℂ) → ℂ := fun z => Cv.hp V 0 μ * f fun τ => ((τ μ : ℝ) : ℂ) * z τ
def IsNormalizedPeterssonProduct (ip : (HilbertQuasimodularForms.T F → ℤ) → ((HilbertQuasimodularForms.T F → ℂ) → ℂ) → ((HilbertQuasimodularForms.T F → ℂ) → ℂ) → ℂ) : Prop :=
  (∀ V f g, Bd V f → Bd V g → ip V g f = star (ip V f g) ∧ 0 ≤ (ip V f f).re ∧ (∀ f', (HilbertQuasimodularForms.UpperHalfPlaneProduct F).EqOn f f' → ip V f' g = ip V f g) ∧
    (∀ (c : ℂ) f', Bd V f' → Bd V (c • f + f') ∧ ip V (c • f + f') g = c * ip V f g + ip V f' g) ∧
    (∀ σ : Matrix.SpecialLinearGroup (Fin 2) F, Bd V (HilbertQuasimodularForms.sl σ V f) ∧ ip V (HilbertQuasimodularForms.sl σ V f) (HilbertQuasimodularForms.sl σ V g) = ip V f g) ∧
    ∀ μ : F, HilbertQuasimodularForms.IsTotallyPositiveElement μ → Bd V (sc V μ f) ∧ ip V (sc V μ f) (sc V μ g) = ip V f g) ∧
  ∀ M : ℕ, 3 ≤ M → ∃ c : ℝ, 0 < c ∧ ∀ V f, Bd V f → HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ F M) V f →
    (∀ E ⊆ HilbertQuasimodularForms.UpperHalfPlaneProduct F, MeasurableSet E → (∀ γ ∈ HilbertQuasimodularForms.Γ F M, ∀ z ∈ E, HilbertQuasimodularForms.moebiusActionAtEmbeddings γ z ∈ E → γ = 1) → nq V f E ≤ ENNReal.ofReal (c * (ip V f f).re)) ∧
    ∀ (R : Finset (Matrix.SpecialLinearGroup (Fin 2) F)), ∀ E ⊆ HilbertQuasimodularForms.UpperHalfPlaneProduct F, MeasurableSet E → (∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F, ∃ γ ∈ HilbertQuasimodularForms.Γ F M, ∃ ρ ∈ R, HilbertQuasimodularForms.moebiusActionAtEmbeddings (ρ⁻¹ * γ) z ∈ E) →
      ENNReal.ofReal (c * (ip V f f).re) ≤ ∑ ρ ∈ R, nq V (HilbertQuasimodularForms.sl ρ V f) E
def gk (k : HilbertQuasimodularForms.T F → ℕ) : ℝ := ∏ τ : HilbertQuasimodularForms.T F, ((2 * k τ).factorial : ℝ) / (4 * Real.pi) ^ (2 * k τ)
def sq (y : Ideal (𝓞 F) → Qb) (X : ℝ) : ℝ :=
  ∑ᶠ 𝔫 ∈ {𝔫 : Ideal (𝓞 F) | (Ideal.absNorm 𝔫 : ℝ) ≤ X}, ‖((y 𝔫 : Qb) : ℂ)‖ ^ 2 / Ideal.absNorm 𝔫
def sg (T : Finset (Ideal (𝓞 F))) : ℝ := ∏ 𝔭 ∈ T, ((Ideal.absNorm 𝔭 : ℝ) + 1)
def MomentBoundTwoPrimeSets (l : ℕ) (St : Finset (Ideal (𝓞 F))) (h K : ℕ) (y : Fin (h * K) → Ideal (𝓞 F) → Qb) : Prop :=
  ∀ T T' : Finset (Ideal (𝓞 F)), (∀ 𝔭 ∈ T ∪ T', IsGoodPrimeAway l St 𝔭) →
    |∑ i, (∏ 𝔭 ∈ T, ‖((y i 𝔭 : Qb) : ℂ)‖ ^ 2) * (∏ 𝔭 ∈ T', ‖((y i 𝔭 : Qb) : ℂ)‖ ^ 2) -
      h * K * sg T * sg T' * ∏ 𝔭 ∈ T ∩ T', (2 * (Ideal.absNorm 𝔭 : ℝ) + 1) / (Ideal.absNorm 𝔭 + 1)| ≤ h * (sg T * sg T') ^ 3
end
def C1 (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (𝒜 : Finset (Ideal (𝓞 (Fx W)))) : Prop := RealQuadraticModularity.IsNarrowClassRepresentatives W 𝒜 ∧ ∀ 𝔱 ∈ 𝒜, ∀ 𝔱' ∈ 𝒜, ∀ α β : 𝓞 (Fx W),
  HilbertQuasimodularForms.Pos α → HilbertQuasimodularForms.Pos β → Ideal.span {α} * 𝔱 = Ideal.span {β} * 𝔱' → 𝔱 = 𝔱'
def tp (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (ip : (HilbertQuasimodularForms.T (Fx W) → ℤ) → ((HilbertQuasimodularForms.T (Fx W) → ℂ) → ℂ) → ((HilbertQuasimodularForms.T (Fx W) → ℂ) → ℂ) → ℂ)
    (𝒜 : Finset (Ideal (𝓞 (Fx W)))) (k : HilbertQuasimodularForms.T (Fx W) → ℕ) (y y' : Ideal (𝓞 (Fx W)) → Qb) : ℂ :=
  ∑ 𝔱 ∈ 𝒜, (Ideal.absNorm 𝔱 : ℂ) ^ 2 * ip (wt k) (HilbertQuasimodularForms.ev (sr W y k 𝔱 1)) (HilbertQuasimodularForms.ev (sr W y' k 𝔱 1))

def PeterssonProductExists : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∃ ip, IsNormalizedPeterssonProduct (F := F) ip
def TotallyRealLevelDomainStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (M : ℕ), IsTotallyReal F → M ≠ 0 → ∃ (Q : Set (HilbertQuasimodularForms.T F → ℝ)) (c : ENNReal),
  c ≠ 0 ∧ c ≠ ⊤ ∧ MeasurableSet Q ∧ (∀ x : HilbertQuasimodularForms.T F → ℝ, ∃! t : 𝓞 F, (fun τ => x τ + M * τ (t : F)) ∈ Q) ∧
  ∀ A : F → ℂ, Summable A → (∀ ν, A ν ≠ 0 → IsIntegral ℤ ((M : F) * ν)) →
    ∫⁻ x in Q, ‖∑' ν, A ν * HilbertQuasimodularForms.eF ν fun τ => (x τ : ℂ)‖ₑ ^ 2 = c * ∑' ν, ‖A ν‖ₑ ^ 2
def GammaIntegralTailStatement : Prop := ∀ (ι : Type) [Fintype ι] (k : ι → ℕ) (t : ℝ), 0 < t →
  let g := ∫ y in {y : ι → ℝ | (∀ i, 0 < y i) ∧ t < ∏ i, y i}, ∏ i, y i ^ (2 * k i) * Real.exp (-y i) / (2 * k i).factorial
  g ≤ 1 ∧ g * t ^ 3 ≤ (∏ i, 6 * (2 * (k i : ℝ) + 1) ^ 3) ∧ (t < (∏ i, (2 * (k i : ℝ) + 1) / 2) → (1 / 8 : ℝ) ^ Fintype.card ι ≤ g)
def ForAllLevelData (X : ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)], ℕ → ℕ → Finset (Ideal (𝓞 (Fx W))) → Finset (Ideal (𝓞 (Fx W))) → ((HilbertQuasimodularForms.T (Fx W) → ℕ) → (Ideal (𝓞 (Fx W)) → Qb) → (Ideal (𝓞 (Fx W)) → Qb) → ℂ) → Prop) : Prop :=
  ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (l M : ℕ) (St 𝒜 : Finset (Ideal (𝓞 (Fx W)))) ip, l.Prime → TwoAdicTraceWeights.IsOpenContainingConjugations W → 2 ≤ Module.finrank ℚ (Fx W) → M ≠ 0 → C1 W 𝒜 → IsNormalizedPeterssonProduct ip →
    X W l M St 𝒜 (tp W ip 𝒜)
def EigensystemOrthogonality : Prop := ForAllLevelData fun W _ l M St 𝒜 tp => ∀ k y y', SatisfiesHeckeRecursion l St y → SatisfiesHeckeRecursion l St y' → HasBoundedForms W M 𝒜 k y → HasBoundedForms W M 𝒜 k y' →
  (∀ 𝔫, ((y' 𝔫 : Qb) : ℂ).im = 0) → (∀ 𝔫, ((y 𝔫 : Qb) : ℂ).im = 0) → {𝔭 : Ideal (𝓞 (Fx W)) | 𝔭.IsMaximal ∧ y 𝔭 ≠ y' 𝔭}.Infinite → tp k y y' = 0
def L4 : Prop := ForAllLevelData fun W _ l M St 𝒜 tp => ∃ c : ℝ, 0 < c ∧ ∀ k y, SatisfiesHeckeRecursion l St y → HasBoundedForms W M 𝒜 k y → c * gk k * sq y (c * dm k) ≤ (tp k y y).re
def QuaternionUniformBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (St : Finset (Ideal (𝓞 F))) (C : ℝ), IsDefiniteRamifiedExactlyAt₂ a b St → ∃ C' : ℝ, ∀ (k : HilbertQuasimodularForms.T F → ℕ) (T : ℝ) (Z : Finset (𝓞 F)), 1 ≤ T →
  (∀ ν ∈ Z, HilbertQuasimodularForms.Pos ν ∧ (HilbertQuasimodularForms.IntegerNormOfAlgebraicInteger ν : ℝ) ≤ T ∧ ∀ τ τ' : HilbertQuasimodularForms.T F, τ (ν : F) ≤ C * τ' (ν : F)) →
  ∑ ν ∈ Z, (∑ᶠ γ ∈ {γ : IntegralParamQuaternionAlgebra a b | HasIntegralCoordinates₂ γ ∧ nr γ = ν}, |ch k γ|) ^ 2 / (HilbertQuasimodularForms.IntegerNormOfAlgebraicInteger ν : ℝ) ≤ C' * ((dm k : ℝ) ^ 2 + T ^ 2)
def L5 : Prop := ForAllThetaData fun F _ _ a b s φ => ∀ St ip, IsDefiniteRamifiedExactlyAt₂ a b St → IsNormalizedPeterssonProduct ip → ∃ C : ℝ, ∀ k, k ≠ 0 →
  let f := pk k s • th s φ fun γ => ((ch k γ : ℝ) : ℂ) * pk k (nr γ)
  (ip (wt k) f f).re ≤ C * gk k * (dm k : ℝ) ^ 2
def L2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (l : ℕ) (St : Finset (Ideal (𝓞 F))) (h : ℕ) (B : Ideal (𝓞 F) → Fin h → Fin h → Finset (IntegralParamQuaternionAlgebra a b)ˣ) (k : HilbertQuasimodularForms.T F → ℕ) y, l.Prime → IsTotallyDefinite a b →
  B1 l St B → B2 l St B → IsEigenvalueFamily₂ l St B k y → MomentBoundTwoPrimeSets l St h (dm k) y
def L6 : Prop := ∀ (F : Type) [Field F] [NumberField F], Filter.Tendsto (fun X : ℝ =>
  (∑ᶠ 𝔭 ∈ {𝔭 : Ideal (𝓞 F) | 𝔭.IsMaximal ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ X}, Real.log (Ideal.absNorm 𝔭) / Ideal.absNorm 𝔭) / Real.log X)
  Filter.atTop (nhds 1)
def IdealCountLowerBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (A : ℝ), ∃ Q ρ t₀ : ℝ, A ≤ Q ∧ 0 < ρ ∧ A ≤ ρ ^ 2 * Q ∧ ∀ t, t₀ ≤ t →
  ρ * t ≤ {𝔞 : Ideal (𝓞 F) | Squarefree 𝔞 ∧ (Ideal.absNorm 𝔞 : ℝ) ≤ t ∧ ∀ 𝔭, 𝔭.IsMaximal → 𝔭 ∣ 𝔞 → Q < Ideal.absNorm 𝔭}.ncard
def L7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (l h : ℕ) (St : Finset (Ideal (𝓞 F))) (c : ℝ), l.Prime → 0 < c →
  ∃ (η : ℝ) (K₀ : ℕ), 0 < η ∧ ∀ K, K₀ ≤ K → ∀ y : Fin (h * K) → Ideal (𝓞 F) → Qb, (∀ i, SatisfiesHeckeRecursion l St (y i)) → MomentBoundTwoPrimeSets l St h K y →
    2 * #{i | sq (y i) (c * K) < η * K} ≤ K

def NarrowClassFirstImplication : Prop := HilbertQuasimodularForms.F0 → RealQuadraticModularity.TotallyPositiveScalingModularity → HilbertQuasimodularForms.ReductionTheoryTotallyReal → PeterssonProductExists
def NarrowClassSecondImplication : Prop := HilbertQuasimodularForms.F0 → LatticeNeighbourCongruence.L1 → Cv.S1 → Cv.S2 → Cv.U7 → EigensystemOrthogonality
def NarrowClassThirdImplication : Prop := HilbertQuasimodularForms.F0 → TotallyRealLevelDomainStatement → GammaIntegralTailStatement → L4
def LbOf : Prop := ChebyshevTypePolynomialBound → GivenNormCountBound → QuaternionUniformBound
def NarrowClassFifthImplication : Prop := HilbertQuasimodularForms.F0 → HilbertQuasimodularForms.ReductionTheoryTotallyReal → CharacterHarmonicStatement → T0 → ThetaTransformationLaw₂ → ThetaSeriesModular → ThetaSeriesBounded → TotallyRealLevelDomainStatement → GammaIntegralTailStatement → QuaternionUniformBound → L5
def NarrowClassSixthImplication : Prop := ChebyshevTypePolynomialBound → L2
def LqOf : Prop := L6 → IdealCountLowerBound
def NarrowClassEighthImplication : Prop := L6 → IdealCountLowerBound → L7
def NarrowClassesImplication (l : ℕ) [Fact l.Prime] : Prop := HilbertQuasimodularForms.F0 → QuaternionAlgebraExists₂ → UnitActionAtSplitPrimes → X0 → X1 → X2 → X3 → CharacterHarmonicStatement → E1 l → E2 → ThetaSeriesModular → ThetaSeriesBounded → EntriesAreThetaSums → SystemDeterminesWeight → PeterssonProductExists → EigensystemOrthogonality → L4 → L5 →
  L2 → L7 → ManyCuspFormsNearEisenstein l

end CompatibleSystemConstruction
end G
end PadicSections
