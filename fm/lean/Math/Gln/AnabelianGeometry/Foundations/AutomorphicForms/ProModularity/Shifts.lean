import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ProModularity.Part03
import Gln.AnabelianGeometry.Foundations.Statements.RealQuadraticModularity.Part01

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PadicProModularity

open Classical Finset NumberField
open RealQuadraticModularity (Fx Qb pu IsFrobeniusAtValuationSubring IsMultiplicativeSystem sr)
open scoped Pointwise

def TotallyRealPadicEmbeddingLemma : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F], IsTotallyReal F →
  2 ≤ Module.finrank ℚ F → ∀ (j : Qb →+* PadicAlgCl l) (Ω₀ : IntermediateField ℚ Qb), FiniteDimensional ℚ Ω₀ →
  ∃ (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ) (j' : Ω →+* PadicAlgCl l),
    (∀ (τ : HilbertQuasimodularForms.T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) ∧ IsCoefficientFieldPadicDatum l F Ω abv j' ∧ (∀ a ∈ Ω₀, ((a : Qb) : ℂ) ∈ Ω) ∧
    (∀ (a : Qb) (b : Ω), (a : ℂ) = (b : ℂ) → j' b = j a) ∧
    ∀ σ : Ω →+* ℂ, ∃ σ' : Qb ≃+* Qb, ∀ (a : Qb) (b : Ω), (a : ℂ) = (b : ℂ) → σ b = ((σ' a : Qb) : ℂ)

def ShiftedIdealSystemStatement (l : ℕ) [Fact l.Prime] : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (j : Qb →+* PadicAlgCl l) (N : ℕ)
  (x : Ideal (𝓞 (Fx W)) → PadicAlgCl l), TwoAdicTraceWeights.IsOpenContainingConjugations W → 2 ≤ Module.finrank ℚ (Fx W) → N ≠ 0 → 4 * l ∣ N → IsNormMultiplicativeIdealSystem W N x → IsProModularSystem l W N x →
  ∀ (V : HilbertQuasimodularForms.T (Fx W) → ℤ) (𝔞 : Ideal (𝓞 (Fx W))) (c₀ : PadicAlgCl l) (a : 𝓞 (Fx W) → Qb),
    IsCoprime 𝔞 (Ideal.span {(N : 𝓞 (Fx W))}) → IsSupportedCoefficientFamily l j W N x V 𝔞 c₀ a →
    HilbertQuasimodularForms.HasPolynomialTraceGrowth (fun ν => ((a ν : Qb) : ℂ)) ∧ IsQuasimodularCoefficientSeries V fun ν => ((a ν : Qb) : ℂ)

def ProModularityWeightLemma : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* PadicAlgCl l) (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')]
  (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) (PadicAlgCl l)) (w c : ℕ), W' ≤ W → TwoAdicTraceWeights.IsOpenContainingConjugations W' → IsEisensteinTraceRep l W S r →
  HasIntegralTraceBounds l j W S r w (fun q => (q : ℝ) ^ c) → IsProModularOver l W W' r →
  ∃ (N : ℕ) (x : Ideal (𝓞 (Fx W')) → PadicAlgCl l) (D a : Ideal (𝓞 (Fx W')) → Qb), N ≠ 0 ∧ 4 * l ∣ N ∧ Nat.factorial 81 ∣ N ∧ IsNormMultiplicativeIdealSystem W' N x ∧ IsProModularSystem l W' N x ∧
    Mw W' N D a ∧ MatchesFrobeniusData l j W W' r N D a ∧ (∀ u : ValuationSubring (HE.Cl ℚ), u ≠ ⊤ → (N : 𝓞 (Fx W')) ∉ pu W' u → UnramifiedTowerFamily.Off S u) ∧
    (w = 1 → ∀ 𝔭 : Ideal (𝓞 (Fx W')), 𝔭.IsMaximal → (N : 𝓞 (Fx W')) ∉ 𝔭 → D 𝔭 = (Ideal.absNorm 𝔭 : Qb)) ∧
    ∀ 𝔞 : Ideal (𝓞 (Fx W')), IsCoprime 𝔞 (Ideal.span {(N : 𝓞 (Fx W'))}) → ∃ c₀ : PadicAlgCl l, (𝔞 = ⊤ → c₀ = 1) ∧
      IsSupportedCoefficientFamily l j W' N x (fun _ => (w : ℤ) + 1) 𝔞 c₀ fun ν => if IsPositiveOneModInIdeal 𝔞 N ν then a (Ideal.span {ν} / 𝔞) else 0

def HasShiftsWithPrimesIn {F : Type} [Field F] (X : Ideal (𝓞 F) → Prop) : Prop :=
  ∃ M : ℕ, M ≠ 0 ∧ ∀ c d : 𝓞 F, c ≠ 0 → IsCoprime c d → (M : 𝓞 F) ∣ c → (M : 𝓞 F) ∣ d - 1 →
    ∃ y : 𝓞 F, ∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsMaximal → d + c * y ∈ 𝔭 → X 𝔭

def Sk : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L],
  HasShiftsWithPrimesIn fun 𝔭 : Ideal (𝓞 F) => ∃ 𝔓 : Ideal (𝓞 L), 𝔓.IsMaximal ∧ 𝔓.comap (algebraMap (𝓞 F) (𝓞 L)) = 𝔭 ∧
    ∀ σ : L ≃ₐ[F] L, (∀ z z' : 𝓞 L, (z' : L) = σ (z : L) → z ∈ 𝔓 → z' ∈ 𝔓) → σ = 1

def ProModularityShiftLemma : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* PadicAlgCl l) (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')]
  (r : W →* GL (Fin 2) (PadicAlgCl l)) (N : ℕ) (D a : Ideal (𝓞 (Fx W')) → Qb), W' ≤ W → IsOpen (W' : Set (HE.GK ℚ)) →
  Continuous r → N ≠ 0 → MatchesFrobeniusData l j W W' r N D a → HasShiftsWithPrimesIn fun 𝔭 => a 𝔭 ≠ 0

def IdealSystemFiniteSetLemma : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ) (x : Ideal (𝓞 (Fx W)) → Qb) (𝒜 : Finset (Ideal (𝓞 (Fx W)))), TwoAdicTraceWeights.IsOpenContainingConjugations W →
  2 ≤ Module.finrank ℚ (Fx W) → N ≠ 0 → 4 ∣ N → IsMultiplicativeSystem W N x → (HasShiftsWithPrimesIn fun 𝔭 => x 𝔭 ≠ 0) → RealQuadraticModularity.IsNarrowClassRepresentatives W 𝒜 →
  (∀ 𝔱 ∈ 𝒜, ∃ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (Fx W)), HilbertQuasimodularForms.IsFiniteIndexInModularGroup Δ ∧
    HilbertQuasimodularForms.IsHilbertModular Δ (fun _ => 2) (HilbertQuasimodularForms.ev (sr W x 0 𝔱 1))) →
  ∀ 𝔱 : Ideal (𝓞 (Fx W)), 𝔱 ≠ ⊥ → ∃ M : ℕ, M ≠ 0 ∧ HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ (Fx W) M) (fun _ => 2) (HilbertQuasimodularForms.ev (sr W x 0 𝔱 1))

def IdealSystemDivisibleLevelLemma : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ), Nat.factorial 81 ∣ N → ∀ x : Ideal (𝓞 (Fx W)) → Qb, IsMultiplicativeSystem W N x →
  (∀ 𝔭 : Ideal (𝓞 (Fx W)), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 → ‖((x 𝔭 : Qb) : ℂ)‖ ^ 2 ≤ 4 * (Ideal.absNorm 𝔭 : ℝ)) →
  ∀ 𝔫 : Ideal (𝓞 (Fx W)), ‖((x 𝔫 : Qb) : ℂ)‖ ≤ (Ideal.absNorm 𝔫 : ℝ) ^ (3 / 4 : ℝ)

def ProModularityEigensystemLemma : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* PadicAlgCl l) (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')]
  (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) (PadicAlgCl l)), FiniteSystemStatement l → W' ≤ W → TwoAdicTraceWeights.IsOpenContainingConjugations W' → IsEisensteinTraceRep l W S r →
  IsProModularOver l W W' r → (∀ w c : ℕ, HasIntegralTraceBounds l j W S r w (fun q => (q : ℝ) ^ c) → IsModularOfWeight₂ l j W W' r w) ∧
    (HasIntegralTraceBounds l j W S r 1 (fun q => 2 * Real.sqrt q) → HasAssociatedEigensystem l j W W' r)

def SeriesRelationImplication : Prop := HilbertQuasimodularForms.ExistsCoefficientFieldDatum → RealQuadraticModularity.ComplexSubfieldLevelStatement → Mx → SqrtPowerSeriesExpansion → IntegerMatrixMinorPrimeToPrime → TotallyRealPadicEmbeddingLemma → RelationOfApproximation → TotallyRealSeriesPlaceLemma → ∀ (l : ℕ) [Fact l.Prime], SeriesRelationProperty l → ShiftedIdealSystemStatement l
def ShiftReductionSecond : Prop := Mx → SqrtPowerSeriesExpansion → TotallyRealLevelSeriesLemma → ∀ (l : ℕ) [Fact l.Prime], ShiftedIdealSystemStatement l → FiniteSystemStatement l
def ShiftReductionThird : Prop := CharactersAndValuations.FixedFieldPrimesAndOrbits → Mx → SqrtPowerSeriesExpansion → ProModularityWeightLemma
def XnOf : Prop := CharactersAndValuations.FixedFieldPrimesAndOrbits → Sk → ProModularityShiftLemma
def CGOf : Prop := RealQuadraticModularity.Mx → LatticeNeighbourCongruence.L1 → LatticeNeighbourCongruence.S1 → LatticeNeighbourCongruence.WeightTwoSlashRepresentation → LatticeNeighbourCongruence.U7 → IdealSystemFiniteSetLemma
def EigensystemLemmaReduction : Prop := HilbertQuasimodularForms.F0 → RealQuadraticModularity.Mx → CharactersAndValuations.FixedFieldPrimesAndOrbits → ProModularityWeightLemma → ProModularityShiftLemma → RealQuadraticModularity.LevelOneSeriesFromCoprimeSeries → IdealSystemFiniteSetLemma → RealQuadraticModularity.Ce → RealQuadraticModularity.ModularityOfModularSeries → RealQuadraticModularity.FixedFieldLevelProposition → RealQuadraticModularity.TotallyRealModularFormProperty → IdealSystemDivisibleLevelLemma → RealQuadraticModularity.CuspidalTupleHasGamma0Level → ProModularityEigensystemLemma

end PadicProModularity
end G
end PadicSections
