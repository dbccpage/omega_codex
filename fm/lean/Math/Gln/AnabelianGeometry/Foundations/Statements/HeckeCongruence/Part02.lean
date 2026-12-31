import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.HeckeCongruence.HeckeRecursion

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace Cv

open Classical NumberField Finset
open scoped nonZeroDivisors
open RealQuadraticModularity (Fx Qb pu IsFrobeniusAtValuationSubring)
open LatticeNeighbourCongruence (RowLattice₃ mv)
open HeckeRecursionCongruence (HasNormPowerBound)
open PadicProModularity (IsPositiveOneModInIdeal)

section
variable {F : Type} [Field F] [NumberField F]
def hp (V : HilbertQuasimodularForms.T F → ℤ) (n : ℝ) (ν : F) : ℂ := ∏ τ : HilbertQuasimodularForms.T F, (((τ ν : ℝ) ^ ((((V τ : ℤ) : ℝ) - n) / 2) : ℝ) : ℂ)
def fv (V : HilbertQuasimodularForms.T F → ℤ) (x : Ideal (𝓞 F) → ℂ) (𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F) (z : HilbertQuasimodularForms.T F → ℂ) : ℂ :=
  ((FractionalIdeal.absNorm 𝔱.1 : ℚ) : ℂ) * ∑' ν : F, if HilbertQuasimodularForms.IsTotallyPositiveElement ν ∧ ν ∈ 𝔱.1 then
    x (((FractionalIdeal.spanSingleton (𝓞 F)⁰ ν * (𝔱⁻¹).1 : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)) * hp V 2 ν *
      HilbertQuasimodularForms.eF ν (fun τ => z τ + ((τ ξ : ℝ) : ℂ)) else 0
def F0 (V : HilbertQuasimodularForms.T F → ℤ) (x : Ideal (𝓞 F) → ℂ) : Prop := ∃ 𝒯 : Finset (FractionalIdeal (𝓞 F)⁰ F)ˣ,
  (∀ 𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ, ∃ 𝔰 ∈ 𝒯, ∃ μ : F, HilbertQuasimodularForms.IsTotallyPositiveElement μ ∧ 𝔱.1 = FractionalIdeal.spanSingleton (𝓞 F)⁰ μ * 𝔰.1) ∧
    ∀ 𝔰 ∈ 𝒯, ∃ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F), HilbertQuasimodularForms.IsFiniteIndexInModularGroup Δ ∧ HilbertQuasimodularForms.IsHilbertModular Δ V (fv V x 𝔰 0)
def HeckeRecursionAt (x : Ideal (𝓞 F) → ℂ) (𝔭 : Ideal (𝓞 F)) : Prop := ∀ 𝔫 : Ideal (𝓞 F), (¬ 𝔭 ∣ 𝔫 → x (𝔭 * 𝔫) = x 𝔭 * x 𝔫) ∧
  x 𝔭 * x (𝔭 * 𝔫) = x (𝔭 ^ 2 * 𝔫) + (Ideal.absNorm 𝔭 : ℂ) * x 𝔫
def HasTotallyPositiveShifts (X : Ideal (𝓞 F) → Prop) : Prop := ∃ M : ℕ, M ≠ 0 ∧ ∀ c d : 𝓞 F, IsCoprime c d → (M : 𝓞 F) ∣ c → (M : 𝓞 F) ∣ d - 1 →
  ∃ y : 𝓞 F, HilbertQuasimodularForms.Pos (d + c * y) ∧ ∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsMaximal → d + c * y ∈ 𝔭 → X 𝔭
def ct (N : ℕ) (a : 𝓞 F → ℂ) : 𝓞 F → ℂ := fun ν => if (N : 𝓞 F) ∣ ν - 1 then a ν else 0
def IsRayIdealCoefficient (N : ℕ) (V : HilbertQuasimodularForms.T F → ℤ) (a : 𝓞 F → ℂ) (y : Ideal (𝓞 F) → ℂ) : Prop :=
  (∀ ν, IsPositiveOneModInIdeal ⊤ N ν → a ν = y (Ideal.span {ν}) * hp V 2 (ν : F)) ∧ ∀ 𝔫, y 𝔫 ≠ 0 → ∃ ν, IsPositiveOneModInIdeal ⊤ N ν ∧ 𝔫 = Ideal.span {ν}
end

def S1 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ (V : HilbertQuasimodularForms.T F → ℤ) (e : ℕ) (x : Ideal (𝓞 F) → ℂ), HasNormPowerBound e x → ∀ (𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F),
  DifferentiableOn ℂ (fv V x 𝔱 ξ) (HilbertQuasimodularForms.UpperHalfPlaneProduct F) ∧ (∀ j ∈ (𝔱⁻¹).1, fv V x 𝔱 (ξ + j) = fv V x 𝔱 ξ) ∧
  ∀ (μ : F) (𝔱' : (FractionalIdeal (𝓞 F)⁰ F)ˣ), HilbertQuasimodularForms.IsTotallyPositiveElement μ → 𝔱'.1 = FractionalIdeal.spanSingleton (𝓞 F)⁰ μ * 𝔱.1 → ∀ z : HilbertQuasimodularForms.T F → ℂ,
    fv V x 𝔱' ξ z = hp V 0 μ * fv V x 𝔱 (μ * ξ) (fun τ => ((τ μ : ℝ) : ℂ) * z τ)

def S2 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ (V : HilbertQuasimodularForms.T F → ℤ) (e : ℕ) (x : Ideal (𝓞 F) → ℂ), HasNormPowerBound e x → ∀ (𝔭 : Ideal (𝓞 F)), 𝔭.IsMaximal →
  ∀ 𝔭' : (FractionalIdeal (𝓞 F)⁰ F)ˣ, 𝔭'.1 = (𝔭 : FractionalIdeal (𝓞 F)⁰ F) → ∀ (𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F) (R : Finset F), ((discr F : ℤ) : 𝓞 F) ∉ 𝔭 →
    HeckeRecursionAt x 𝔭 → (∀ j ∈ R, j ∈ (𝔱⁻¹).1) → (∀ i ∈ (𝔱⁻¹).1, ∃! j, j ∈ R ∧ i - j ∈ (𝔭' / 𝔱).1) →
    ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F, fv V x (𝔭' * 𝔱) ξ z + ∑ j ∈ R, fv V x (𝔱 / 𝔭') (ξ + j) z = x 𝔭 * fv V x 𝔱 ξ z

def StabilizerPowerMultiWeight : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ (V : HilbertQuasimodularForms.T F → ℤ) (e : ℕ) (x : Ideal (𝓞 F) → ℂ), HasNormPowerBound e x → F0 V x → ∃ m : ℕ, m ≠ 0 ∧
  ∀ (𝔞 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F), (∀ γ : Matrix.SpecialLinearGroup (Fin 2) F, mv (RowLattice₃ 𝔞 𝔟 ξ) γ = RowLattice₃ 𝔞 𝔟 ξ →
      (HilbertQuasimodularForms.UpperHalfPlaneProduct F).EqOn (HilbertQuasimodularForms.sl (γ ^ m) V (fv V x (𝔞 / 𝔟) ξ)) (fv V x (𝔞 / 𝔟) ξ)) ∧
    {h : HilbertQuasimodularForms.H F → ℂ | ∃ γ : Matrix.SpecialLinearGroup (Fin 2) F, mv (RowLattice₃ 𝔞 𝔟 ξ) γ = RowLattice₃ 𝔞 𝔟 ξ ∧ ∀ z : HilbertQuasimodularForms.H F, h z = HilbertQuasimodularForms.sl γ V (fv V x (𝔞 / 𝔟) ξ) z.1}.Finite

def U7 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ (V : HilbertQuasimodularForms.T F → ℤ) (e : ℕ) (x : Ideal (𝓞 F) → ℂ), V ≠ 0 → HasNormPowerBound e x → F0 V x → ∃ m : ℕ, m ≠ 0 ∧
  ∀ (d c : 𝓞 F) (k : ℕ) (u : Matrix.SpecialLinearGroup (Fin 2) F) (𝔞 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F) (𝔞' 𝔟' : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ' : F), d ≠ 0 →
    (∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsMaximal → d ∈ 𝔭 → ((m : 𝓞 F) * ((discr F : ℤ) : 𝓞 F)) ∉ 𝔭 ∧ x 𝔭 ≠ 0 ∧ HeckeRecursionAt x 𝔭) →
    u.1 = !![1, 0; (m : F) * (c : F) / (d : F), 1] → (∀ v ∈ RowLattice₃ 𝔞 𝔟 ξ, ![(d : F) ^ k * (c : F) * v 1, 0] ∈ RowLattice₃ 𝔞 𝔟 ξ) →
    mv (RowLattice₃ 𝔞 𝔟 ξ) u = RowLattice₃ 𝔞' 𝔟' ξ' → (HilbertQuasimodularForms.UpperHalfPlaneProduct F).EqOn (HilbertQuasimodularForms.sl u V (fv V x (𝔞 / 𝔟) ξ)) (fv V x (𝔞' / 𝔟') ξ')

def MultiWeightCongruenceModularity : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ (V : HilbertQuasimodularForms.T F → ℤ) (e : ℕ) (x : Ideal (𝓞 F) → ℂ), V ≠ 0 → HasNormPowerBound e x → F0 V x →
  (HasTotallyPositiveShifts fun 𝔭 => x 𝔭 ≠ 0 ∧ HeckeRecursionAt x 𝔭) → ∃ M : ℕ, M ≠ 0 ∧ HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ F M) V (fv V x 1 0)

def MultiWeightLevelSeriesProperty : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ (V : HilbertQuasimodularForms.T F → ℤ) (N : ℕ) (a : 𝓞 F → ℂ), N ≠ 0 → HilbertQuasimodularForms.HasPolynomialTraceGrowth a →
  (∀ Δ, HilbertQuasimodularForms.IsFiniteIndexInModularGroup Δ → HilbertQuasimodularForms.IsHilbertModular Δ V (HilbertQuasimodularForms.ev a) → ∃ Δ', HilbertQuasimodularForms.IsFiniteIndexInModularGroup Δ' ∧ HilbertQuasimodularForms.IsHilbertModular Δ' V (HilbertQuasimodularForms.ev (ct N a))) ∧
  ∀ M : ℕ, M ≠ 0 → HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ F M) V (HilbertQuasimodularForms.ev a) → ∃ M' : ℕ, M' ≠ 0 ∧ HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ F M') V (HilbertQuasimodularForms.ev (ct N a))

def LevelIntegerUniformBound : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ N : ℕ, N ≠ 0 → ∃ C : ℝ, ∀ ν : 𝓞 F, HilbertQuasimodularForms.Pos ν → ∃ ε : (𝓞 F)ˣ, IsPositiveOneModInIdeal ⊤ N (ε : 𝓞 F) ∧
  ∀ τ : HilbertQuasimodularForms.T F, τ (((ε : 𝓞 F) * ν : 𝓞 F) : F) ≤ C * (Ideal.absNorm (Ideal.span {ν}) : ℝ)

def RayCoefficientSeriesProperty : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ (V : HilbertQuasimodularForms.T F → ℤ) (N e : ℕ) (a : 𝓞 F → ℂ) (y : Ideal (𝓞 F) → ℂ), N ≠ 0 → 4 ∣ N → HilbertQuasimodularForms.HasPolynomialTraceGrowth a →
  HasNormPowerBound e y → IsRayIdealCoefficient N V a y → ((∃ Δ, HilbertQuasimodularForms.IsFiniteIndexInModularGroup Δ ∧ HilbertQuasimodularForms.IsHilbertModular Δ V (HilbertQuasimodularForms.ev a)) → F0 V y) ∧
    ∀ M : ℕ, M ≠ 0 → HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ F M) V (fv V y 1 0) → ∃ M' : ℕ, M' ≠ 0 ∧ HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ F M') V (HilbertQuasimodularForms.ev (ct N a))

def ChevalleyUnitCongruence₂ : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ), TwoAdicTraceWeights.IsOpenContainingConjugations W → N ≠ 0 → 4 ∣ N → ∃ N' : ℕ, N' ≠ 0 ∧ N ∣ N' ∧
  ∀ ε : 𝓞 (Fx W), IsUnit ε → (N' : 𝓞 (Fx W)) ∣ ε - 1 → ∃ η, IsPositiveOneModInIdeal ⊤ N η ∧ ε = η ^ 2

def DegreeOnePrimesInRay : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ), IsOpen (W : Set (HE.GK ℚ)) → N ≠ 0 →
  ∃ (W₁ : Subgroup (HE.GK ℚ)) (N' : ℕ), W₁ ≤ W ∧ IsOpen (W₁ : Set (HE.GK ℚ)) ∧ N' ≠ 0 ∧ ∀ g ∈ W₁, ∀ u, IsFrobeniusAtValuationSubring W g u →
    (N' : 𝓞 (Fx W)) ∉ pu W u → ∃ π, IsPositiveOneModInIdeal ⊤ N π ∧ pu W u = Ideal.span {π}

def RayPrincipalPrimesProperty : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ), TwoAdicTraceWeights.IsOpenContainingConjugations W → N ≠ 0 →
  HasTotallyPositiveShifts fun 𝔭 : Ideal (𝓞 (Fx W)) => ∃ π, IsPositiveOneModInIdeal ⊤ N π ∧ 𝔭 = Ideal.span {π}

def ForLadicMultiWeightSeries (X : ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)], ℕ → (HilbertQuasimodularForms.T (Fx W) → ℤ) → (𝓞 (Fx W) → ℂ) → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* PadicAlgCl l) (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ)
    (x : Ideal (𝓞 (Fx W)) → PadicAlgCl l) (V : HilbertQuasimodularForms.T (Fx W) → ℤ) (a : 𝓞 (Fx W) → Qb), l ≠ 2 → TwoAdicTraceWeights.IsOpenContainingConjugations W → 2 ≤ Module.finrank ℚ (Fx W) →
    N ≠ 0 → 4 * l ∣ N → PadicProModularity.IsNormMultiplicativeIdealSystem W N x → PadicProModularity.IsSupportedCoefficientFamily l j W N x V ⊤ 1 a → X W N V fun ν => ((a ν : Qb) : ℂ)

def RayIdealCoefficientExists : Prop := ForLadicMultiWeightSeries fun W _ N V a => HilbertQuasimodularForms.HasPolynomialTraceGrowth a ∧ ∃ (N' e : ℕ) (y : Ideal (𝓞 (Fx W)) → ℂ), N' ≠ 0 ∧ N ∣ N' ∧ HasNormPowerBound e y ∧ IsRayIdealCoefficient N' V a y ∧
  ∀ π, IsPositiveOneModInIdeal ⊤ N' π → Prime π → HeckeRecursionAt y (Ideal.span {π})

def CM : Prop := ForLadicMultiWeightSeries fun W _ N V a => V ≠ 0 → (∀ π, IsPositiveOneModInIdeal ⊤ N π → Prime π → a π ≠ 0) → PadicProModularity.IsModularCoefficientSeries V 0 a →
  ∃ N' M : ℕ, N' ≠ 0 ∧ N ∣ N' ∧ M ≠ 0 ∧ HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ (Fx W) M) V (HilbertQuasimodularForms.ev (ct N' a))

def MultiWeightStabilizerPowerReduction : Prop := HilbertQuasimodularForms.F0 → LatticeNeighbourCongruence.L1 → S1 → HeckeRecursionCongruence.WeightedSlashRepresentation → StabilizerPowerMultiWeight
def HeckeCongruenceLatticeImplication : Prop := LatticeNeighbourCongruence.A4 → LatticeNeighbourCongruence.A6 → LatticeNeighbourCongruence.L1 → LatticeNeighbourCongruence.L2 → S1 → S2 → StabilizerPowerMultiWeight → HeckeRecursionCongruence.TotallyRealWeightProposition → HeckeRecursionCongruence.WeightedSlashRepresentation → U7
def HeckeCongruenceFirstImplication : Prop := LatticeNeighbourCongruence.L1 → S1 → HeckeRecursionCongruence.WeightedSlashRepresentation → U7 → MultiWeightCongruenceModularity
def RayCoefficientSeriesReduction : Prop := HilbertQuasimodularForms.F0 → RealQuadraticModularity.TotallyPositiveScalingModularity → MultiWeightLevelSeriesProperty → RayCoefficientSeriesProperty
def SrOf : Prop := CharactersAndValuations.FixedFieldPrimesAndOrbits → PadicProModularity.Sk → DegreeOnePrimesInRay → ChevalleyUnitCongruence₂ → RayPrincipalPrimesProperty
def RayIdealCoefficientOfChevalley : Prop := ChevalleyUnitCongruence₂ → LevelIntegerUniformBound → RayIdealCoefficientExists
def CMOf : Prop := RayIdealCoefficientExists → RayCoefficientSeriesProperty → RayPrincipalPrimesProperty → MultiWeightCongruenceModularity → CM

end Cv
end G
end PadicSections
