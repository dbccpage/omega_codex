import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.PoissonSummation
import Gln.AnabelianGeometry.Foundations.Statements.RealQuadraticModularity.Basic
import Gln.AnabelianGeometry.Foundations.Statements.RealQuadraticModularity.GroupAction

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace LatticeNeighbourCongruence

open Classical NumberField Finset
open scoped nonZeroDivisors

section

variable {F : Type} [Field F] [NumberField F]

def RowLattice₃ (𝔞 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F) : Set (Fin 2 → F) :=
  {v | v 0 ∈ 𝔞.1 ∧ v 1 - v 0 * ξ ∈ 𝔟.1}

def mv (L : Set (Fin 2 → F)) (γ : Matrix.SpecialLinearGroup (Fin 2) F) : Set (Fin 2 → F) :=
  (fun v => Matrix.vecMul v γ.1) '' L

def RowLatticeNeighbours (𝔭' 𝔞 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F) : Set (Set (Fin 2 → F)) :=
  {L | L = RowLattice₃ (𝔭' * 𝔞) 𝔟 ξ ∨ ∃ j ∈ (𝔟 / 𝔞).1, L = RowLattice₃ 𝔞 (𝔭' * 𝔟) (ξ + j)}

def fs (x : Ideal (𝓞 F) → ℂ) (𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F) (z : HilbertQuasimodularForms.T F → ℂ) : ℂ :=
  ((FractionalIdeal.absNorm 𝔱.1 : ℚ) : ℂ) * ∑' ν : F, if HilbertQuasimodularForms.IsTotallyPositiveElement ν ∧ ν ∈ 𝔱.1 then
    x (((FractionalIdeal.spanSingleton (𝓞 F)⁰ ν * (𝔱⁻¹).1 : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)) *
      HilbertQuasimodularForms.eF ν (fun τ => z τ + ((τ ξ : ℝ) : ℂ)) else 0

def HasNormSquareGrowth (x : Ideal (𝓞 F) → ℂ) : Prop := ∀ 𝔫 : Ideal (𝓞 F), 𝔫 ≠ ⊥ → ‖x 𝔫‖ ≤ (Ideal.absNorm 𝔫 : ℝ) ^ 2

def NarrowClassWeightTwoSeries (x : Ideal (𝓞 F) → ℂ) : Prop :=
  ∃ 𝒯 : Finset (FractionalIdeal (𝓞 F)⁰ F)ˣ,
    (∀ 𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ, ∃ 𝔰 ∈ 𝒯, ∃ μ : F, HilbertQuasimodularForms.IsTotallyPositiveElement μ ∧
      𝔱.1 = FractionalIdeal.spanSingleton (𝓞 F)⁰ μ * 𝔰.1) ∧
    ∀ 𝔰 ∈ 𝒯, ∃ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F), HilbertQuasimodularForms.IsFiniteIndexInModularGroup Δ ∧
      HilbertQuasimodularForms.IsHilbertModular Δ (fun _ => 2) (fs x 𝔰 0)

end

def L1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝔞 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F),
  (∀ (𝔞' 𝔟' : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ' : F),
    RowLattice₃ 𝔞 𝔟 ξ = RowLattice₃ 𝔞' 𝔟' ξ' ↔ 𝔞 = 𝔞' ∧ 𝔟 = 𝔟' ∧ ξ - ξ' ∈ (𝔟 / 𝔞).1) ∧
  ∀ γ : Matrix.SpecialLinearGroup (Fin 2) F, ∃ (𝔞' 𝔟' : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ' : F),
    ∀ 𝔠 : (FractionalIdeal (𝓞 F)⁰ F)ˣ, mv (RowLattice₃ (𝔠 * 𝔞) (𝔠 * 𝔟) ξ) γ = RowLattice₃ (𝔠 * 𝔞') (𝔠 * 𝔟') ξ'

def L2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝔭 : Ideal (𝓞 F)), 𝔭.IsMaximal →
  ∀ 𝔭' : (FractionalIdeal (𝓞 F)⁰ F)ˣ, 𝔭'.1 = (𝔭 : FractionalIdeal (𝓞 F)⁰ F) →
  ∀ (𝔞 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F),
    (∀ (𝔞' 𝔟' : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ' : F), RowLattice₃ 𝔞' 𝔟' ξ' ∈ RowLatticeNeighbours 𝔭' 𝔞 𝔟 ξ ↔
      RowLattice₃ (𝔭' * 𝔞) (𝔭' * 𝔟) ξ ⊂ RowLattice₃ 𝔞' 𝔟' ξ' ∧ RowLattice₃ 𝔞' 𝔟' ξ' ⊂ RowLattice₃ 𝔞 𝔟 ξ) ∧
    (RowLatticeNeighbours 𝔭' 𝔞 𝔟 ξ).ncard = Ideal.absNorm 𝔭 + 1 ∧
    ∀ L ∈ RowLatticeNeighbours 𝔭' 𝔞 𝔟 ξ, ∃ (γ : Matrix.SpecialLinearGroup (Fin 2) F)
      (𝔞' 𝔟' : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ' : F),
      mv (RowLattice₃ 𝔞 𝔟 ξ) γ = RowLattice₃ 𝔞' 𝔟' ξ' ∧ mv L γ = RowLattice₃ (𝔭' * 𝔞') 𝔟' ξ'

def S1 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ x : Ideal (𝓞 F) → ℂ, HasNormSquareGrowth x → ∀ (𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F),
    DifferentiableOn ℂ (fs x 𝔱 ξ) (HilbertQuasimodularForms.UpperHalfPlaneProduct F) ∧ (∀ j ∈ (𝔱⁻¹).1, fs x 𝔱 (ξ + j) = fs x 𝔱 ξ) ∧
    ∀ (μ : F) (𝔱' : (FractionalIdeal (𝓞 F)⁰ F)ˣ), HilbertQuasimodularForms.IsTotallyPositiveElement μ →
      𝔱'.1 = FractionalIdeal.spanSingleton (𝓞 F)⁰ μ * 𝔱.1 → ∀ z : HilbertQuasimodularForms.T F → ℂ,
        fs x 𝔱' ξ z = (∏ τ : HilbertQuasimodularForms.T F, ((τ μ : ℝ) : ℂ)) *
          fs x 𝔱 (μ * ξ) (fun τ => ((τ μ : ℝ) : ℂ) * z τ)

def S2 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ x : Ideal (𝓞 F) → ℂ, HasNormSquareGrowth x → ∀ (𝔭 : Ideal (𝓞 F)), 𝔭.IsMaximal →
  ∀ 𝔭' : (FractionalIdeal (𝓞 F)⁰ F)ˣ, 𝔭'.1 = (𝔭 : FractionalIdeal (𝓞 F)⁰ F) →
  ∀ (𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F) (R : Finset F), ((discr F : ℤ) : 𝓞 F) ∉ 𝔭 →
    (∀ 𝔫 : Ideal (𝓞 F), (¬ 𝔭 ∣ 𝔫 → x (𝔭 * 𝔫) = x 𝔭 * x 𝔫) ∧
      x 𝔭 * x (𝔭 * 𝔫) = x (𝔭 ^ 2 * 𝔫) + (Ideal.absNorm 𝔭 : ℂ) * x 𝔫) →
    (∀ j ∈ R, j ∈ (𝔱⁻¹).1) → (∀ i ∈ (𝔱⁻¹).1, ∃! j, j ∈ R ∧ i - j ∈ (𝔭' / 𝔱).1) →
    ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F, fs x (𝔭' * 𝔱) ξ z + ∑ j ∈ R, fs x (𝔱 / 𝔭') (ξ + j) z = x 𝔭 * fs x 𝔱 ξ z

def StabilizerPowerFixesSeries : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ x : Ideal (𝓞 F) → ℂ, HasNormSquareGrowth x → NarrowClassWeightTwoSeries x → ∃ m : ℕ, m ≠ 0 ∧
    ∀ (𝔞 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F),
      (∀ γ : Matrix.SpecialLinearGroup (Fin 2) F, mv (RowLattice₃ 𝔞 𝔟 ξ) γ = RowLattice₃ 𝔞 𝔟 ξ →
        (HilbertQuasimodularForms.UpperHalfPlaneProduct F).EqOn (HilbertQuasimodularForms.sl (γ ^ m) (fun _ => 2) (fs x (𝔞 / 𝔟) ξ)) (fs x (𝔞 / 𝔟) ξ)) ∧
      {h : HilbertQuasimodularForms.H F → ℂ | ∃ γ : Matrix.SpecialLinearGroup (Fin 2) F, mv (RowLattice₃ 𝔞 𝔟 ξ) γ = RowLattice₃ 𝔞 𝔟 ξ ∧
        ∀ z : HilbertQuasimodularForms.H F, h z = HilbertQuasimodularForms.sl γ (fun _ => 2) (fs x (𝔞 / 𝔟) ξ) z.1}.Finite

def DensePeriodsWeightTwoVanishing : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ (𝔭 : Ideal (𝓞 F)), 𝔭.IsMaximal →
  ∀ 𝔭' : (FractionalIdeal (𝓞 F)⁰ F)ˣ, 𝔭'.1 = (𝔭 : FractionalIdeal (𝓞 F)⁰ F) →
  ∀ (𝔰 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (h : (HilbertQuasimodularForms.T F → ℂ) → ℂ), DifferentiableOn ℂ h (HilbertQuasimodularForms.UpperHalfPlaneProduct F) →
    (∀ k : ℕ, ∀ j ∈ (𝔰 / 𝔭' ^ k).1, ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F, h (fun τ => z τ + ((τ j : ℝ) : ℂ)) = h z) →
    ∀ γ : Matrix.SpecialLinearGroup (Fin 2) F, γ 1 0 ≠ 0 →
      (HilbertQuasimodularForms.UpperHalfPlaneProduct F).EqOn (HilbertQuasimodularForms.sl γ (fun _ => 2) h) h → ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F, h z = 0

def WeightTwoSlashRepresentation : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F →
  ∃ (U : Submodule ℂ (HilbertQuasimodularForms.H F → ℂ)) (ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) F) U),
    (∀ h, h ∈ U ↔ h ∈ HilbertQuasimodularForms.HolomorphicFunctionRing F) ∧
    ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) F) (h : U) (z w : HilbertQuasimodularForms.H F), w.1 = HilbertQuasimodularForms.moebiusActionAtEmbeddings γ z.1 →
      (ρ γ⁻¹ h).1 z = (HilbertQuasimodularForms.AutomorphyFactorProduct γ z.1 (fun _ => 2))⁻¹ * h.1 w

def U7 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ x : Ideal (𝓞 F) → ℂ, HasNormSquareGrowth x → NarrowClassWeightTwoSeries x → ∃ m : ℕ, m ≠ 0 ∧
    ∀ (d c : 𝓞 F) (k : ℕ) (u : Matrix.SpecialLinearGroup (Fin 2) F)
      (𝔞 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F) (𝔞' 𝔟' : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ' : F),
      d ≠ 0 →
      (∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsMaximal → d ∈ 𝔭 → ((m : 𝓞 F) * ((discr F : ℤ) : 𝓞 F)) ∉ 𝔭 ∧ x 𝔭 ≠ 0 ∧
        ∀ 𝔫 : Ideal (𝓞 F), (¬ 𝔭 ∣ 𝔫 → x (𝔭 * 𝔫) = x 𝔭 * x 𝔫) ∧
          x 𝔭 * x (𝔭 * 𝔫) = x (𝔭 ^ 2 * 𝔫) + (Ideal.absNorm 𝔭 : ℂ) * x 𝔫) →
      u.1 = !![1, 0; (m : F) * (c : F) / (d : F), 1] →
      (∀ v ∈ RowLattice₃ 𝔞 𝔟 ξ, ![(d : F) ^ k * (c : F) * v 1, 0] ∈ RowLattice₃ 𝔞 𝔟 ξ) →
      mv (RowLattice₃ 𝔞 𝔟 ξ) u = RowLattice₃ 𝔞' 𝔟' ξ' →
      (HilbertQuasimodularForms.UpperHalfPlaneProduct F).EqOn (HilbertQuasimodularForms.sl u (fun _ => 2) (fs x (𝔞 / 𝔟) ξ)) (fs x (𝔞' / 𝔟') ξ')

def LatticeSeriesFirstImplication : Prop := L1 → L2
def StabilizerPowerReduction : Prop := HilbertQuasimodularForms.F0 → L1 → S1 → WeightTwoSlashRepresentation → StabilizerPowerFixesSeries
def LatticeSeriesSecondImplication : Prop := A4 → A6 → L1 → L2 → S1 → S2 → StabilizerPowerFixesSeries → DensePeriodsWeightTwoVanishing → WeightTwoSlashRepresentation → U7
def CGOf : Prop := RealQuadraticModularity.Mx → L1 → S1 → WeightTwoSlashRepresentation → RealQuadraticModularity.ShiftWithPrimeNormsOneModFour → U7 → RealQuadraticModularity.FiniteIndexToCongruenceModularity

end LatticeNeighbourCongruence
end G
end PadicSections
