import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ProModularity.Shifts
import Gln.AnabelianGeometry.Foundations.Statements.RealQuadraticModularity.LatticesAndSeries

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace HeckeRecursionCongruence

open Classical NumberField Finset
open scoped nonZeroDivisors
open LatticeNeighbourCongruence (RowLattice₃ mv L1 L2 A4 A6)
open RealQuadraticModularity (Fx Qb pu IsFrobeniusAtValuationSubring sr)
open PadicProModularity (Mw IsModularCoefficientSeries MatchesFrobeniusData HasShiftsWithPrimesIn IsEisensteinTraceRep HasIntegralTraceBounds IsProModularOver FiniteSystemStatement cy)

section
variable {F : Type} [Field F] [NumberField F]

def kk (w : ℕ) (ι : HilbertQuasimodularForms.T F → ℕ) : HilbertQuasimodularForms.T F → ℤ := fun τ => (w : ℤ) + 1 - 2 * (ι τ : ℤ)

def fw (w : ℕ) (ι : HilbertQuasimodularForms.T F → ℕ) (x : Ideal (𝓞 F) → ℂ) (𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F) (z : HilbertQuasimodularForms.T F → ℂ) : ℂ :=
  ((((FractionalIdeal.absNorm 𝔱.1 : ℚ) : ℝ) ^ (((w : ℝ) + 1) / 2) : ℝ) : ℂ) * ∑' ν : F, if HilbertQuasimodularForms.IsTotallyPositiveElement ν ∧ ν ∈ 𝔱.1 then
    x (((FractionalIdeal.spanSingleton (𝓞 F)⁰ ν * (𝔱⁻¹).1 : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)) / (∏ τ : HilbertQuasimodularForms.T F, ((τ ν : ℝ) : ℂ) ^ ι τ) *
      HilbertQuasimodularForms.eF ν (fun τ => z τ + ((τ ξ : ℝ) : ℂ)) else 0

def HasNormPowerBound (e : ℕ) (x : Ideal (𝓞 F) → ℂ) : Prop := ∀ 𝔫 : Ideal (𝓞 F), 𝔫 ≠ ⊥ → ‖x 𝔫‖ ≤ (Ideal.absNorm 𝔫 : ℝ) ^ e

def NarrowClassWeightedSeries (w : ℕ) (ι : HilbertQuasimodularForms.T F → ℕ) (x : Ideal (𝓞 F) → ℂ) : Prop :=
  ∃ 𝒯 : Finset (FractionalIdeal (𝓞 F)⁰ F)ˣ,
    (∀ 𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ, ∃ 𝔰 ∈ 𝒯, ∃ μ : F, HilbertQuasimodularForms.IsTotallyPositiveElement μ ∧
      𝔱.1 = FractionalIdeal.spanSingleton (𝓞 F)⁰ μ * 𝔰.1) ∧
    ∀ 𝔰 ∈ 𝒯, ∃ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F), HilbertQuasimodularForms.IsFiniteIndexInModularGroup Δ ∧
      HilbertQuasimodularForms.IsHilbertModular Δ (kk w ι) (fw w ι x 𝔰 0)

end

def S1 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ (w e : ℕ) (ι : HilbertQuasimodularForms.T F → ℕ) (x : Ideal (𝓞 F) → ℂ), HasNormPowerBound e x → ∀ (𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F),
    DifferentiableOn ℂ (fw w ι x 𝔱 ξ) (HilbertQuasimodularForms.UpperHalfPlaneProduct F) ∧ (∀ j ∈ (𝔱⁻¹).1, fw w ι x 𝔱 (ξ + j) = fw w ι x 𝔱 ξ) ∧
    ∀ (μ : F) (𝔱' : (FractionalIdeal (𝓞 F)⁰ F)ˣ), HilbertQuasimodularForms.IsTotallyPositiveElement μ →
      𝔱'.1 = FractionalIdeal.spanSingleton (𝓞 F)⁰ μ * 𝔱.1 → ∀ z : HilbertQuasimodularForms.T F → ℂ,
        fw w ι x 𝔱' ξ z = (∏ τ : HilbertQuasimodularForms.T F, (((τ μ : ℝ) ^ (((kk w ι τ : ℤ) : ℝ) / 2) : ℝ) : ℂ)) *
          fw w ι x 𝔱 (μ * ξ) (fun τ => ((τ μ : ℝ) : ℂ) * z τ)

def S2 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ (w e : ℕ) (ι : HilbertQuasimodularForms.T F → ℕ) (x : Ideal (𝓞 F) → ℂ), HasNormPowerBound e x → ∀ (𝔭 : Ideal (𝓞 F)), 𝔭.IsMaximal →
  ∀ 𝔭' : (FractionalIdeal (𝓞 F)⁰ F)ˣ, 𝔭'.1 = (𝔭 : FractionalIdeal (𝓞 F)⁰ F) →
  ∀ (𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F) (R : Finset F), ((discr F : ℤ) : 𝓞 F) ∉ 𝔭 →
    (∀ 𝔫 : Ideal (𝓞 F), (¬ 𝔭 ∣ 𝔫 → x (𝔭 * 𝔫) = x 𝔭 * x 𝔫) ∧
      x 𝔭 * x (𝔭 * 𝔫) = x (𝔭 ^ 2 * 𝔫) + (Ideal.absNorm 𝔭 : ℂ) ^ w * x 𝔫) →
    (∀ j ∈ R, j ∈ (𝔱⁻¹).1) → (∀ i ∈ (𝔱⁻¹).1, ∃! j, j ∈ R ∧ i - j ∈ (𝔭' / 𝔱).1) →
    ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F, fw w ι x (𝔭' * 𝔱) ξ z + ∑ j ∈ R, fw w ι x (𝔱 / 𝔭') (ξ + j) z =
      (((Ideal.absNorm 𝔭 : ℝ) ^ ((1 - (w : ℝ)) / 2) : ℝ) : ℂ) * x 𝔭 * fw w ι x 𝔱 ξ z

def StabilizerPowerFixesWeightedSeries : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ (w e : ℕ) (ι : HilbertQuasimodularForms.T F → ℕ) (x : Ideal (𝓞 F) → ℂ), HasNormPowerBound e x → NarrowClassWeightedSeries w ι x → ∃ m : ℕ, m ≠ 0 ∧
    ∀ (𝔞 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F),
      (∀ γ : Matrix.SpecialLinearGroup (Fin 2) F, mv (RowLattice₃ 𝔞 𝔟 ξ) γ = RowLattice₃ 𝔞 𝔟 ξ →
        (HilbertQuasimodularForms.UpperHalfPlaneProduct F).EqOn (HilbertQuasimodularForms.sl (γ ^ m) (kk w ι) (fw w ι x (𝔞 / 𝔟) ξ)) (fw w ι x (𝔞 / 𝔟) ξ)) ∧
      {h : HilbertQuasimodularForms.H F → ℂ | ∃ γ : Matrix.SpecialLinearGroup (Fin 2) F, mv (RowLattice₃ 𝔞 𝔟 ξ) γ = RowLattice₃ 𝔞 𝔟 ξ ∧
        ∀ z : HilbertQuasimodularForms.H F, h z = HilbertQuasimodularForms.sl γ (kk w ι) (fw w ι x (𝔞 / 𝔟) ξ) z.1}.Finite

def TotallyRealWeightProposition : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ V : HilbertQuasimodularForms.T F → ℤ, V ≠ 0 → ∀ (𝔭 : Ideal (𝓞 F)), 𝔭.IsMaximal →
  ∀ 𝔭' : (FractionalIdeal (𝓞 F)⁰ F)ˣ, 𝔭'.1 = (𝔭 : FractionalIdeal (𝓞 F)⁰ F) →
  ∀ (𝔰 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (h : (HilbertQuasimodularForms.T F → ℂ) → ℂ), DifferentiableOn ℂ h (HilbertQuasimodularForms.UpperHalfPlaneProduct F) →
    (∀ k : ℕ, ∀ j ∈ (𝔰 / 𝔭' ^ k).1, ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F, h (fun τ => z τ + ((τ j : ℝ) : ℂ)) = h z) →
    ∀ γ : Matrix.SpecialLinearGroup (Fin 2) F, γ 1 0 ≠ 0 →
      (HilbertQuasimodularForms.UpperHalfPlaneProduct F).EqOn (HilbertQuasimodularForms.sl γ V h) h → ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F, h z = 0

def WeightedSlashRepresentation : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → ∀ V : HilbertQuasimodularForms.T F → ℤ,
  ∃ (U : Submodule ℂ (HilbertQuasimodularForms.H F → ℂ)) (ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) F) U),
    (∀ h, h ∈ U ↔ h ∈ HilbertQuasimodularForms.HolomorphicFunctionRing F) ∧
    ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) F) (h : U) (z w : HilbertQuasimodularForms.H F), w.1 = HilbertQuasimodularForms.moebiusActionAtEmbeddings γ z.1 →
      (ρ γ⁻¹ h).1 z = (HilbertQuasimodularForms.AutomorphyFactorProduct γ z.1 V)⁻¹ * h.1 w

def U7 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ (w e : ℕ) (ι : HilbertQuasimodularForms.T F → ℕ) (x : Ideal (𝓞 F) → ℂ), (∀ τ, 2 * ι τ ≤ w) → HasNormPowerBound e x → NarrowClassWeightedSeries w ι x → ∃ m : ℕ, m ≠ 0 ∧
    ∀ (d c : 𝓞 F) (k : ℕ) (u : Matrix.SpecialLinearGroup (Fin 2) F)
      (𝔞 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F) (𝔞' 𝔟' : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ' : F),
      d ≠ 0 →
      (∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsMaximal → d ∈ 𝔭 → ((m : 𝓞 F) * ((discr F : ℤ) : 𝓞 F)) ∉ 𝔭 ∧ x 𝔭 ≠ 0 ∧
        ∀ 𝔫 : Ideal (𝓞 F), (¬ 𝔭 ∣ 𝔫 → x (𝔭 * 𝔫) = x 𝔭 * x 𝔫) ∧
          x 𝔭 * x (𝔭 * 𝔫) = x (𝔭 ^ 2 * 𝔫) + (Ideal.absNorm 𝔭 : ℂ) ^ w * x 𝔫) →
      u.1 = !![1, 0; (m : F) * (c : F) / (d : F), 1] →
      (∀ v ∈ RowLattice₃ 𝔞 𝔟 ξ, ![(d : F) ^ k * (c : F) * v 1, 0] ∈ RowLattice₃ 𝔞 𝔟 ξ) →
      mv (RowLattice₃ 𝔞 𝔟 ξ) u = RowLattice₃ 𝔞' 𝔟' ξ' →
      (HilbertQuasimodularForms.UpperHalfPlaneProduct F).EqOn (HilbertQuasimodularForms.sl u (kk w ι) (fw w ι x (𝔞 / 𝔟) ξ)) (fw w ι x (𝔞' / 𝔟') ξ')

def FullSeriesIsModular (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (w : ℕ) (ι : HilbertQuasimodularForms.T (Fx W) → ℕ) (a : Ideal (𝓞 (Fx W)) → Qb) (𝔱 : Ideal (𝓞 (Fx W)))
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (Fx W))) : Prop :=
  HilbertQuasimodularForms.IsHilbertModular Δ (kk w ι) (HilbertQuasimodularForms.ev fun ν => sr W a 0 𝔱 1 ν / ∏ τ : HilbertQuasimodularForms.T (Fx W), ((τ (ν : Fx W) : ℝ) : ℂ) ^ ι τ)

def P0 (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (w : ℕ) (D a : Ideal (𝓞 (Fx W)) → Qb) (𝔭 : Ideal (𝓞 (Fx W))) : Prop :=
  a 𝔭 ≠ 0 ∧ D 𝔭 = (Ideal.absNorm 𝔭 : Qb) ^ w ∧ Ideal.absNorm 𝔭 % 4 = 1

def ForHeckeRecursionData (X : ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)], ℕ → ℕ → (HilbertQuasimodularForms.T (Fx W) → ℕ) → (Ideal (𝓞 (Fx W)) → Qb) → (Ideal (𝓞 (Fx W)) → Qb) → Prop) : Prop :=
  ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N w e : ℕ) (ι : HilbertQuasimodularForms.T (Fx W) → ℕ) (D a : Ideal (𝓞 (Fx W)) → Qb), TwoAdicTraceWeights.IsOpenContainingConjugations W →
    2 ≤ Module.finrank ℚ (Fx W) → N ≠ 0 → 4 ∣ N → Mw W N D a → HasNormPowerBound e (fun 𝔫 => ((a 𝔫 : Qb) : ℂ)) → (∀ τ, 2 * ι τ ≤ w) →
    (∀ 𝔞 : Ideal (𝓞 (Fx W)), IsCoprime 𝔞 (Ideal.span {(N : 𝓞 (Fx W))}) → IsModularCoefficientSeries (fun _ => (w : ℤ) + 1) ι (sr W a 0 𝔞 N)) → X W N w ι D a

def HeckeRecursionSeriesExists : Prop := ForHeckeRecursionData fun W _ N w ι D a => ∀ 𝔱 : Ideal (𝓞 (Fx W)), IsCoprime 𝔱 (Ideal.span {(N : 𝓞 (Fx W))}) → ∃ Δ, HilbertQuasimodularForms.IsFiniteIndexInModularGroup Δ ∧ FullSeriesIsModular W w ι a 𝔱 Δ

def CongruenceModularityOfRecursion : Prop := ForHeckeRecursionData fun W _ N w ι D a => HasShiftsWithPrimesIn (P0 W w D a) → ∀ 𝔱 : Ideal (𝓞 (Fx W)), 𝔱 ≠ ⊥ → ∃ M : ℕ, M ≠ 0 ∧ FullSeriesIsModular W w ι a 𝔱 (HilbertQuasimodularForms.Γ (Fx W) M)

def WeightedFrobeniusTraceCondition : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* PadicAlgCl l) (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')]
  (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) (PadicAlgCl l)) (N w c : ℕ) (D a : Ideal (𝓞 (Fx W')) → Qb), W' ≤ W → TwoAdicTraceWeights.IsOpenContainingConjugations W' →
  Continuous r → HasIntegralTraceBounds l j W S r w (fun q => (q : ℝ) ^ c) → N ≠ 0 → 4 * l ∣ N → Mw W' N D a → MatchesFrobeniusData l j W W' r N D a →
  (∀ u : ValuationSubring (HE.Cl ℚ), u ≠ ⊤ → (N : 𝓞 (Fx W')) ∉ pu W' u → UnramifiedTowerFamily.Off S u) →
  HasShiftsWithPrimesIn (P0 W' w D a) ∧ ∃ e : ℕ, HasNormPowerBound e fun 𝔫 => ((a 𝔫 : Qb) : ℂ)

def HasCongruenceModularTraces (l : ℕ) [Fact l.Prime] (j : Qb →+* PadicAlgCl l) (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')]
    (r : W →* GL (Fin 2) (PadicAlgCl l)) (w : ℕ) : Prop :=
  ∃ (N e : ℕ) (D a : Ideal (𝓞 (Fx W')) → Qb) (ι : HilbertQuasimodularForms.T (Fx W') → ℕ), N ≠ 0 ∧ 4 ∣ N ∧ Mw W' N D a ∧ MatchesFrobeniusData l j W W' r N D a ∧
    HasNormPowerBound e (fun 𝔫 => ((a 𝔫 : Qb) : ℂ)) ∧ (∀ τ, 2 * ι τ ≤ w) ∧
    ∀ 𝔱 : Ideal (𝓞 (Fx W')), 𝔱 ≠ ⊥ → ∃ M : ℕ, M ≠ 0 ∧ FullSeriesIsModular W' w ι a 𝔱 (HilbertQuasimodularForms.Γ (Fx W') M)

def LadicCongruenceModularity : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* PadicAlgCl l) (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')]
  (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) (PadicAlgCl l)), FiniteSystemStatement l → W' ≤ W → TwoAdicTraceWeights.IsOpenContainingConjugations W' → IsEisensteinTraceRep l W S r →
  IsProModularOver l W W' r → ∀ w c : ℕ, HasIntegralTraceBounds l j W S r w (fun q => (q : ℝ) ^ c) → HasCongruenceModularTraces l j W W' r w

def TwoAdicCongruenceModularity : Prop := ∀ (j : Qb →+* PadicAlgCl 2) (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ))
  (r : W →* GL (Fin 2) (PadicAlgCl 2)) (w c : ℕ), IsEisensteinTraceRep 2 W S r → HasIntegralTraceBounds 2 j W S r w (fun q => (q : ℝ) ^ c) →
  ∃ (W' : Subgroup (HE.GK ℚ)) (_ : NumberField (Fx W')), RealQuadraticModularity.RealQuadraticChain W W' ∧ 2 ≤ Module.finrank ℚ (Fx W') ∧ HasCongruenceModularTraces 2 j W W' r w

def WeightedStabilizerPowerReduction : Prop := HilbertQuasimodularForms.F0 → L1 → S1 → WeightedSlashRepresentation → StabilizerPowerFixesWeightedSeries
def HeckeRecursionLatticeImplication : Prop := A4 → A6 → L1 → L2 → S1 → S2 → StabilizerPowerFixesWeightedSeries → TotallyRealWeightProposition → WeightedSlashRepresentation → U7
def HeckeRecursionScalingImplication : Prop := RealQuadraticModularity.TotallyPositiveScalingModularity → HeckeRecursionSeriesExists
def HeckeRecursionFirstImplication : Prop := RealQuadraticModularity.Ce → L1 → S1 → WeightedSlashRepresentation → U7 → HeckeRecursionSeriesExists → CongruenceModularityOfRecursion
def HeckeRecursionSecondImplication : Prop := CharactersAndValuations.FixedFieldPrimesAndOrbits → PadicProModularity.Mx → PadicProModularity.Sk → WeightedFrobeniusTraceCondition
def LadicCongruenceModularityReduction : Prop := PadicProModularity.ProModularityWeightLemma → WeightedFrobeniusTraceCondition → CongruenceModularityOfRecursion → LadicCongruenceModularity

end HeckeRecursionCongruence
end G
end PadicSections
