import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnitRoots.KummerElement
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.FrobeniusUnitRoots
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnitRoots.Part03
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnitRoots.Part01

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences
namespace UnitRootSeriesOnCovers

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
variable (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K))
def AreRepresentationLinkedElements (αY αX : HE.Cl K) : Prop := ∃ (a a' b x₁ x₂ : ℕ) (X' Y' : Cv K) (C' : _) (y : HE.Cl K) (ρ : Fin 1 → (Y'.G →* G2 l)) (V : Fin 1 → (X'.G →* G2 l)), IsConstantFieldExtension₃ p X a X' ∧
  IsConstantFieldExtension₃ p Y a Y' ∧ C' ≤ C ∧ IsHighSystemFamily p l θ X' Y' C' a b ![y] ![x₁] ![x₂] ρ V ∧ IsUnitRootKummerElement₂ p l 𝒪 r₀ Y' a' (tr l (ρ 0)) αY ∧ IsUnitRootKummerElement₂ p l 𝒪 r₀ X' a' (tr l (V 0)) αX
def LinkedPairsSubgroup : Subgroup ((HE.Cl K)ˣ × (HE.Cl K)ˣ) := Subgroup.closure {φ | AreRepresentationLinkedElements p l 𝒪 r₀ θ X Y C φ.1 φ.2 ∨ AreLinkedRadicals p l X Y C φ.1 φ.2}
def LinkedPairsRootClosed : Prop := ForallPlaceCurvePairData fun p l _ _ _ _ _ 𝒪 r₀ θ X Y C _ => ∀ m φ, 1 ≤ m → Nat.Coprime m (l * p) → φ ^ m ∈ PPm p l 𝒪 r₀ θ X Y C m → φ ∈ LinkedPairsSubgroup p l 𝒪 r₀ θ X Y C

def UnitRootSeriesCoverProperty : Prop := ForallPlaceCurvePairData fun p l _ _ K _ _ 𝒪 r₀ θ X Y C _ => ∀ φ ∈ LinkedPairsSubgroup p l 𝒪 r₀ θ X Y C, ∀ Z : Cv K, FiniteDimensional K Z.F → Z.S.Finite → X.F ≤ Z.F →
  ∃ (a b s : ℕ) (Z' Y' : Cv K) (C' : _) (y : _) (x₁ x₂ κ : Fin s → ℕ) (ρ : _) (V : _) (τX : _) (τY : Y'.G →* (kF (K := K) p)ˣ), Ext p Z Z' a ∧ IsConstantFieldExtension₃ p Y a Y' ∧
    IsHighSystemFamily p l θ Z' Y' C' a b y x₁ x₂ ρ V ∧ IsOpen (τY.ker : Set Y'.G) ∧ (∀ g : Y'.G, g.1 ∈ GeometricProLKernelSet p l Y' → τY g = 1) ∧
    (∀ (g : Z'.G) (g' : Y'.G), (g.1, g'.1) ∈ C' → τX g = τY g') ∧ FrobeniusMovesByUnitRoots p l 𝒪 r₀ Z' V τX κ φ.2 ∧ FrobeniusMovesByUnitRoots p l 𝒪 r₀ Y' ρ τY κ φ.1
def LinkedPairsConsequence : Prop := ForallPlaceCurvePairData fun p l _ _ K _ _ 𝒪 r₀ θ X Y C _ => ∀ φ ∈ LinkedPairsSubgroup p l 𝒪 r₀ θ X Y C, ∀ (Z : Cv K) (f a₀ : ℕ), FiniteDimensional K Z.F → Z.S.Finite → X.F ≤ Z.F →
  1 ≤ f → 1 ≤ a₀ → (∀ w, Gd Y.F Y.S w → w.valuation (φ.1 : HE.Cl K) = 1) → ∃ (a : ℕ) (Z' Y' : Cv K), a₀ ∣ a ∧ Ext p Z Z' a ∧ Ext p Y Y' a ∧
    Ser p Z' Y' a ((φ.2 : HE.Cl K) ^ (p ^ f - 1)) ((φ.1 : HE.Cl K) ^ (p ^ f - 1)) (p ^ f)
def UnitRootReductionOne : Prop := CharacterExponentPairLemma → TripodSystemKummerElement → CorrespondenceConstructions → MoreConstantsStatement → LinkedPairsRootClosed
def UnitRootReductionTwo : Prop := CharacterExponentPairLemma → KummerElementStatement → CorrespondenceConstructions → MoreConstantsStatement → UnitRootSeriesCoverProperty
def UnitRootSeriesImplication : Prop := EulerProductLogDerivative → FrobeniusElementsExist₃ → MoreConstantsStatement → TripodSmallImage → UnitRootSeriesCoverProperty → LinkedPairsConsequence
def UnitRootFinalReduction : Prop := LinkedPairsRootClosed → LinkedPairsConsequence → P3s


end UnitRootSeriesOnCovers
end AffineCurveCorrespondences
end G
end PadicSections

end
