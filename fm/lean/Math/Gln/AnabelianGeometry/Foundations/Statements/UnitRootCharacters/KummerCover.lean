import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.NonOrdinaryPoint
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnitRoots.Part04
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnitRoots.Part02
import Gln.AnabelianGeometry.Foundations.Statements.Cusps.Coinvariants
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.Statement

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

open B HR OrderBoundAtPoint RamifiedWittVectors EulerProductAndPowerSums AffineCurveCorrespondences

def IVc : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ θ => ∀ (X₀ Y₀ X Y : Cv K) C₀ C a b y x₁ x₂ ρ V (a₀ : ℕ), FiniteDimensional K X₀.F → Cor p l X₀ Y₀ C₀ → C ≤ C₀ → IsConstantFieldExtension₃ p X₀ a X → IsConstantFieldExtension₃ p Y₀ a Y →
  y ∈ Y₀.F → AffineCurveCorrespondences.IsHighSystemFamily p l θ X Y C a b ![y] ![x₁] ![x₂] ρ V → 1 ≤ a₀ → ∃ (Z : Cv K) (a' : ℕ) (α : HE.Cl K) (h : Z.G ≤ X.G), a₀ ∣ a' ∧ Z.IsAdmissibleCurve p a' ∧ X.F ≤ Z.F ∧ (∀ z ∈ Z.F, IsSeparable X₀.F z) ∧
    (∀ w, Gd Z.F Z.S w ↔ Gd X₀.F X₀.S w) ∧ GeometricProLKernelSet p l Z = GeometricProLKernelSet p l X₀ ∧ (∀ g ∈ X₀.G, ∀ u ∈ Z.G, g * u * g⁻¹ ∈ Z.G) ∧ IsIrreducibleTrivialModEllCube p l Z ((V 0).comp (Subgroup.inclusion h)) ∧
    IsUnitRootKummerElement p l 𝒪 r₀ Z a' (tr l (V 0)) α ∧ ∀ g ∈ GeometricProLKernelSet p l X₀, (∀ f, l ^ b ∣ p ^ f - 1 → g (α ^ (2 * (p ^ f - 1))) = α ^ (2 * (p ^ f - 1))) ∧ ∀ γ ∈ X₀.G, g ((γ α / α) ^ 2) = (γ α / α) ^ 2
def KbK : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ _ => ∀ (X : Cv K) a t α, (Kb p l 𝒪 r₀ X a t α → UnitRootSeriesOnCovers.IsUnitRootKummerElement₂ p l 𝒪 r₀ X a t α) ∧
  (IsUnitRootKummerElement p l 𝒪 r₀ X a t α → ∃ c j : ℕ, UnitRootSeriesOnCovers.IsUnitRootKummerElement₂ p l 𝒪 r₀ X a t (α ^ c) ∧ (α ^ c / α) ^ l ^ j ∈ SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a)
def IrX : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ _ _ θ => ∀ (X Y : Cv K) C a b s y x₁ x₂ ρ V, AffineCurveCorrespondences.IsHighSystemFamily (s := s) p l θ X Y C a b y x₁ x₂ ρ V → ∀ i, IsIrreducibleOnOpenSubgroups p l X (V i)
def HiP : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], p ≠ l → ∀ b x₁ x₂, IsHighExponentPair p l (l ^ b) x₁ x₂ → IsHighExponentPair p l (l ^ b) (p * x₁ % l ^ b) (p * x₂ % l ^ b)
def KummerCoverIrreducibilityReduction : Prop := Nor → R1 → TripodSystemKummerElement → R3 → CorrespondenceConstructions → CoversAndCorrespondences → IrX
def KummerCoverReductionFirst : Prop := CoversAndCorrespondences → KummerElementPairStatement → UnitRootSeriesOnCovers.KummerElementStatement
def KummerCoverReductionSecond : Prop := W4 → EisensteinEmbeddingExists → CuspCoinvariantsGiveZero → SymmetricPowerMatrixExists → CorrespondenceLSeriesComparison → OrdinaryEulerProductStatement → H7 → CuspCoinvariantsNonUnit
def KummerCoverReductionThird : Prop := Nor → R1 → TripodSystemKummerElement → IrX → IntX → CorrespondenceLSeriesComparison → HighFamilyPullbackProperties
def KummerCoverReductionFourth : Prop := Nor → TripodSystemKummerElement → IrX → CorrespondenceConstructions → CoversAndCorrespondences → MoreConstantsStatement → H6 → CuspRamifiedFiniteCharacter → KummerElementPairStatement → ConstantExtensionSettingExists → Cov3 → AbN → EisensteinEmbeddingExists → UnitRootCharacterExists → NonOrdinaryPointStatement → LcN → FrobeniusTwistKummerComparison
def IVcOf : Prop := R1 → IrX → HiP → MoreConstantsStatement → CorrespondenceConstructions → CoversAndCorrespondences → FrobeniusElementsExist₃ → KummerElementPairStatement → HighFamilyPullbackProperties → Cov3 → KuN → FrobeniusTwistKummerComparison → IVc
def KummerCoverReductionFifth : Prop := MoreConstantsStatement → IrX → HighFamilyPullbackProperties → KbX → KbK → UnitRootSeriesOnCovers.KummerElementStatement → IVc → CbN → OrderCongruenceOnOrbits → UnitRootSeriesOnCovers.UnitRootPlaceSetExists
def KummerCoverReductionSixth : Prop := TripodSystemKummerElement → DecompositionGroupBasics → CoversAndCorrespondences → CharacterExponentPairLemma → KbK → UnitRootSeriesOnCovers.LinkedPairsRootClosed
def KummerCoverReductionSeventh : Prop := CharacterExponentPairLemma → UnitRootSeriesOnCovers.KummerElementStatement → CorrespondenceConstructions → MoreConstantsStatement → DecompositionGroupBasics → UnitRootSeriesOnCovers.UnitRootSeriesCoverProperty
def KummerCoverReductionEighth : Prop := HighFamilyPullbackProperties → TripodSystemKummerElement → IrX → IntX → KbX → KbK → EisensteinEmbeddingExists → EmL → CorrespondenceLSeriesComparison → FzN → EulerProductBoundPassesToLimit → TripodSmallImage

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
