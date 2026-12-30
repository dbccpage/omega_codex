import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.SeriesOnCovers
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.FrobeniusUnitRoots
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.DegreeZeroDivisors
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.OrderAtPlace
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.SingleLevel
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.OrderBounds.PBasisExpansion
import Gln.AnabelianGeometry.Foundations.Valuations.OrderBounds.FractionalPartSum
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.Statement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Defs
import Gln.AnabelianGeometry.Foundations.Statements.Cusps.Coinvariants
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses
import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Part02
import Gln.AnabelianGeometry.Foundations.Statements.Places.Part02
import Gln.AnabelianGeometry.Foundations.Algebra.PadicExponents.CompatibleSystems

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots CharacterSumRootsModLevel EulerProductAndPowerSums KummerReductionSourceData

def PlacesBasicProperties : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (X : Cv K) (w : ValuationSubring (HE.Cl K)), FiniteDimensional K X.F → w ≠ ⊤ →
  (∃! rs : w →+* kF (K := K) p, ∀ x : w, w.valuation ((x : HE.Cl K) - (rs x : HE.Cl K)) < 1) ∧ (∃ g ∈ X.G, ∃ n, HE.Fr p g w n) ∧
  (∀ g, HE.act g w = w → (g ∈ HE.barPart (K := K) p ⊤ ↔ HE.InertAt g w) ∧ ∀ n, 1 ≤ n → ((∀ c ∈ HE.kSet (K := K) p, g c = c ^ p ^ n) ↔ HE.Fr p g w n)) ∧
  (∃ t ∈ X.F, IsUniformiserOfSubfield X.F.toSubfield w t ∧ IsUniformiserOfSubfield (ConstantFieldCompositum₄ p X) w t) ∧ (∀ w', w'.comap (algebraMap X.F (HE.Cl K)) = w.comap (algebraMap X.F (HE.Cl K)) → ∃ g ∈ X.G, HE.act g w = w') ∧
  ∃ T : Finset (ValuationSubring (HE.Cl K)), ∀ w', w'.comap (algebraMap X.F (HE.Cl K)) = w.comap (algebraMap X.F (HE.Cl K)) →
    ∃ v ∈ T, ∃ g ∈ HE.barPart (K := K) p X.G, HE.act g v = w'

def CoversAndCorrespondences : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → (∀ U : Subgroup (HE.GK K), IsOpen (U : Set (HE.GK K)) → U ≤ X.G → ∃ Z : Cv K, Z.G = U ∧
    FiniteDimensional K Z.F ∧ X.F ≤ Z.F ∧ (X.S.Finite → Z.S.Finite) ∧ ∀ w, Gd Z.F Z.S w ↔ Gd X.F X.S w) ∧
  (∀ Z : Cv K, X.F ≤ Z.F → FiniteDimensional K Z.F → (∀ w, Gd Z.F Z.S w → Gd X.F X.S w) → GeometricProLKernelSet p l Z ⊆ GeometricProLKernelSet p l X) ∧ GeometricProLKernelSet p l X ⊆ HE.barPart (K := K) p X.G ∧
  (∀ (c : HE.Cl K) (n : ℕ), ¬ p ∣ n → (c ^ n ∈ X.F → (∀ g ∈ X.G, g c = c) → c ∈ X.F) ∧ (c ^ n ∈ ConstantFieldCompositum₄ p X → (∀ g ∈ HE.barPart (K := K) p X.G, g c = c) → c ∈ ConstantFieldCompositum₄ p X)) ∧
  ∀ (Y : Cv K) C, Cor p l X Y C → (∀ g ∈ GeometricProLKernelSet p l X, (g, (1 : HE.GK K)) ∈ C) ∧ (∀ U : Subgroup (HE.GK K), IsOpen (U : Set (HE.GK K)) → IsOpen {g | ∃ g' ∈ U, (g, g') ∈ C}) ∧
    ∀ Z Y' : Cv K, FiniteDimensional K Z.F → X.F ≤ Z.F → (∀ w, Gd Z.F Z.S w → Gd X.F X.S w) → GeometricProLKernelSet p l Y' = GeometricProLKernelSet p l Y → (∀ q ∈ C, q.1 ∈ Z.G → q.2 ∈ Y'.G) →
      Cor p l Z Y' (C ⊓ Z.G.prod ⊤)

def EtQ : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (F : IntermediateField K (HE.Cl K)) (y : HE.Cl K) (a : ℕ), FiniteDimensional K F → 1 ≤ a → IsPBasis₂ p F.toSubfield y →
  IsPBasis₂ p (SubfieldWithFiniteConstants p (F : Set (HE.Cl K)) a) y ∧ ∀ w, w ≠ ⊤ → IsIntegralPBasis p F.toSubfield y w → IsIntegralPBasis p (SubfieldWithFiniteConstants p (F : Set (HE.Cl K)) a) y w ∧
    ∀ y₀ : HE.Cl K, y₀ ^ p ^ a = y₀ → w.valuation (y - y₀) < 1 → IsUniformiserOfSubfield (SubfieldWithFiniteConstants p (F : Set (HE.Cl K)) a) w (y - y₀)

def OrdinaryCriterionOnMatrix : Prop := ForallWittFrameAtPlace fun p _ K _ _ E a F _ A ι w => ∀ (H : Subgroup (HE.GK K)) F₁ (Φ : A.M) (τ δ : H → RamifiedWittVector p E (kF (K := K) p)) (g : H) (n : ℕ), F₁ ≤ F → A.π ∣ Φ.det →
  HasTracesAndDeterminantsAt p E a ι F₁ Φ w τ δ → g.1 ∈ F.fixingSubgroup → HE.Fr p g.1 w (a * n) → ((∃ i j, ∃ r ∈ DigitsInValuationSubring p E ι w, (Φ * Φ.map A.φ) i j * r = 1) ↔ ¬ pw p E _ ∣ τ g)

def ConclusionPassesToCovers : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ E a (X Z : Cv K) s (t d t' d' : Fin s → HE.GK K → EllAdicAlgClosure l) (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) Fd em, X.F ≤ Z.F →
  (∀ w, Gd Z.F Z.S w → Gd X.F X.S w) → (∀ i, ∀ g ∈ Z.G, t' i g = t i g ∧ d' i g = d i g) → OutM p l E a X.F X.S (fun i g => t i g.1) (fun i g => d i g.1) 𝒪 r₀ Fd em →
  OutM p l E a Z.F Z.S (fun i g => t' i g.1) (fun i g => d' i g.1) 𝒪 r₀ Fd em

def PlacesReductionOne : Prop := W1 → W2 → PlacesBasicProperties → OrdinaryCriterionOnMatrix

def PlacesReductionOne₂ : Prop := DecompositionGroupBasics → FrobeniusElementsExist₃ → GeometricFunctionFieldTowerExists → PlacesBasicProperties

def H9 : Prop := ∀ (K : Type) [Field K] (F : IntermediateField K (HE.Cl K)) (c : HE.GK K → HE.Cl K) (U : Subgroup (HE.GK K)), IsOpen (U : Set (HE.GK K)) →
  (∀ g ∈ F.fixingSubgroup, (g ∈ U → c g = 1) ∧ ∀ h ∈ F.fixingSubgroup, c (g * h) = c g * g (c h)) → ∃ ψ : HE.Cl K, ψ ≠ 0 ∧ ∀ g ∈ F.fixingSubgroup, g ψ = c g * ψ

def UnramifiedRootLemma : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (F : IntermediateField K (HE.Cl K)) w (ψ : HE.Cl K) (m : ℕ), FiniteDimensional K F → w ≠ ⊤ → ¬ p ∣ m → ψ ^ m ∈ F →
  (∀ i ∈ F.fixingSubgroup, HE.InertAt i w → i ψ = ψ) → ∃ z ∈ F, w.valuation ψ = w.valuation z

def PlacesReductionTwo : Prop := DecompositionGroupBasics → InertiaTransitiveOnRadicals → UnramifiedRootLemma

def KummerClassOfUnitReduction : Prop := SUnitBasisAndClassGroupBound → CoversAndCorrespondences → H9 → UnramifiedRootLemma → KummerClassOfUnit₂

def KummerElementOfBinomialDegrees : Prop := BinomialPolynomialDegrees → TripodFamilyFiniteFieldLemma → FrobeniusElementsExist₃ → CharacterExponentPairLemma → TripodSystemKummerElement

def PlacesReductionTwo₂ : Prop := CharactersGeometricallyFinite → FrobeniusElementsExist₃ → MoreConstantsStatement → PlacesBasicProperties → CoversAndCorrespondences → R3

def PlacesReductionThree : Prop := KummerCharacterDataExists₂ → Tm → DecompositionGroupBasics → InertiaQuasiUnipotent

def NonOrdinaryPlacesReduction : Prop := U0 → UnitRootLineUnique → OrdinaryTriangularFormExists → W1 → W2 → W3 → W4 → WittFrameOverPerfectField → WittFrameIntegralLift → ExistsLocalCoordinate → DecompositionGroupBasics → MoreConstantsStatement → PlacesBasicProperties → EtQ → OrdinaryCriterionOnMatrix → FiniteConstantFieldStatement

def PlacesOfPBasisValuationBound : Prop := PBasisDiscreteValuationBound → OrderSumZeroInequality → DivisorsDetectExponents → FiniteSetOfPlacesExists → K4

def PlacesReductionFour : Prop := KummerCharacterDataExists₂ → DecompositionGroupBasics → InertiaTransitiveOnRadicals → TameLocalGroupStructure → Tm

def ReductionFromAuxiliaryLemmas : Prop := GeometricFunctionFieldTowerExists → TripodProfiniteGroupLemma → KummerCharacterDataExists₂ → H9 → UnramifiedRootLemma → TripodMagnusFiltration

def InvariantClassDescent : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (X : Cv K) (a m : ℕ) (α : HE.Cl K), X.IsAdmissibleCurve p a → Nat.Coprime m (p * (p ^ a - 1)) → α ≠ 0 →
  (α ^ m ∈ ConstantFieldCompositum₄ p X → (∀ γ ∈ X.G, γ α / α ∈ ConstantFieldCompositum₄ p X) → ∃ w ∈ ConstantFieldCompositum₄ p X, w ≠ 0 ∧ (α / w) ^ m ∈ X.F) ∧ (α ∈ ConstantFieldCompositum₄ p X → α ^ m ∈ X.F → ∃ z ∈ X.F, α ^ m = z ^ m)

def PlacesReductionSix : Prop := Br → MoreConstantsStatement → CoversAndCorrespondences → InvariantClassDescent

def SecondChainedImplication : Prop := R1 → CorrespondenceConstructions → CoversAndCorrespondences → MoreConstantsStatement → KummerElementPairStatement → CharacterExponentPairLemma → SUnitBasisAndClassGroupBound → InvariantClassDescent → UnramifiedRootLemma → UniformFiniteSetInvariance → P2



end AffineCurveCorrespondences
end G
end PadicSections
