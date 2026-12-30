import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.PowerSums
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius
import Gln.AnabelianGeometry.Foundations.Statements.Cusps.Coinvariants
import Gln.AnabelianGeometry.Foundations.Statements.Places.Basic

namespace PadicSections
namespace G
namespace TripodCharacterSums

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums AffineCurveCorrespondences

noncomputable section

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
def IsCharacterSumRepresentation (Y : Cv K) (y : HE.Cl K) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (N : ℕ) (c : Fin 3 → ℕ) (ρ : Y.G →* G2 l) : Prop := Rp p l Y ρ ∧ ∀ w (g : Y.G) (n : ℕ) (y₀ : kF (K := K) p),
  Gd Y.F Y.S w → HE.Fr p g.1 w n → w.valuation (y - (y₀ : HE.Cl K)) < 1 → (ρ g).val.trace = Tq p l θ N c n y₀
def TraceSquaredDivDet (B : G2 l) : EllAdicAlgClosure l := B.val.trace ^ 2 / B.val.det
def IsGeometricallyIrreducibleRep (X : Cv K) (V : X.G →* G2 l) : Prop := ∀ v : Fin 2 → EllAdicAlgClosure l, v ≠ 0 → ∃ g : X.G, g.1 ∈ HE.barPart (K := K) p ⊤ ∧ ∀ x : EllAdicAlgClosure l, (V g).val.mulVec v ≠ x • v
def CharacterSumRepresentationExists : Prop := ForallCharacterLevelData fun p l _ _ K _ _ θ N a => ∀ (Y : Cv K) y c, Y.IsAdmissibleCurve p a → IsNonconstantExceptionalUnit p Y y → IsChosenExponentTriple p N c → ¬ l ∣ c 1 → ∃ ρ, IsCharacterSumRepresentation p l Y y θ N c ρ
def ForallCharacterSumRepresentation (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (_ : kF (K := K) p →*₀ EllAdicAlgClosure l) (_ _ : ℕ) (_ : Fin 3 → ℕ) (Y : Cv K) (_ : HE.Cl K) (_ : Y.G →* G2 l), Prop) : Prop :=
  ForallCharacterLevelData fun p l _ _ K _ _ θ N a => ∀ (c : Fin 3 → ℕ) (Y : Cv K) (y : HE.Cl K) (ρ : Y.G →* G2 l), IsChosenExponentTriple p N c → Y.IsAdmissibleCurve p a → IsTripodCoordinate p Y a y → IsCharacterSumRepresentation p l Y y θ N c ρ → P p l K θ N a c Y y ρ
def ConstantExtensionHigherLevel : Prop := ForallCharacterSumRepresentation fun p l _ _ K _ _ θ N a c Y y ρ => ∀ e a₀ : ℕ, 1 ≤ a₀ → ∃ (Y' : Cv K) (j : ℕ) (h : Y'.G ≤ Y.G), 1 ≤ j ∧ a₀ ∣ j ∧ N * l ^ e ∣ p ^ (a * j) - 1 ∧ IsConstantFieldExtension₃ p Y (a * j) Y' ∧ GeometricGaloisSubgroup₃ p Y' = GeometricGaloisSubgroup₃ p Y ∧
  IsTripodCoordinate p Y' (a * j) y ∧ IsChosenExponentTriple p (N * l ^ e) (fun i => l ^ e * c i) ∧ IsCharacterSumRepresentation p l Y' y θ (N * l ^ e) (fun i => l ^ e * c i) (ρ.comp (Subgroup.inclusion h))
def PlacesOfProjectiveLine : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a n : ℕ) y dg g (f : Y.G → EllAdicAlgClosure l) (φ : kF (K := K) p → EllAdicAlgClosure l), Y.IsAdmissibleCurve p a → IsTripodCoordinate p Y a y → AreDegreesAndFrobeniusElements p Y a dg g → 1 ≤ n →
  (∀ z ∈ TripodPointsAtLevel (K := K) p (a * n), φ (z ^ p ^ a) = φ z) → (∀ w (h : Y.G) (y₀ : kF (K := K) p), Gd Y.F Y.S w → HE.Fr p h.1 w (a * n) → w.valuation (y - (y₀ : HE.Cl K)) < 1 → f h = φ y₀) →
  ∑ᶠ v ∈ {v : Y.I | dg v ∣ n}, (dg v : EllAdicAlgClosure l) * f (g v ^ (n / dg v)) = ∑ᶠ z ∈ TripodPointsAtLevel (K := K) p (a * n), φ z
def StableLineAtCuspValue : Prop := ForallCharacterSumRepresentation fun p l _ _ K _ _ θ N a c Y y ρ => ∀ (u v : ℕ) (s : HE.Cl K) w (g : Y.G) (r : Fin 2 → EllAdicAlgClosure l) (x x₁ x₂ : EllAdicAlgClosure l), s ^ N = y ^ u * (1 - y) ^ v → ¬ Gd Y.F Y.S w → HE.Fr p g.1 w a →
  g.1 s = s → r ≠ 0 → (∀ (i : Y.G) (ζ : kF (K := K) p), HE.InertAt i.1 w → i.1 s = ζ * s → θ ζ • Matrix.vecMul r (ρ i).val = r) → Matrix.vecMul r (ρ g).val = x • r →
  AreRootsOfTwistedJacobiSums p l θ N c a u v x₁ x₂ → x = x₁ ∨ x = x₂ ∨ (ρ g).val.charpoly.IsRoot (x / (p : EllAdicAlgClosure l) ^ a)
def DeterminantPureOfWeightTwo : Prop := ForallCharacterSumRepresentation fun p l _ _ _ _ _ _ _ _ _ Y _ ρ => ∀ (g : Y.G) (n : ℕ), HasFrobeniusDegree₃ p g.1 n → IsPureOfWeight₄ p l n 2 (ρ g).val.det
def InertiaPowerActsTrivially : Prop := ForallCharacterSumRepresentation fun _ l _ _ _ _ _ _ _ _ _ Y _ ρ => ∃ e : ℕ, ∀ w (i : Y.G), HE.InertAt i.1 w → ρ (i ^ l ^ e) = 1
def TraceSquaredDivDetIntegralAtZero : Prop := ForallCharacterSumRepresentation fun p l _ _ _ _ _ _ _ _ _ Y y ρ => ∀ w (g : Y.G) n, w.valuation y < 1 → HE.Fr p g.1 w n → IsIntegral ℤ (TraceSquaredDivDet l (ρ g))
def FrobeniusEigenvaluesAtPoint : Prop := ForallCharacterSumRepresentation fun p l _ _ _ _ _ _ N _ _ Y _ ρ => ∀ w (g : Y.G) n, Gd Y.F Y.S w → HE.Fr p g.1 w n → (∀ x, (ρ g).val.charpoly.IsRoot x → IsPureOfWeight₄ p l n 1 x) ∧
  TraceSquaredDivDet l (ρ g) ∈ Subfield.closure {z : EllAdicAlgClosure l | z ^ N = 1} ∧ ∃ k : ℕ, IsIntegral ℤ ((p : EllAdicAlgClosure l) ^ k * TraceSquaredDivDet l (ρ g))
def TripodCharacters : Prop := ForallCharacterLevelData fun p l _ _ K _ _ θ N a => ∀ (Y : Cv K) y (χ : Y.G →* (EllAdicAlgClosure l)ˣ), Y.IsAdmissibleCurve p a → IsTripodCoordinate p Y a y → Continuous (fun g => (χ g : EllAdicAlgClosure l)) → (∀ g : Y.G, g.1 ∈ GeometricProLKernelSet p l Y → χ g = 1) →
  (∀ g : Y.G, g.1 ∈ GeometricGaloisSubgroup₃ p Y → χ g ^ N = 1) → ∃ (u v : ℕ) (x : EllAdicAlgClosure l), ((N ∣ u ∧ N ∣ v) → ∀ g : Y.G, g.1 ∈ GeometricGaloisSubgroup₃ p Y → χ g = 1) ∧ (∀ k, (∀ g : Y.G, g.1 ∈ GeometricGaloisSubgroup₃ p Y → χ g ^ k = 1) → N ∣ k * u ∧ N ∣ k * v) ∧
    ∀ w (g : Y.G) (n : ℕ) (y₀ : kF (K := K) p), Gd Y.F Y.S w → HE.Fr p g.1 w (a * n) → w.valuation (y - (y₀ : HE.Cl K)) < 1 → (χ g : EllAdicAlgClosure l) = x ^ n * PowerResidueCharacter p l θ N (a * n) (y₀ ^ u * (1 - y₀) ^ v)
def CharacterSumRepIrreducible : Prop := ForallCharacterSumRepresentation fun p l _ _ _ _ _ _ _ _ _ Y _ ρ => IsGeometricallyIrreducibleRep p l Y ρ
def InducedOfFinitelyManyValues : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (ρ : Y.G →* G2 l), FiniteDimensional K Y.F → Rp p l Y ρ → IsGeometricallyIrreducibleRep p l Y ρ → (Set.range fun g => TraceSquaredDivDet l (ρ g)).Finite → l = 2 ∧
  ∃ (U : Subgroup (HE.GK K)) (h : U ≤ Y.G) (η : U →* (EllAdicAlgClosure l)ˣ), IsOpen (U : Set (HE.GK K)) ∧ GeometricGaloisSubgroup₃ p Y ≤ U ∧ IsOpen (η.ker : Set U) ∧ (∃ g : U, g.1 ∈ GeometricGaloisSubgroup₃ p Y ∧ η g ≠ 1) ∧
    ∀ g : U, η g ^ 2 = 1 ∧ (g.1 ∈ GeometricProLKernelSet p l Y → η g = 1) ∧ (η g ≠ 1 → (ρ ⟨g.1, h g.2⟩).val.trace = 0)
def FrobeniusValuesInfinitude : Prop := ForallCharacterSumRepresentation fun p l _ _ _ _ _ _ _ _ _ Y _ ρ => ¬ {x | ∃ w n, ∃ g : Y.G, Gd Y.F Y.S w ∧ HE.Fr p g.1 w n ∧ x = TraceSquaredDivDet l (ρ g)}.Finite
def StableLineAtCuspReduction : Prop := CuspCoinvariantsGiveZero → PlacesOfProjectiveLine → StableLineAtCuspValue
def DeterminantWeightReduction : Prop := CharactersGeometricallyFinite → M4 → DeterminantPureOfWeightTwo
def FiniteValuesReductionOne : Prop := InertiaQuasiUnipotent → ComplexEmbeddingAndConjugates → M1 → ConstantExtensionHigherLevel → StableLineAtCuspValue → DeterminantPureOfWeightTwo → InertiaPowerActsTrivially
def FiniteValuesReductionTwo : Prop := ComplexEmbeddingAndConjugates → M1 → M2 → ConstantExtensionHigherLevel → StableLineAtCuspValue → DeterminantPureOfWeightTwo → InertiaPowerActsTrivially → TraceSquaredDivDetIntegralAtZero
def FiniteValuesReductionThree : Prop := M4 → WeilBoundTraceSums → PowerSumsDetermineMultiset₄ → FrobeniusEigenvaluesAtPoint
def FiniteValuesReductionFour : Prop := CharactersGeometricallyFinite → ComplexEmbeddingAndConjugates → GaussSumsExist → HasseDavenportLifting₂ → M1 → PowerSumsDetermineMultiset₄ → ConstantExtensionHigherLevel → TripodCharacters → FrobeniusEigenvaluesAtPoint → CharacterSumRepIrreducible
def FiniteValuesReductionFive : Prop := ComplexEmbeddingAndConjugates → M1 → PowerSumsDetermineMultiset₄ → ConstantExtensionHigherLevel → TripodCharacters → CharacterSumRepIrreducible → InducedOfFinitelyManyValues → FrobeniusValuesInfinitude

end

end TripodCharacterSums
end G
end PadicSections
