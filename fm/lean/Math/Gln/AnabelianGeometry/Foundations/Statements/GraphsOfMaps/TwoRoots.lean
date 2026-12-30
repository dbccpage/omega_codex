import Gln.AnabelianGeometry.Foundations.Statements.GraphsOfMaps.TwoPointDivisor
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.SingleLevel
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Cusps.UnramifiedCocycles
import Gln.AnabelianGeometry.Foundations.Statements.Places.Basic

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def WeightedCharacterStatement : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) (F : HE.GK K) (n m : ℕ) (e : HE.GK K → ℤ_[l]), FiniteDimensional K X.F → F ∈ X.G → HasFrobeniusDegree₃ p F n →
  1 ≤ n → 2 ≤ m → ContinuousOn e (GeometricGaloisSubgroup₃ p X) →
  (∀ g ∈ GeometricGaloisSubgroup₃ p X, (∀ h ∈ GeometricGaloisSubgroup₃ p X, e (g * h) = e g + e h) ∧ e (F * g * F⁻¹) = ((p : ℤ_[l]) ^ n) ^ m * e g) → ∀ g ∈ GeometricGaloisSubgroup₃ p X, e g = 0
def IsTowerLayer₃ {K : Type} [Field K] (p l : ℕ) (Y Y' : Cv K) (a' : ℕ) : Prop := Y'.IsAdmissibleCurve p a' ∧ Y.F ≤ Y'.F ∧
  (∀ w : ValuationSubring (HE.Cl K), Gd Y'.F Y'.S w ↔ Gd Y.F Y.S w) ∧ GeometricProLKernelSet p l Y' = GeometricProLKernelSet p l Y
def DCv : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a a₀ : ℕ) (T : Finset (HE.Cl K)), Y.IsAdmissibleCurve p a → 1 ≤ a₀ → (∀ t ∈ T, ∀ g ∈ GeometricProLKernelSet p l Y, g t = t) →
  ∃ (Y' : Cv K) (a' : ℕ), a₀ ∣ a' ∧ IsTowerLayer₃ p l Y Y' a' ∧ Y'.F.toSubfield = SubfieldWithFiniteConstants p ((Y.F : Set (HE.Cl K)) ∪ T) a'
def DFr : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (H : Subgroup (HE.GK K)), FiniteDimensional K Y.F → IsClosed (H : Set (HE.GK K)) → GeometricProLKernelSet p l Y ⊆ H →
  GeometricGaloisSubgroup₃ p Y ≤ H ∨ ∃ φ : HE.Cl K, φ ^ l ∈ ConstantFieldCompositum₄ p Y ∧ (∀ g ∈ H, g ∈ GeometricGaloisSubgroup₃ p Y → g φ = φ) ∧ ∃ g ∈ GeometricGaloisSubgroup₃ p Y, g φ ≠ φ
def ActsTriangularlyOnTwoRoots {K : Type} [Field K] (l : ℕ) (r : HE.Cl K) (g₁ g₂ : HE.GK K) : Prop :=
  ∀ φ ψ : HE.Cl K, φ ^ l = r → ψ ^ l = 1 - r → g₁ φ ≠ φ ∧ g₂ φ = φ ∧ g₂ ψ ≠ ψ
def TripodClosedSubgroupCriterion : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a : ℕ) (y : HE.Cl K) (H : Subgroup (HE.GK K)), Y.IsAdmissibleCurve p a → IsTripodCoordinate p Y a y →
  IsClosed (H : Set (HE.GK K)) → GeometricProLKernelSet p l Y ⊆ H → ∀ g₁ ∈ H ⊓ GeometricGaloisSubgroup₃ p Y, ∀ g₂ ∈ H ⊓ GeometricGaloisSubgroup₃ p Y, ActsTriangularlyOnTwoRoots l y g₁ g₂ → GeometricGaloisSubgroup₃ p Y ≤ H
def OneKummerStep : Prop := H0 fun p l _ _ K _ _ X Y C _ => ∀ (X' Y' : Cv K) (a' : ℕ) (φ : HE.Cl K) (d' : ℤ_[l]), IsTowerLayer₃ p l Y Y' a' → FiniteDimensional K X'.F →
  X.F ≤ X'.F → ConstantFieldCompositum₄ p X' = ConstantFieldCompositum₄ p X → IsGraphOfMapOverConstants p l X' Y' (C ⊓ X'.G.prod ⊤) → φ ^ l ∈ ConstantFieldCompositum₄ p Y → φ ∉ ConstantFieldCompositum₄ p Y →
  ConstantFieldCompositum₄ p Y' = Subfield.closure ((ConstantFieldCompositum₄ p Y : Set (HE.Cl K)) ∪ {φ}) → HasDegreeAtAllCusps p l X' Y' (C ⊓ X'.G.prod ⊤) d' → HasDegreeAtAllCusps p l X Y C (l * d')
def DRt : Prop := H0 fun p l _ _ K _ _ X Y C a => ∀ (y : HE.Cl K) (m : ℕ), IsTripodCoordinate p Y a y → Two p l X Y C m → ∃ (r : HE.Cl K) (Y' : Cv K) (a' : ℕ),
  IsTowerLayer₃ p l Y Y' a' ∧ Y'.F.toSubfield = SubfieldWithFiniteConstants p {r} a' ∧ IsGeometricUnitOnCurve p Y' r ∧ IsGeometricUnitOnCurve p Y' (1 - r) ∧ ∃ q₁ ∈ C, ∃ q₂ ∈ C, q₁.2 ∈ GeometricGaloisSubgroup₃ p Y' ∧ q₂.2 ∈ GeometricGaloisSubgroup₃ p Y' ∧ ActsTriangularlyOnTwoRoots l r q₁.2 q₂.2
def GraphTwoRootsProperty : Prop := H0 fun p l _ _ K _ _ X Y C a => ∀ (r : HE.Cl K) (d : ℤ_[l]), Y.F.toSubfield = SubfieldWithFiniteConstants p {r} a → IsGeometricUnitOnCurve p Y r → IsGeometricUnitOnCurve p Y (1 - r) →
  EndC p l X C r → HasDegreeAtAllCusps p l X Y C d → d ≠ 0
def DEa : Prop := H0 fun p l _ _ _ _ _ X Y C a => ∀ y, IsTripodCoordinate p Y a y → Ope C → EndC p l X C y
def DTw : Prop := H0 fun p l _ _ _ _ _ X Y C a => ∀ y (m : ℕ), IsTripodCoordinate p Y a y → Two p l X Y C m → Ope C
def TwoRootsFirstWeightReduction : Prop := MoreConstantsStatement → KummerCharacterDataExists₂ → UnramifiedCocycleBoundedOrder → FrobeniusWeightsStatement → WeightTwoUnramifiedVanishing
def TwoRootsSecondWeightReduction : Prop := MoreConstantsStatement → KummerCharacterDataExists₂ → Tm → WeightTwoUnramifiedVanishing → WeightedCharacterStatement
def GraphCoverReduction : Prop := CorrespondenceConstructions → CoversAndCorrespondences → CoversByFinitelyManyElements → DCv
def DFrOf : Prop := Br → DKu → DFr
def TwoRootsFirstReduction : Prop := KummerCharacterDataExists₂ → Tm → DFr → TripodClosedSubgroupCriterion
def TwoRootsSecondReduction : Prop := KummerCharacterDataExists₂ → Tm → DUn → DCj → CuspExponentStatement → OneKummerStep
def DOpOf2 : Prop := MoreConstantsStatement → DCv → DFr → DDe → OneKummerStep → DOp
def TwoRootsThirdReduction : Prop := KummerCharacterDataExists₂ → Tm → TaK → DCv → CuspExponentStatement → DRt
def GraphTwoRootsPropertyReduction : Prop := KummerCharacterDataExists₂ → Tm → DivisorsDetectExponents → CuspExponentStatement → GraphTwoRootsProperty
def TwoRootsFourthReduction : Prop := MoreConstantsStatement → EndAll → DEa
def DTwOf : Prop := MoreConstantsStatement → DLf → DRt → TripodClosedSubgroupCriterion → DEa → DDe → GraphTwoRootsProperty → DOp → DTw
def GraphCuspReductionOfWeights : Prop := Br → TripodTopologicalGroupLemma → KummerCharacterDataExists₂ → Tm → TripodMagnusFiltration → CuspExponentStatement → WeightTwoUnramifiedVanishing → WeightedCharacterStatement → DCu
def GraphDichotomyForTriplesOfTwoRoots : Prop := DTw → DEa → DCu → GraphDichotomyForTriples

end AffineCurveCorrespondences
end G
end PadicSections
