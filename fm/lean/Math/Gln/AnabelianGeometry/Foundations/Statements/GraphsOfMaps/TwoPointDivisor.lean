import Gln.AnabelianGeometry.Foundations.Statements.GraphsOfMaps.Basic
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.AbelianStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Cusps.ThreeCusps
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Cusps.UnitOffTwoPlaces

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def DUn : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (X : Cv K) (v v' : ValuationSubring (HE.Cl K)), FiniteDimensional K X.F → v ≠ ⊤ → v' ≠ ⊤ → ¬ Same p X v v' →
  ∃ f ∈ ConstantFieldCompositum₄ p X, ∃ m : ℕ, f ≠ 0 ∧ 1 ≤ m ∧ Og p X v f (m : ℤ) ∧ Og p X v' f (-(m : ℤ)) ∧
    ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ¬ Same p X w v → ¬ Same p X w v' → w.valuation f = 1
def DCj : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (X : Cv K) (w w' : ValuationSubring (HE.Cl K)), Same p X w w' → ∃ g ∈ GeometricGaloisSubgroup₃ p X, HE.act g w = w'
def DKu : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) (e : ℕ) (ψ : HE.GK K → HE.Cl K), FiniteDimensional K X.F →
  (∀ g ∈ GeometricGaloisSubgroup₃ p X, ψ g ^ l ^ e = 1 ∧ ∀ h ∈ GeometricGaloisSubgroup₃ p X, ψ (g * h) = ψ g * ψ h) →
  (∃ U : Subgroup (HE.GK K), IsOpen (U : Set (HE.GK K)) ∧ ∀ g ∈ U, g ∈ GeometricGaloisSubgroup₃ p X → ψ g = 1) →
    ∃ φ : HE.Cl K, φ ≠ 0 ∧ φ ^ l ^ e ∈ ConstantFieldCompositum₄ p X ∧ ∀ g ∈ GeometricGaloisSubgroup₃ p X, g φ = ψ g * φ
def TwoPointDivisorUnitReduction : Prop := MoreConstantsStatement → DivisorsDetectExponents → ExistsUnitOffTwoPlaces → DUn
def CuspExponentOfCuspInertia : Prop := Br → MoreConstantsStatement → KummerCharacterDataExists₂ → Tm → CuspRamifiedFiniteCharacter → TaU → CuspInertiaMeetDecomposition → DUn → DCj → CuspExponentStatement
def TwoPointDivisorFirstReduction : Prop := KummerCharacterDataExists₂ → Tm → DivisorsDetectExponents → FiniteSetOfPlacesExists → DUn → DCj → DKu → CuspExponentStatement → DDe
def TwoPointDivisorSecondReduction : Prop := Br → KummerCharacterDataExists₂ → Tm → DUn → DCj → CuspExponentStatement → DDc
def DStOf2 : Prop := Br → MoreConstantsStatement → KummerCharacterDataExists₂ → Tm → DUn → DCj → CuspExponentStatement → DLf → DSt

end AffineCurveCorrespondences
end G
end PadicSections
