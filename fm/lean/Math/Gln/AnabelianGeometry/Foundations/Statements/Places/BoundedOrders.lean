import Gln.AnabelianGeometry.Foundations.Statements.Places.Basic
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.Statement
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.SingleLevel
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.OrderAtPlace

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots CharacterSumRootsModLevel EulerProductAndPowerSums KummerReductionSourceData

def OrdersOfDifferencesBounded : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → ∀ g ∈ ConstantFieldCompositum₄ p X, g ∉ HE.kSet (K := K) p → ∃ D : ℕ,
  ∀ c ∈ HE.kSet (K := K) p, ∃ (w : ValuationSubring (HE.Cl K)) (n : ℕ), w ≠ ⊤ ∧ 1 ≤ n ∧ n ≤ D ∧ Og p X w (g - c) (n : ℤ)

def TorsionZerosReduction : Prop := PlacesBasicProperties → OrdersOfDifferencesBounded

def KiU : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ ζ cy χ, Kx (K := K) p l ζ cy χ → ∀ (U : Set (HE.GK K)) (z : HE.Cl K), IsOpen U → z ∉ HE.kSet (K := K) p →
  ∃ e₀ : ℕ, ∀ (e : ℕ) (n : kF (K := K) p →₀ ℤ_[l]), (∀ g ∈ U, HasFrobeniusDegree₃ p g 0 → g z = z →
    (l : ℤ_[l]) ^ (e + e₀) ∣ n.sum fun c κ => κ * χ (z - (c : HE.Cl K)) g) → ∀ c, (l : ℤ_[l]) ^ e ∣ n c

def BoundedOrdersOfTorsionZeros : Prop := KummerCharacterDataExists₂ → Tm → CoversAndCorrespondences → OrdersOfDifferencesBounded → KiU

def BoundedOrdersFinalReduction : Prop := KummerCharacterDataExists₂ → CoversAndCorrespondences → KiU → E2b → E2c

end AffineCurveCorrespondences
end G
end PadicSections

end
