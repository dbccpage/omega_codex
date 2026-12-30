import Gln.AnabelianGeometry.Foundations.Statements.Places.BoundedOrders
import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.SingleClosure

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots CharacterSumRootsModLevel EulerProductAndPowerSums KummerReductionSourceData

def ConditionalTorsionZerosReduction : Prop := Br → PlacesBasicProperties → OrdersOfDifferencesBounded

def KummerCharacterOnOpenSubgroup : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ ζ cy χ, Kx (K := K) p l ζ cy χ → ∀ (U : Subgroup (HE.GK K)) (z : HE.Cl K), IsOpen (U : Set (HE.GK K)) →
  z ∉ HE.kSet (K := K) p → ∃ e₀ : ℕ, ∀ (e : ℕ) (n : kF (K := K) p →₀ ℤ_[l]), (∀ g ∈ U, HasFrobeniusDegree₃ p g 0 → g z = z →
    (l : ℤ_[l]) ^ (e + e₀) ∣ n.sum fun c κ => κ * χ (z - (c : HE.Cl K)) g) → ∀ c, (l : ℤ_[l]) ^ e ∣ n c

def KummerOpenSubgroupOfTorsionZeros : Prop := KummerCharacterDataExists₂ → Tm → CoversAndCorrespondences → OrdersOfDifferencesBounded → KummerCharacterOnOpenSubgroup

def ReductionOfKummerOpenSubgroup : Prop := KummerCharacterDataExists₂ → CoversAndCorrespondences → KummerCharacterOnOpenSubgroup → E2b → E2c

end AffineCurveCorrespondences
end G
end PadicSections

end
