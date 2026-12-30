import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceDegrees
import Gln.AnabelianGeometry.Foundations.Statements.Places.Basic
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusElements.ConstantFrobeniusStatement

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def RamanujanSumFormula : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] (M f x : ℕ) (ζ : O), 1 ≤ M → IsPrimitiveRoot ζ M → f ∣ M →
  ∑ d ∈ M.divisors, (ArithmeticFunction.moebius (M / d) : O) * (if Nat.gcd d f ∣ x then (Nat.gcd d f : O) else 0) =
    if f = M then ∑ j ∈ (Finset.range M).filter (Nat.Coprime · M), ζ ^ (j * x) else 0
def FrobeniusDegreesAtPlace : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (F : IntermediateField K (HE.Cl K)) (w : ValuationSubring (HE.Cl K)), FiniteDimensional K F → w ≠ ⊤ → ∃ N : ℕ, 1 ≤ N ∧
  Nat.card (IsLocalRing.ResidueField (w.comap (algebraMap F (HE.Cl K)))) = p ^ N ∧ ∀ n, 1 ≤ n → ((∃ g ∈ F.fixingSubgroup, HE.Fr p g w n) ↔ N ∣ n)
def PlaceInCyclicCover : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (F C : IntermediateField K (HE.Cl K)) (hle : F ≤ C) (a d f x n : ℕ) dF dC (ψ : F.fixingSubgroup →* Multiplicative (ZMod d))
  (v : {v : ValuationSubring F // v ≠ ⊤}) (w : ValuationSubring (HE.Cl K)) (g : F.fixingSubgroup), 1 ≤ a → 1 ≤ d → 1 ≤ n → HasConstantsAndPlaceDegrees p a F dF → HasConstantsAndPlaceDegrees p a C dC → Function.Surjective ψ →
  (∀ h : F.fixingSubgroup, ψ h = 1 ↔ h.1 ∈ C.fixingSubgroup) → w.comap (algebraMap F (HE.Cl K)) = v.1 → HE.Fr p g.1 w (a * dF v) → ψ g = Multiplicative.ofAdd (x : ZMod d) →
  f ∣ d → (∀ m : ℕ, (∃ i : F.fixingSubgroup, HE.InertAt i.1 w ∧ ψ i = Multiplicative.ofAdd (m : ZMod d)) ↔ f ∣ m) →
  ∑ᶠ u ∈ {u | dC u ∣ n ∧ u.1.comap (IntermediateField.inclusion hle).toRingHom = v.1}, dC u = if dF v ∣ n ∧ f ∣ x * (n / dF v) then dF v * f else 0
def PlaceInCyclicCoverReduction : Prop := PlacesBasicProperties → FrobeniusDegreesAtPlace → PlaceInCyclicCover
def RamanujanSumReductionTwo : Prop := PlacesBasicProperties → CoversAndCorrespondences → FrC → ZetaPolynomialExists → RamanujanSumFormula → FrobeniusDegreesAtPlace → PlaceInCyclicCover → PointCountsOnSubcovers

end AffineCurveCorrespondences
end G
end PadicSections
