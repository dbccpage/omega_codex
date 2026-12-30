import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Main
import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Determinant
import Gln.AnabelianGeometry.Foundations.Algebra.PadicExponents.CompatibleSystems
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.SingleLevel
import Gln.AnabelianGeometry.Foundations.GroupTheory.SL2.Action
import Gln.AnabelianGeometry.Foundations.Statements.Tripod.SmallImage
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.Statement
import Gln.AnabelianGeometry.Foundations.Curves.AffineCurves.Defs

namespace PadicSections
namespace G
namespace LineMinusPoints

open AffineCurveCorrespondences

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
def TwF (Y : Cv K) (n : ℕ) (w₀ w₁ : ValuationSubring (HE.Cl K)) (g₀ g₁ : HE.GK K) : Prop := Gd Y.F Y.S w₀ ∧ Gd Y.F Y.S w₁ ∧ g₀ ∈ Y.G ∧ HE.Fr p g₀ w₀ n ∧ HE.Fr p g₁ w₁ n ∧ g₀⁻¹ * g₁ ∈ GeometricProLKernelSet p l Y
def HasConstantValueAt (w : ValuationSubring (HE.Cl K)) (y y₀ : HE.Cl K) : Prop := y₀ ∈ HE.kSet (K := K) p ∧ w.valuation (y - y₀) < 1
def IsBinomialProductRoot (x : HE.Cl K) : Prop := ∃ a c : ℕ, a < p ∧ c < p ∧ (BinomialProductPolynomial p a c).eval₂ (ZMod.castHom (dvd_refl p) (HE.Cl K)) x = 0
def HSp (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (_ : ℕ) (_ _ : HE.Cl K), Prop) : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a n : ℕ)
  (y y₀ y₁ : HE.Cl K) (w₀ w₁ : ValuationSubring (HE.Cl K)) (g₀ g₁ : HE.GK K), Y.IsAdmissibleCurve p a → IsNonconstantExceptionalUnit p Y y → TwF p l Y n w₀ w₁ g₀ g₁ → HasConstantValueAt p w₀ y y₀ → HasConstantValueAt p w₁ y y₁ → P p l K n y₀ y₁
def SpecializationOneGoodPrime : Prop := HSp fun p l _ _ _ _ _ n y₀ y₁ => ¬ IsBinomialProductRoot p y₀ → ¬ IsBinomialProductRoot p y₁ → ∀ r e n₀ : ℕ, SL2FunctionAction.AuxiliaryPrimeCondition l p r e n₀ → 1 ≤ e → orderOf (p : ZMod (l ^ n₀)) ∣ n → (y₀ / y₁) ^ ((p ^ n - 1) / r ^ e) = 1
def SpecializationAllPrimes : Prop := ∀ p₀ l₀ f₁ : ℕ, ∃ M : ℕ, 1 ≤ M ∧ HSp fun p l _ _ _ _ _ n y₀ y₁ => p = p₀ → l = l₀ → HasPlusMinusOrderPattern p l f₁ → ¬ IsBinomialProductRoot p y₀ → ¬ IsBinomialProductRoot p y₁ → ∀ i : ℕ, 2 * (f₁ * l ^ i) ∣ n →
  (y₀ / y₁) ^ (M * ((p ^ n - 1) / (p ^ (f₁ * l ^ i) - 1))) = 1
def ProductIdentityOnManyPoints : Prop := ∀ (F : Type) [Field F] (d M : ℕ) (z z' : ℕ → F) (A : Finset F), 1 ≤ d → 1 ≤ M → d * M ≤ A.card →
  (∀ x ∈ A, (∏ j ∈ Finset.range d, (z j - x)) ^ M = (∏ j ∈ Finset.range d, (z' j - x)) ^ M) → ∃ j < d, z' 0 = z j
def RootsOfUnitsAtTwoPlaces : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a n b m : ℕ) (y s : HE.Cl K) (w₀ w₁ : ValuationSubring (HE.Cl K)) (g₀ g₁ : HE.GK K), Y.IsAdmissibleCurve p a → IsNonconstantExceptionalUnit p Y y → TwF p l Y n w₀ w₁ g₀ g₁ →
  s ^ l ^ b = y → 1 ≤ m → l ^ b ∣ p ^ m - 1 → ∃ Y' : Cv K, Y'.IsAdmissibleCurve p (n * m * l ^ b) ∧ s ∈ Y'.F ∧ (∀ w, Gd Y'.F Y'.S w ↔ Gd Y.F Y.S w) ∧
    TwF p l Y' (n * m * l ^ b) w₀ w₁ (g₀ ^ (m * l ^ b)) (g₁ ^ (m * l ^ b))
def SpV : Prop := HSp fun p l _ _ _ _ _ _ y₀ y₁ => ∀ e : ℕ, ∃ i : ℕ, (l ^ e ∣ p ^ i - 1 ∧ y₁ = y₀ ^ p ^ i) ∨ (l ^ e ∣ p ^ i + 1 ∧ y₁ * y₀ ^ p ^ i = 1)
def SpecializationOfSL2Action : Prop := ExistsResidueMapAndLift → R1 → SL2FunctionAction.LemS → SpecializationOneGoodPrime
def RootsOfUnitsFirstReduction : Prop := SpecializationOneGoodPrime → SpecializationAllPrimes
def RootsOfUnitsSecondReduction : Prop := TowerOfBasesAndSigns → SpecializationAllPrimes → ProductIdentityOnManyPoints → RootsOfUnitsAtTwoPlaces → SpV

end LineMinusPoints
end G
end PadicSections
