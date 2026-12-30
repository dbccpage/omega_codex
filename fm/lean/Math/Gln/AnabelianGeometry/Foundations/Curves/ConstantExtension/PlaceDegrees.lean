import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Defs

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p : ℕ)
def HasConstantsAndPlaceDegrees (a : ℕ) (C : IntermediateField K (HE.Cl K)) (dC : {v : ValuationSubring C // v ≠ ⊤} → ℕ) : Prop := FiniteDimensional K C ∧
  (∀ c ∈ HE.kSet (K := K) p, c ∈ C ↔ c ^ p ^ a = c) ∧ ∀ v, Nat.card (IsLocalRing.ResidueField v.1) = p ^ (a * dC v)
def ZetaPolynomialExists : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (a : ℕ) (C : IntermediateField K (HE.Cl K)) dC, 1 ≤ a → HasConstantsAndPlaceDegrees p a C dC → Adm dC ∧ ∃ P : Polynomial ℤ, (P : PowerSeries ℤ) =
  EulerProductSeries dC (fun _ => 1) * ((1 - PowerSeries.X) * (1 - PowerSeries.C ((p : ℤ) ^ a) * PowerSeries.X)) ∧ ∀ z : ℂ, ∀ m : ℕ, 1 ≤ m → z ^ m = 1 → Polynomial.aeval z P ≠ 0
def PointCountsOnSubcovers : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (X : Cv K) (a : ℕ) dg g, X.IsAdmissibleCurve p a → AreDegreesAndFrobeniusElements p X a dg g → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O] (ω : X.G →* Oˣ) (N : ℕ),
  IsOpen (ω.ker : Set X.G) → 1 ≤ N → (∀ h, ω h ^ N = 1) → (∀ w, w ≠ ⊤ → (Gd X.F X.S w ↔ ∀ i : X.G, HE.InertAt i.1 w → ω i = 1)) →
  ∃ (M : ℕ) (z : O) (C : ℕ → IntermediateField K (HE.Cl K)) (dC : ∀ d, {v : ValuationSubring (C d) // v ≠ ⊤} → ℕ), 2 ≤ M ∧ M ∣ N ∧ z ^ N = 1 ∧
    (∀ v, (z ^ dg v * ω (g v)) ^ M = 1) ∧ (∀ d, d ∣ M → HasConstantsAndPlaceDegrees p a (C d) (dC d)) ∧ ∀ n, 1 ≤ n →
    ∑ j ∈ (Finset.range M).filter (Nat.Coprime · M), ∑ᶠ v ∈ {v | dg v ∣ n}, (dg v : O) * ((z ^ dg v * ω (g v)) ^ j) ^ (n / dg v) =
      ∑ d ∈ M.divisors, (ArithmeticFunction.moebius (M / d) : O) * ∑ᶠ v ∈ {v | dC d v ∣ n}, (dC d v : O)
def ZetaPolynomialReduction : Prop := EulerProductLogDerivative → LogDerivativeLaws → W1CountLeaf → GeometricFunctionFieldTowerExists → ZetaPolynomialExists
def PointCountsOnSubcoversReduction : Prop := FrobeniusElementsExist₃ → MoreConstantsStatement → PointCountsOnSubcovers
def PointCountReduction : Prop := EulerProductLogDerivative → LogDerivativeLaws → RestrictedSeriesZerosOfProduct → FrobeniusElementsExist₃ → ZetaPolynomialExists → PointCountsOnSubcovers → H7

end AffineCurveCorrespondences
end G
end PadicSections
