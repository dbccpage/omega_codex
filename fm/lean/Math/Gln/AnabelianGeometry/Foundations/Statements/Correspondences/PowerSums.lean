import Gln.AnabelianGeometry.Foundations.Statements.Tripod.SmallImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.FrobeniusFixedPlaces
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Defs

namespace PadicSections
namespace G
namespace TripodCharacterSums

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums AffineCurveCorrespondences

noncomputable section

variable {K : Type} [Field K] (p l : ℕ) [Fact l.Prime] (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (N : ℕ) (c : Fin 3 → ℕ)
def PowerResidueCharacter (n : ℕ) (x : kF (K := K) p) : EllAdicAlgClosure l := θ x ^ ((p ^ n - 1) / N)
def Tq (n : ℕ) (y : kF (K := K) p) : EllAdicAlgClosure l := -∑ᶠ z ∈ {z : kF (K := K) p | z ^ p ^ n = z}, PowerResidueCharacter p l θ N n (z ^ c 0 * (z - 1) ^ c 1 * (z - y) ^ c 2)
def TripodPointsAtLevel (n : ℕ) : Set (kF (K := K) p) := {y | y ^ p ^ n = y ∧ y ≠ 0 ∧ y ≠ 1}
def JacobiSumAtLevel (u v n : ℕ) : EllAdicAlgClosure l := ∑ᶠ y ∈ TripodPointsAtLevel (K := K) p n, PowerResidueCharacter p l θ N n (y ^ u * (1 - y) ^ v)
def TraceTwistedJacobiSum (u v n : ℕ) : EllAdicAlgClosure l := ∑ᶠ y ∈ TripodPointsAtLevel (K := K) p n, PowerResidueCharacter p l θ N n (y ^ u * (1 - y) ^ v) * Tq p l θ N c n y
def AreRootsOfTwistedJacobiSums (a u v : ℕ) (x x' : EllAdicAlgClosure l) : Prop := ∀ n : ℕ, 1 ≤ n → TraceTwistedJacobiSum p l θ N c u v (a * n) = -(x ^ n + x' ^ n)
def IsRootOfUnityElement (x : EllAdicAlgClosure l) : Prop := ∃ m : ℕ, 1 ≤ m ∧ x ^ m = 1
def IsPureOfWeight₄ (a w : ℕ) (x : EllAdicAlgClosure l) : Prop := ∀ σ : EllAdicAlgClosure l →+* ℂ, ‖σ x‖ ^ 2 = ((p : ℝ) ^ a) ^ w
def IsChosenExponentTriple : Prop := ∃ s : ℤ, (N : ℤ) ∣ (c 0 : ℤ) - p ^ 4 * s ∧ (N : ℤ) ∣ (c 1 : ℤ) + s ∧ (N : ℤ) ∣ (c 2 : ℤ) - p ^ 2 * (1 - p ^ 2) * s ∧ ∀ k : ℤ, k ≠ 0 → |k| ≤ 4 * p ^ 4 → ¬ (N : ℤ) ∣ k * s
def ForallCharacterLevelData (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (_ : kF (K := K) p →*₀ EllAdicAlgClosure l) (_ _ : ℕ), Prop) : Prop :=
  ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (a b : ℕ), Function.Injective θ → 1 ≤ a → l ^ b ∣ p ^ a - 1 → P p l K θ (l ^ b) a
def GaussSumsExist : Prop := ForallCharacterLevelData fun p l _ _ _ _ _ θ N a => ∃ γ : ZMod N → EllAdicAlgClosure l, γ 0 = -1 ∧ (∀ u, γ (p * u) = γ u ∧ IsIntegral ℤ (γ u) ∧ (u ≠ 0 → IsPureOfWeight₄ p l a 1 (γ u) ∧ (γ u * γ (-u)) ^ 2 = ((p : EllAdicAlgClosure l) ^ a) ^ 2)) ∧
  ∀ u v : ℕ, (((u + v : ℕ) : ZMod N) ≠ 0 → JacobiSumAtLevel p l θ N u v a * γ (u + v) = γ u * γ v) ∧ ((u : ZMod N) ≠ 0 → ((u + v : ℕ) : ZMod N) = 0 → JacobiSumAtLevel p l θ N u v a ^ 2 = 1)
def HasseDavenportLifting₂ : Prop := ForallCharacterLevelData fun p l _ _ _ _ _ θ N a => ∀ u v n : ℕ, 1 ≤ n → ¬ (N ∣ u ∧ N ∣ v) → -JacobiSumAtLevel p l θ N u v (a * n) = (-JacobiSumAtLevel p l θ N u v a) ^ n
def CharacterSumSubstitutions : Prop := ForallCharacterLevelData fun p l _ _ K _ _ θ N a => ∀ (c : Fin 3 → ℕ) (d u v w : ℕ), (∀ i, ¬ N ∣ c i) → ¬ N ∣ d → N ∣ c 0 + c 1 + c 2 + d → N ∣ w + u + v + c 0 + c 1 + c 2 →
  TraceTwistedJacobiSum p l θ N c u 0 a = PowerResidueCharacter p l θ N a (-1) ^ (c 1 + c 2) * JacobiSumAtLevel p l θ N (c 0) (c 1 + c 2) a - PowerResidueCharacter p l θ N a (-1) ^ c 1 * JacobiSumAtLevel p l θ N (c 0 + c 2 + u) (c 1) a * JacobiSumAtLevel p l θ N u (c 2) a ∧
  TraceTwistedJacobiSum p l θ N c u v a = PowerResidueCharacter p l θ N a (-1) ^ d * TraceTwistedJacobiSum p l θ N ![c 1, c 0, c 2] v u a ∧ TraceTwistedJacobiSum p l θ N c u v a = PowerResidueCharacter p l θ N a (-1) ^ v * TraceTwistedJacobiSum p l θ N ![c 0, c 2, c 1] w v a ∧
  TraceTwistedJacobiSum p l θ N c u v a = PowerResidueCharacter p l θ N a (-1) ^ (c 1 + c 2) * TraceTwistedJacobiSum p l θ N ![d, c 2, c 1] (u + c 0 + c 2) v a
def G0 (a : ℕ) : EllAdicAlgClosure l := JacobiSumAtLevel p l θ N (c 1) (c 0 + c 2) a
def M1 : Prop := ForallCharacterLevelData fun p l _ _ _ _ _ θ N a => ∀ c, IsChosenExponentTriple p N c → (∀ u v : ℕ, u = 0 ∨ v = 0 → ∃ x x', AreRootsOfTwistedJacobiSums p l θ N c a u v x x' ∧ IsPureOfWeight₄ p l a 1 x ∧ (IsPureOfWeight₄ p l a 1 x' ∨ IsPureOfWeight₄ p l a 2 x')) ∧
  ∀ h h' : ℕ, N ∣ 2 * h → N ∣ 2 * h' → ¬ (N ∣ h ∧ N ∣ h') → ∃ v x₁ x₂ x₃ x₄, AreRootsOfTwistedJacobiSums p l θ N c a 0 v x₁ x₂ ∧ AreRootsOfTwistedJacobiSums p l θ N c a h (v + h') x₃ x₄ ∧ IsPureOfWeight₄ p l a 1 x₁ ∧ IsPureOfWeight₄ p l a 1 x₂ ∧ IsPureOfWeight₄ p l a 1 x₃ ∧ IsPureOfWeight₄ p l a 2 x₄
def M2 : Prop := ForallCharacterLevelData fun p l _ _ _ _ _ θ N a => ∀ c u x, IsChosenExponentTriple p N c → IsPureOfWeight₄ p l a 1 x → (∀ v x₁ x₂, AreRootsOfTwistedJacobiSums p l θ N c a u v x₁ x₂ → x = x₁ ∨ x = x₂) → IsRootOfUnityElement l (x / G0 p l θ N c a)
def M4 : Prop := ForallCharacterLevelData fun p l _ _ K _ _ θ N a => ∀ c, IsChosenExponentTriple p N c → ∀ y ∈ TripodPointsAtLevel (K := K) p a, ∃ d ∈ Subring.closure {z : EllAdicAlgClosure l | z ^ N = 1}, 2 * d = Tq p l θ N c a y ^ 2 - Tq p l θ N c (a * 2) y ∧
  IsPureOfWeight₄ p l a 2 d ∧ IsIntegral ℤ (((p : EllAdicAlgClosure l) ^ a) ^ 2 / d) ∧ ‖d - 1‖ < 1 ∧ ‖Tq p l θ N c a y - 2‖ < 1
def WeilBoundDegreeOnePlaces : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ X₀ : Cv K, ∃ C : ℝ, ∀ (X : Cv K) (a : ℕ), X.IsAdmissibleCurve p a → ConstantFieldCompositum₄ p X = ConstantFieldCompositum₄ p X₀ →
  |(({v : ValuationSubring X.F | v ≠ ⊤ ∧ Nat.card (IsLocalRing.ResidueField v) = p ^ a}.ncard : ℕ) : ℝ) - (p : ℝ) ^ a| ≤ C * Real.sqrt ((p : ℝ) ^ a)
def WeilBoundTraceSums : Prop := ForallCharacterLevelData fun p l _ _ K _ _ θ N a => ∀ c, IsChosenExponentTriple p N c → ∀ y ∈ TripodPointsAtLevel (K := K) p a, ∃ C : ℝ, ∀ (σ : EllAdicAlgClosure l →+* ℂ) (n : ℕ), 1 ≤ n → ‖σ (Tq p l θ N c (a * n) y)‖ ≤ C * Real.sqrt ((p : ℝ) ^ (a * n))
def ComplexEmbeddingAndConjugates : Prop := ∀ (l : ℕ) [Fact l.Prime], Nonempty (EllAdicAlgClosure l →+* ℂ) ∧ ∀ x x' : EllAdicAlgClosure l, IsAlgebraic ℚ x → Polynomial.aeval x' (minpoly ℚ x) = 0 → ∃ τ : EllAdicAlgClosure l ≃+* EllAdicAlgClosure l, τ x = x'
def KroneckerCyclotomicLemma : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ N : ℕ, 1 ≤ N → {x : EllAdicAlgClosure l | x ∈ Subfield.closure {z : EllAdicAlgClosure l | z ^ N = 1} ∧ (∃ k : ℕ, IsIntegral ℤ ((p : EllAdicAlgClosure l) ^ k * x)) ∧
  (∀ (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p), IsLocalHom r₀ → x ∈ 𝒪) ∧ ∀ σ : EllAdicAlgClosure l →+* ℂ, ‖σ x‖ ≤ 4}.Finite
def PowerSumsDetermineMultiset₄ : Prop := ∀ (l : ℕ) [Fact l.Prime], (∀ A B : Multiset (EllAdicAlgClosure l), 0 ∉ A → 0 ∉ B → (∀ n : ℕ, 1 ≤ n → (A.map (· ^ n)).sum = (B.map (· ^ n)).sum) → A = B) ∧
  (∀ (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (A : Multiset (EllAdicAlgClosure l)), (∀ x ∈ A, IsAlgebraic ℚ x) → (∀ n : ℕ, 1 ≤ n → (A.map (· ^ n)).sum ∈ 𝒪) → ∀ x ∈ A, x ∈ 𝒪) ∧
  ∀ (x x' : ℂ) (C R : ℝ), 0 ≤ R → (∀ n : ℕ, 1 ≤ n → ‖x ^ n + x' ^ n‖ ≤ C * R ^ n) → ‖x‖ ≤ R
def JacobiSumReductionOne : Prop := GaussSumsExist → HasseDavenportLifting₂ → CharacterSumSubstitutions → M1
def JacobiSumReductionTwo : Prop := GaussSumsExist → HasseDavenportLifting₂ → CharacterSumSubstitutions → ComplexEmbeddingAndConjugates → M2
def GaussSumReductionFour : Prop := GaussSumsExist → M4
def WeilBoundPlacesReduction : Prop := GeometricFunctionFieldTowerExists → BrK → AuxiliaryStatementTwentyEight → WeilBoundDegreeOnePlaces
def WeilBoundTraceSumsOfPlaces : Prop := WeilBoundDegreeOnePlaces → WeilBoundTraceSums
def KroneckerCyclotomicReduction : Prop := ExistsResidueMapAndLift → ComplexEmbeddingAndConjugates → KroneckerCyclotomicLemma

end

end TripodCharacterSums
end G
end PadicSections
