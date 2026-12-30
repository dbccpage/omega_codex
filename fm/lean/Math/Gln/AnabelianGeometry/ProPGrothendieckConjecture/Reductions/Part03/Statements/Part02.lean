import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part03.Statements.Part01

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions.M.T
open NumberField ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
def TameInertiaFrobeniusDense : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K] [IsAlgClosure ℚ K] (l : ℕ) (w : Ideal (𝓞 K)) (ε : ℕ → K), l.Prime → l ≠ p → w.IsMaximal → (l : 𝓞 K) ∈ w → FourPuncturedLine.Z.IsCompatiblePrimitiveRootSystem₅ p ε →
  (∃ τ ∈ w.inertia (K ≃ₐ[ℚ] K), ∀ n x, x ^ p ^ n = l → τ x = ε n * x) ∧ (∀ ψ : w.inertia (K ≃ₐ[ℚ] K) → AuxiliaryCoefficientType p, IsLocallyConstant ψ → (∀ g h, ψ (g * h) = ψ g + ψ h) → ∀ τ g (k : ℤ_[p]), (∀ n x, x ^ p ^ n = l → τ.1 x = ε n * x ∧ g.1 x = ε n ^ k.appr n * x) → ψ g = k • ψ τ) ∧
  ∀ a, (∃ d : K ≃ₐ[ℚ] K, d • w = w ∧ cy p ℚ K d = a) ↔ ∀ n, ∃ k : ℕ, (p ^ n : ℤ_[p]) ∣ a - l ^ k
def DeterminedOnConjugates : Prop := ForAllPrimeIdealData fun p _ K _ _ q w ε _ _ => ∀ (τ : K ≃ₐ[ℚ] K) (θ : ℕ → 𝓞 K), τ ∈ w.inertia (K ≃ₐ[ℚ] K) → (∀ n (x : K), x ^ p ^ n = q → τ x = ε n * x) → (∀ n, θ n ^ p ^ n = 2) → (∀ h, h * τ * h⁻¹ ∈ RootsOfUnityAndTwoSubgroup p K) ∧ (RootsOfUnityAndTwoSubgroup p K).Normal ∧ ∀ ψ : (K ≃ₐ[ℚ] K) → AuxiliaryCoefficientType p, IsAdditiveSplitUnramifiedOutside p (2 * q) ψ →
  (∀ h : K ≃ₐ[ℚ] K, IsAdditiveSplitUnramifiedOutside p (2 * q) fun g : K ≃ₐ[ℚ] K => ψ (h * g * h⁻¹)) ∧ ((∀ h, ψ (h * τ * h⁻¹) = 0) → ∀ g ∈ RootsOfUnityAndTwoSubgroup p K, ψ g = 0) ∧ (∀ h d : K ≃ₐ[ℚ] K, d • w = w → ψ (h * d * τ * (h * d)⁻¹) = (cy p ℚ K d).1 • ψ (h * τ * h⁻¹)) ∧
    ∃ m, ∀ u : K ≃ₐ[ℚ] K, u • ε m = ε m → u • θ m = θ m → ∀ h, ψ (u * h * τ * (u * h)⁻¹) = ψ (h * τ * h⁻¹)
def ExistsDataAtAuxiliaryPrime : Prop := ForAllPrimesFieldsAndNaturals fun p _ K _ _ q => ∃ (w : Ideal (𝓞 K)) (ε ω θ : ℕ → 𝓞 K) (N r : ℕ) (y : ℤ_[p]), w.IsMaximal ∧ (q : 𝓞 K) ∈ w ∧ FourPuncturedLine.Z.IsCompatiblePrimitiveRootSystem₅ p (fun n => (ε n : K)) ∧ (∀ n, IsPrimitiveRoot (ω n) N ∧ ω (n + 1) ^ p = ω n) ∧ p.Coprime N ∧ N ∣ q - 1 ∧
  2 < N * p ^ r ∧ p ^ r ∣ q - 1 ∧ (r = 0 ∨ IsUnit y) ∧ θ 0 = 2 ∧ ∀ n, θ (n + 1) ^ p = θ n ∧ θ n - ω (n + r) * ε (n + r) ^ y.appr (n + r) ∈ w
def CoordinateStatement : Prop := ForAllPrimeIdealData fun p _ K _ _ _ w ε ω _ => ∀ r (y : ℤ_[p]) (θ : ℕ → 𝓞 K), θ 0 = 2 → (∀ n, θ (n + 1) ^ p = θ n ∧ θ n - ω (n + r) * ε (n + r) ^ y.appr (n + r) ∈ w) → ∃ κ : (K ≃ₐ[ℚ] K) → ℤ_[p], (∀ a k, ∃ g, cy p ℚ K g = a ∧ κ g = k) ∧ ∀ g,
  (∀ h, κ (g * h) = κ g + cy p ℚ K g * κ h) ∧ (g ∈ RootsOfUnityAndTwoSubgroup p K ↔ cy p ℚ K g = 1 ∧ κ g = 0) ∧ (g • w = w → cy p ℚ K g * y - p ^ r * κ g = y) ∧ ∀ n, (g • ε n = ε n ↔ (p ^ n : ℤ_[p]) ∣ cy p ℚ K g - 1) ∧ (g • θ n = θ n ↔ (p ^ n : ℤ_[p]) ∣ κ g) ∧
    ∀ e : ℤ_[p], cy p ℚ K g * e = cy p ℚ K g * y - p ^ r * κ g → g⁻¹ • θ n - ω (n + r) * ε (n + r) ^ e.appr (n + r) ∈ w
def PowersClosureIsOpen : Prop := ∀ (p : ℕ) [Fact p.Prime] (q : ℕ), p ≠ 2 → 1 < q → p.Coprime q → ∃ s, ∀ a : ℤ_[p], (∃ k : ℕ, (p ^ s : ℤ_[p]) ∣ a - q ^ k) → ∀ n, ∃ k : ℕ, (p ^ n : ℤ_[p]) ∣ a - q ^ k
def OfU : Prop := (TameInertiaFrobeniusDense → M2 → DeterminedOnConjugates) ∧ (DecompositionSurjectiveAllValues → CoordinateStatement) ∧ (TameInertiaFrobeniusDense → DeterminedOnConjugates → ExistsDataAtAuxiliaryPrime → CoordinateStatement → PowersClosureIsOpen → IndexRelationOfInertiaValues → ThirdReductionStatement → TT)
end ProPGrothendieck.GrothendieckReductions.M.T
