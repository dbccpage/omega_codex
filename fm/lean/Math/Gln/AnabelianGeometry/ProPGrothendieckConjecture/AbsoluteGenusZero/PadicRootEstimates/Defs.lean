import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.InertiaSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open scoped Classical
def RadicalFieldValueGroup : Prop := ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L] (A : Set (PadicAlgCl p)),
  (∃ ζ ∈ L, IsPrimitiveRoot ζ p) → (∀ a ∈ A, ∃ m : ℕ, a ^ p ^ m ∈ L) → ∀ x ∈ IntermediateField.adjoin L (A ∪ {y | IsOfFinOrder y}), x ≠ 0 →
  ∃ (m : ℕ) (n : ℤ), ‖x‖ ^ (p ^ m * Module.finrank ℚ_[p] L) = (p : ℝ) ^ n
def TameInertiaSeparatesConjugates : Prop := ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L] (A : Set (PadicAlgCl p)) (N : ℕ),
  (∃ ζ ∈ L, IsPrimitiveRoot ζ p) → (∀ a ∈ A, ∃ m : ℕ, a ^ p ^ m ∈ L) → N.Coprime (p * Module.finrank ℚ_[p] L) →
  ∃ σ : Fin N → (PadicAlgCl p ≃ₐ[L] PadicAlgCl p), (∀ i, σ i ∈ InertiaFixingSet L (A ∪ {y | IsOfFinOrder y})) ∧
    ∀ (x : PadicAlgCl p) (a q : ℕ), a.Coprime N → ‖x‖ ^ (N * q) = (p : ℝ)⁻¹ ^ a → ∀ i j, i ≠ j → ‖σ i x - σ j x‖ = ‖x‖
def ZerosOnCircleAboutOne : Prop := ∀ (p : ℕ) [Fact p.Prime] (k a : ℕ) (t η z : PadicAlgCl p) (b : ℕ → ℤ), p ≠ 2 → ¬ p ∣ a * (a + 1) → ‖η - 1‖ < 1 →
  (p : ℝ)⁻¹ < ‖η - 1‖ ^ (p - 2) → ‖t - (a + 1)‖ ≤ ‖η - 1‖ ^ (p - 2) → (∀ i, (p : ℤ) ∣ b i - (-1) ^ i * ((p - 2).choose i : ℤ)) →
  ∑ i ∈ Finset.range (p - 1), b i = 0 → z ≠ 0 → z ^ p ^ k ≠ t → (∀ i ∈ Finset.range (p - 1), z ≠ η ^ i) →
  1 / z + a * z ^ (p ^ k - 1) / (z ^ p ^ k - t) + ∑ i ∈ Finset.range (p - 1), (b i : PadicAlgCl p) / (z - η ^ i) = 0 →
  ‖z - 1‖ ^ (p ^ k + p - 1) = ‖η - 1‖ ^ (p - 2)
def RatioDistanceFromOne : Prop := ∀ (p : ℕ) [Fact p.Prime] (k a : ℕ) (t z z' : PadicAlgCl p) (r : ℝ) (I : Finset ℕ) (x : ℕ → PadicAlgCl p) (b : ℕ → ℤ), p ≠ 2 → ¬ p ∣ a * (a + 1) →
  r < 1 → ‖z - 1‖ = r → ‖z' - 1‖ = r → ‖(z - 1) ^ (2 * p ^ k) - (z' - 1) ^ (2 * p ^ k)‖ = r ^ (2 * p ^ k) → (p : ℝ)⁻¹ < r ^ (2 * p ^ k) →
  ‖t - (a + 1)‖ < r ^ p ^ k → (∀ i ∈ I, ‖x i - 1‖ < r ^ 3) → ∑ i ∈ I, b i = 0 →
  ‖(z / z') ^ p ^ k * ((z ^ p ^ k - t) / (z' ^ p ^ k - t)) ^ a * (∏ i ∈ I, ((z - x i) / (z' - x i)) ^ b i) ^ p ^ k - 1‖ = r ^ (2 * p ^ k)
def RootOfUnityExponentChoice : Prop := ∀ (p : ℕ) [Fact p.Prime] (f : ℕ) (δ : ℝ), p ≠ 2 → f ≠ 0 → δ < 1 → ∃ (k c q : ℕ) (η : PadicAlgCl p), 1 ≤ c ∧ c ≤ k ∧ 2 ≤ k ∧ IsPrimitiveRoot η (p ^ c) ∧
  ‖η - 1‖ < 1 ∧ ‖η - 1‖ ^ q = (p : ℝ)⁻¹ ∧ δ ≤ ‖η - 1‖ ^ (2 * (p - 2)) ∧ (∀ i : ℕ, ‖η ^ i - 1‖ ≤ ‖η - 1‖) ∧ (p ^ k + p - 1).Coprime (p * f)
def LogarithmicFormZeroCount : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (D : Finset K) (e : K → K), 2 ≤ D.card → (∀ u ∈ D, e u ≠ 0) → ∑ u ∈ D, e u ≠ 0 →
  ∃ Z : Finset K, (∀ z, z ∈ Z ↔ z ∉ D ∧ ∑ u ∈ D, e u / (z - u) = 0) ∧ Z.Nonempty ∧ Z.card + 1 ≤ D.card
def PolesAndResidues : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (p k c a : ℕ) (t η : K), p.Prime → p ≠ 2 → 1 ≤ c → c ≤ k → IsPrimitiveRoot η (p ^ c) → t ≠ 0 → t ≠ 1 → ¬ p ∣ a →
  ∃ (D : Finset K) (e : K → ℤ) (b : ℕ → ℤ), 0 ∈ D ∧ 1 ∈ D ∧ (∀ u, u ^ p ^ k = t → u ∈ D) ∧ (∀ u ∈ D, e u ≠ 0 ∧ (u = 0 ∨ u ^ p ^ k = t ∨ u ^ p ^ k = 1)) ∧
    (∃ u ∈ D, ¬ (p : ℤ) ∣ e u) ∧ (∃! u, u ∈ D ∧ e u < 0) ∧ 0 < ∑ u ∈ D, e u ∧ D.card = p ^ k + p ∧ (∀ i ∈ Finset.range (p - 1), η ^ i ∈ D) ∧
    (∀ i, (p : ℤ) ∣ b i - (-1) ^ i * ((p - 2).choose i : ℤ)) ∧ ∑ i ∈ Finset.range (p - 1), b i = 0 ∧
    (∀ z ∉ D, ∑ u ∈ D, (e u : K) / (z - u) = (p : K) ^ k * (1 / z + a * z ^ (p ^ k - 1) / (z ^ p ^ k - t) + ∑ i ∈ Finset.range (p - 1), (b i : K) / (z - η ^ i))) ∧
    ∀ z z' : K, ∏ u ∈ D, ((z - u) / (z' - u)) ^ e u =
      (z / z') ^ p ^ k * ((z ^ p ^ k - t) / (z' ^ p ^ k - t)) ^ a * (∏ i ∈ Finset.range (p - 1), ((z - η ^ i) / (z' - η ^ i)) ^ b i) ^ p ^ k
end ProPGrothendieck.AbsoluteGenusZero
