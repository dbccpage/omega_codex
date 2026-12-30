import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.ProfiniteGroups

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p))
def InertiaFixingSet (A : Set (PadicAlgCl p)) : Set (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) := {σ | (∀ a ∈ A, σ a = a) ∧ ∀ x, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1}
end
def SimpleZeroOrbit : Prop := ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L] (t : PadicAlgCl p) (t₀ : ℤ), p ≠ 2 → t ∈ L → (∃ ζ ∈ L, IsPrimitiveRoot ζ p) →
  ‖t - t₀‖ < 1 → ¬ (p : ℤ) ∣ t₀ * (t₀ - 1) → ∃ (k : ℕ) (D : Finset (PadicAlgCl p)) (e : PadicAlgCl p → ℤ) (Z : Finset (PadicAlgCl p)), 0 ∈ D ∧ 1 ∈ D ∧ (∀ u, u ^ p ^ k = t → u ∈ D) ∧
    (∀ u ∈ D, e u ≠ 0 ∧ (u = 0 ∨ u ^ p ^ k = t ∨ u ^ p ^ k = 1)) ∧ (∃ u ∈ D, ¬ (p : ℤ) ∣ e u) ∧ (∃! u, u ∈ D ∧ e u < 0) ∧ 0 < ∑ u ∈ D, e u ∧ Z.card + 1 = D.card ∧
    (∀ z, z ∈ Z ↔ z ∉ D ∧ ∑ u ∈ D, (e u : PadicAlgCl p) / (z - u) = 0) ∧ ∀ z ∈ Z, ∀ z' ∈ Z, (∃ σ ∈ InertiaFixingSet L (D ∪ {x | ∃ m, x ^ p ^ m = 1}), σ z = z') ∧
      (IsOfFinOrder (∏ u ∈ D, ((z - u) / (z' - u)) ^ e u) → z = z')
def RootsMovedByInertia : Prop := ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L] (a : PadicAlgCl p) (b : ℕ), a ∈ L → a ≠ 0 → ¬ IsOfFinOrder a → b ≠ 0 →
  ∃ m₀, ∀ m ≥ m₀, ∀ r, r ^ p ^ m = a → ∃ σ ∈ InertiaFixingSet L {x | x ^ p ^ m = 1}, σ (r ^ b) ≠ r ^ b
def CrossRatiosDetermineFourthPoint : Prop := ∀ (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] (p : ℕ) (ζ ξ o : K) (β : K → K), p.Prime → p ≠ 2 → IsPrimitiveRoot ζ p → IsOfFinOrder ξ → o ≠ 0 →
  (∀ x, β x = (x - 1) * (ζ - ζ ^ 2) / ((x - ζ ^ 2) * (ζ - 1))) → (∀ x ∈ ({o, ξ * o} : Set K), x ≠ ζ ^ 2) → IsOfFinOrder (β (ξ * o) / β o) → IsOfFinOrder ((1 - β (ξ * o)) / (1 - β o)) → ξ = 1
def RootsInFiniteCyclotomicExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (U : OpenSubgroup (Ω ≃ₐ[K] Ω)) (x : Ω) (y : ℕ → Ω), x ≠ 0 →
  (∀ n, y n ^ p ^ n = x ∧ ∀ g ∈ U, MeasureValuedCocycles.cy p K Ω g = 1 → g (y n) = y n) → IsOfFinOrder x
def RootsInFinitelyGeneratedField : Prop := ∀ (p : ℕ) (k Ω : Type) [Field k] [IsAlgClosed k] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (ι : k →+* Ω) (B : Set Ω) (x : Ω) (y : ℕ → Ω), 1 < p → B.Finite →
  (∀ n, y n ^ p ^ n = x ∧ ∀ g : RingAut Ω, (∀ z ∈ B ∪ Set.range ι, g z = z) → g (y n) = y n) → x ∈ Set.range ι
def SubfieldMapExtension : Prop := ∀ (k Ω : Type) [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (g : RingAut k), (∃ γ : RingAut Ω, ∀ c, γ (algebraMap k Ω c) = algebraMap k Ω (g c)) ∧
  ∀ w w' : Ω, Transcendental k w → Transcendental k w' → ∃ γ : RingAut Ω, γ w = w' ∧ ∀ c, γ (algebraMap k Ω c) = algebraMap k Ω (g c)
open IntermediateField in
def RationalGeneratorsMoebiusRelated : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (w w' : F), Transcendental k w → k⟮w⟯ = k⟮w'⟯ → ∃ a b c d : k, a * d ≠ b * c ∧ w' * (c • w + algebraMap k F d) = a • w + algebraMap k F b
end ProPGrothendieck.AbsoluteGenusZero
