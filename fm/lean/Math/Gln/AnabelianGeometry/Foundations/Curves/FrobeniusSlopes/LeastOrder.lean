import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.OrderBound

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes

namespace FrobeniusSlopeData
variable {O K A Z : Type} [CommRing O] [Field K] [Algebra O K] [CommRing A] [Algebra O A] (D : FrobeniusSlopeData O K A Z)
def LeastOrderOnWindow (d : ℕ) (m : ℤ) : Prop := (∀ h ∈ D.G (d + d / Nat.log 2 d ^ 3), HasOrderAtLeast₃ D.π m (D.φ h)) ∧ ∃ h ∈ D.G (d - d / Nat.log 2 d ^ 3), ¬ HasOrderAtLeast₃ D.π (m + 1) (D.φ h)
def HasManyLowPoints : Prop := ∃ n₀, ∀ n ≥ n₀, ∃ S : Finset Z, D.q ^ (73 * n) ≤ S.card ^ 100 ∧ ∀ z ∈ S, z ∈ D.low ∧ D.pe z ≤ n
def Rel : Prop := ∃ (b : A) (a : ℕ → A) (d₀ : ℕ), ¬ D.w ∣ b ∧ (∃ r < D.q, ¬ D.w ∣ a r) ∧ ∀ d ≥ d₀, ∀ m m' : ℤ, D.LeastOrderOnWindow d m → D.LeastOrderOnWindow (D.q * d) m' → ∃ δ, ∃ β ∈ D.G δ, δ ^ 19 ≤ d ^ 10 ∧ ¬ D.w ∣ β ∧
  ∀ r < D.q, ∀ u ∈ D.G (d + d / (2 * Nat.log 2 (D.q * d) ^ 3)), HasOrderAtLeast₃ D.π 1 (D.φ (D.F (β * b * u) * D.t ^ r) / algebraMap O K D.π ^ m' - D.φ (β * a r * u) / algebraMap O K D.π ^ m)
end FrobeniusSlopeData
def FlatDegreeExists : Prop := ForallFrobeniusRingData fun _ _ _ _ _ _ _ _ _ D => ∃ x₀, ∀ x ≥ x₀, ∃ d, x ≤ d ∧ d ≤ 2 * x ∧ ∀ i ≤ Nat.log 2 x, ∃ m, D.LeastOrderOnWindow (D.q ^ i * d) m
def FlatDegreeDivision : Prop := ForallFrobeniusRingData fun _ _ _ _ _ _ _ _ _ D => ∃ d₀, ∀ d ≥ d₀, ∀ m δ, ∀ Δ ∈ D.G δ, D.LeastOrderOnWindow d m → ¬ D.w ∣ Δ → δ ^ 6 ≤ d ^ 5 →
  ∃ u ∈ D.G (d - d / (2 * Nat.log 2 d ^ 3)), ¬ HasOrderAtLeast₃ D.π (m + 1) (D.φ (Δ * u))
def Many : Prop := ForallFrobeniusRingData fun _ _ _ _ _ _ _ _ _ D => D.Lw → D.HasManyLowPoints
def RelationAtOneIndex : Prop := ForallFrobeniusRingData fun _ _ A _ _ _ _ _ _ D => D.HasManyLowPoints → D.R1 → ∃ C' j₀ : ℕ, 1 ≤ C' ∧ ∀ j ≥ j₀, ∃ (β : A) (α : ℕ → A) (ρ : ℕ), β ∈ D.G (C' * j * D.q ^ j) ∧ ¬ D.w ∣ β ∧ (∀ r, α r ∈ D.G (C' * j * D.q ^ j)) ∧
  (∃ r < D.q, ¬ D.w ∣ α r) ∧ ∀ r < D.q, ∀ u ∈ D.G (D.q ^ (2 * j) / C'), HasOrderAtLeast₃ D.π (D.ε * j + ρ) (D.φ (D.w ^ ρ * D.F (β * u) * D.t ^ r) - D.φ (α r * u))
def RelationOfManyLowPoints : Prop := ForallFrobeniusRingData fun _ _ _ _ _ _ _ _ _ D => D.HasManyLowPoints → D.R1 → D.Rel
def FiniteNonLowPoints : Prop := ForallFrobeniusRingData fun _ _ _ _ _ _ _ _ _ D => D.Rel → D.IsNullOffLowPoints → D.lowᶜ.Finite
def RankOneStatement : Prop := ∀ (O K B : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing B] (π : O) [IsAdicComplete (Ideal.span {π}) O] (F : B →+* B) (τ : ℕ → B → K)
  (lv : B → ℕ → Prop) (Q P : Polynomial K) (μ : K) (a b γ : ℚ) (C : ℕ) (φ : B → K) (Ψ : B → B → K), Irreducible π → μ ≠ 0 → P = (1 - Polynomial.X) * (1 - Polynomial.C μ * Polynomial.X) * Q →
  τ 0 = 0 → (∀ L h, τ L (F h) = τ L h) → (∀ L h h', τ L (F^[L] h * h') = τ L (h * h')) → (∀ h, ∃ k, lv h k) → (∀ h k, lv h k → lv h (k + 1) ∧ lv (F h) (k + 1)) →
  (∀ h h' k, lv h k → lv h' k → lv (h * h') (k + C)) → 0 < γ → 0 ≤ b → γ + b ≤ a / 4 → (∃ x : ℤ, (x : ℚ) < γ ∧ HasOrderAtLeast₃ π (-x) μ⁻¹) →
  (∀ h k (L : ℕ), lv h k → HasOrderAtLeast₃ π (a * (L - k) - b * L - C) (PowerSeries.coeff L ((P : PowerSeries K) * PowerSeries.mk fun i => τ i h))) →
  (∀ h h', ∃ c : ℕ, ∀ L : ℕ, HasOrderAtLeast₃ π (γ * L - c) (PowerSeries.coeff L ((P : PowerSeries K) * ((PowerSeries.mk fun i => τ i h) * (PowerSeries.mk fun i => τ i h') +
    PowerSeries.mk fun i => ∑ e ∈ Finset.range i, τ i (h * F^[e] h'))))) →
  (∀ h (M : ℕ), ∃ L₀, ∀ L ≥ L₀, HasOrderAtLeast₃ π M (φ h - PowerSeries.coeff L ((((1 - Polynomial.C μ * Polynomial.X) * Q : Polynomial K) : PowerSeries K) * PowerSeries.mk fun i => τ i h))) →
  (∀ h h' (M : ℕ), ∃ m₀, ∀ m ≥ m₀, HasOrderAtLeast₃ π M (Ψ h h' - μ⁻¹ ^ m * PowerSeries.coeff m ((((1 - Polynomial.X) * Q : Polynomial K) : PowerSeries K) * PowerSeries.mk fun i => φ (F^[i] h * h')))) →
  ∀ h₁ h₂ h₃ h₄, Ψ h₁ h₂ * Ψ h₃ h₄ = Ψ h₁ h₄ * Ψ h₃ h₂
def ManyOf : Prop := FlatDegreeExists → FlatDegreeDivision → Many
def RelationAtOneIndexOfFlatDegree : Prop := FlatDegreeExists → FlatDegreeDivision → RelationAtOneIndex
def RelationOfRelationAtOneIndex : Prop := FlatDegreeExists → FlatDegreeDivision → RelationAtOneIndex → RelationOfManyLowPoints
def FiniteNonLowPointsOfFlatDegree : Prop := FlatDegreeExists → FlatDegreeDivision → FiniteNonLowPoints
theorem core_of (h1 : Many) (h2 : RelationOfManyLowPoints) (h3 : FiniteNonLowPoints) : Core := fun O K A Z _ _ _ _ _ _ _ _ D a b c lw r1 nl =>
  h3 O K A Z D a b c (h2 O K A Z D a b c (h1 O K A Z D a b c lw) r1) nl

end FrobeniusSlopes
end G
end PadicSections
