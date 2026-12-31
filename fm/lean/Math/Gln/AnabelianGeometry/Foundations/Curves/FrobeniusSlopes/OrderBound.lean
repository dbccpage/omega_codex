import Mathlib

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes

def HasOrderAtLeast₃ {O K : Type} [CommRing O] [Field K] [Algebra O K] (π : O) (x : ℚ) (y : K) : Prop := ∃ o : O, y = algebraMap O K π ^ ⌊x⌋ * algebraMap O K o
structure FrobeniusSlopeData (O K A Z : Type) [CommRing O] [Field K] [Algebra O K] [CommRing A] [Algebra O A] where
  (π : O) (p f C c n : ℕ) (ε s : ℚ) (G : ℕ → Submodule O A) (F : A →ₐ[O] A) (t : A) (fr : Z ≃ Z) (ev : Z → (A →ₐ[O] O)) (ea eb : Fin n → A) (φ : A →ₗ[O] K) (κ : ℕ → K) (low : Set Z)
namespace FrobeniusSlopeData
variable {O K A Z : Type} [CommRing O] [Field K] [Algebra O K] [CommRing A] [Algebra O A] (D : FrobeniusSlopeData O K A Z)
def q : ℕ := D.p ^ D.f
def w : A := algebraMap O A D.π
def HasLinearDegreeGrowth (c d : ℕ) (h : A) : Prop := ∀ m : ℕ, ∃ g ∈ D.G (d + c * m), D.w ^ m ∣ h - g
def dg (d : ℕ) (h : A) : Prop := ∃ g ∈ D.G d, D.w ∣ h - g
def pe (z : Z) : ℕ := Function.minimalPeriod D.fr z
def FrobeniusInterpolationSum (j r : ℕ) (z : Z) (u : A) : K := ∑ i ∈ Finset.range (D.c + 1), D.κ i * D.φ (D.F^[j - i + 1] (u * ∏ i' ∈ (Finset.range (D.c + 1)).erase i, (D.t - algebraMap O A (D.ev z D.t ^ D.q ^ (j - i')))) *
  D.F ((∑ b ∈ Finset.range (D.q ^ (j - i)), D.ev z D.t ^ b • D.t ^ (D.q ^ (j - i) - 1 - b)) * ∑ x, D.ev z (D.eb x) • D.ea x) * D.t ^ r)
def IsFrobeniusFilteredRing : Prop := D.p.Prime ∧ 1 ≤ D.f ∧ D.π ∣ (D.p : O) ∧ Prime D.w ∧ (∀ h, D.w * h = 0 → h = 0) ∧ Monotone D.G ∧ (∀ d, (D.G d).FG ∧ ∀ h, D.w * h ∈ D.G d → h ∈ D.G d) ∧
  1 ∈ D.G 0 ∧ (∀ d, ∀ h ∈ D.G d, D.t * h ∈ D.G (d + 1)) ∧ (∀ d d', ∀ h ∈ D.G d, ∀ h' ∈ D.G d', h * h' ∈ D.G (d + d' + D.C)) ∧ (∀ h, ∃ c d, D.HasLinearDegreeGrowth c d h) ∧
  (∀ Δ h δ d, ¬ D.w ∣ Δ → D.dg δ Δ → D.dg d (Δ * h) → D.dg (d + D.C * (δ + 1)) h) ∧ D.F D.t = D.t ^ D.q ∧ (∀ d, ∀ h ∈ D.G d, D.HasLinearDegreeGrowth D.C (D.q * d + D.C) (D.F h)) ∧
  (Function.Bijective fun u : Fin D.q → A => ∑ r : Fin D.q, D.t ^ (r : ℕ) * D.F (u r)) ∧ (∀ d (u : Fin D.q → A), ∑ r : Fin D.q, D.t ^ (r : ℕ) * D.F (u r) ∈ D.G d → ∀ r, D.HasLinearDegreeGrowth D.C (d / D.q + D.C) (u r)) ∧
  (∀ d h, D.dg d h → ∃ b, D.dg (d + D.C) b ∧ D.w ∣ h ^ D.q - D.F b) ∧ (∀ z, 0 < D.pe z) ∧ (∀ z h, D.ev z (D.F h) = D.ev (D.fr z) h) ∧
  (∀ d h, ¬ D.w ∣ h → D.dg d h → {z | D.π ∣ D.ev z h}.encard ≤ (D.C * (d + 1) : ℕ)) ∧ (∀ x, D.HasLinearDegreeGrowth D.C D.C (D.ea x) ∧ D.HasLinearDegreeGrowth D.C D.C (D.eb x)) ∧ ∑ x, D.ea x * D.eb x = 1
def Ph : Prop := 0 < D.ε ∧ 5 * D.ε ≤ D.s ∧ D.κ 0 = 1 ∧ (∀ h, D.φ (D.F h) = D.φ h) ∧ D.φ 1 ≠ 0 ∧ (∀ (c d k : ℕ) h, d + c ≤ D.q ^ k → D.HasLinearDegreeGrowth c d h → HasOrderAtLeast₃ D.π (-D.ε * k - D.C) (D.φ h)) ∧
  ∀ Δ δ g, ¬ D.w ∣ Δ → D.dg δ Δ → ∃ h ∈ D.G (D.C * (δ + 1)), ∃ u, D.φ h = 0 ∧ D.w ∣ g - h - Δ * u
def Lw : Prop := ∀ M : ℕ, ∃ n₀, ∀ n ≥ n₀, ∀ d, ∀ h ∈ D.G d, d ^ 100 ≤ D.q ^ (88 * n) → (∀ z ∈ D.low, D.pe z ≤ n → D.ev z h = 0) → HasOrderAtLeast₃ D.π M (D.φ h)
def R1 : Prop := ∃ (T : Finset Z) (j₀ : ℕ), ∀ j ≥ j₀, ∀ z ∈ D.low, z ∉ T → 7 * D.pe z ≤ 10 * j → ∃ (g : ℕ → K) (g' : A → K), ∀ r < D.q, ∀ u ∈ D.G (D.q ^ j), HasOrderAtLeast₃ D.π (D.s * j) (D.FrobeniusInterpolationSum j r z u - g r * g' u)
def IsNullOffLowPoints : Prop := ∀ z ∉ D.low, ∀ M : ℕ, ∃ j₀, ∀ j ≥ j₀, ∀ u ∈ D.G (D.q ^ (2 * j)), HasOrderAtLeast₃ D.π M (D.FrobeniusInterpolationSum j 0 z u)
end FrobeniusSlopeData
def ForallFrobeniusRingData (P : ∀ (O K A Z : Type) [CommRing O] [Field K] [Algebra O K] [CommRing A] [Algebra O A] (_ : FrobeniusSlopeData O K A Z), Prop) : Prop := ∀ (O K A Z : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing A] [Algebra O A] (D : FrobeniusSlopeData O K A Z), Irreducible D.π → D.IsFrobeniusFilteredRing → D.Ph → P O K A Z D
def Core : Prop := ForallFrobeniusRingData fun _ _ _ _ _ _ _ _ _ D => D.Lw → D.R1 → D.IsNullOffLowPoints → D.lowᶜ.Finite

end FrobeniusSlopes
end G
end PadicSections
