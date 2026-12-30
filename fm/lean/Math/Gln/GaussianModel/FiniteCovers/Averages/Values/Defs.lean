import Gln.GaussianModel.FiniteCovers.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.ThickStrips
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.NearlyAllPoints

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology MeasureTheory Set Real
open GaussianFoundations.Integers (PrimePlace placesOver window)

variable {L : Lin} [World L] {Z Z' : Flow}

def IsAlmostTranslationInvariantOn (q : Onto Z Z') (r δ : ℝ) (m : Z → L.SubspaceFlag) : Prop :=
  ∃ e : Z → ℝ, Integrable e ∧ ∫ ζ, e ζ ≤ δ ∧ ∀ ζ u, dist (q u) 1 ≤ r → d2 (m (ζ * u)) (m ζ) ≤ e ζ

structure FineOn (q : Onto Z Z') (j : ℕ) (m : Z → L.SubspaceFlag) : Prop extends IsMarking j (log j) m where
  steady : IsAlmostTranslationInvariantOn q (exp (-j)) (exp (-√j)) m

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : SlidingFunctions.Tower D Z)

class LieValues : Prop where
  norm {Z' : Flow} [Linear Z'] (q : Onto Z Z') : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ m, FineOn q j m →
    ∃ a, ∀ t, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ ε j
  crossing {Z' : Flow} [Linear Z'] (q : Onto Z Z') : ∀ᶠ j : ℕ in atTop, ∀ m, FineOn q j m → ∀ t, ∀ h ∈ Icc (j : ℝ)⁻¹ j, ∀ ε ≥ (j : ℝ)⁻¹,
    ∀ ξ ≥ log j ^ 2, (∀ ξ' ≥ ξ, ∃ᶠ P in atTop, ∫ z in unitBand Z ξ',
      ∫ ω, flagDist ω.2 (D.thick (4 * h) (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) ∂window D 1 P ≤ ε) →
    ∀ p : Nat.Primes, (∀ u ∈ T.inertia p, q u = 1) → ∀ k : ℕ, ∫ z in unitBand Z ξ,
      ∫ v, flagDist v (D.thick h (Z.pos z - t) (p, v)) (T.avg m t z) (T.avg m t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤ 100 * ε
  thin {Z' : Flow} [Linear Z'] (q : Onto Z Z') (A : ℕ) : ∃ C : ℕ, ∀ᶠ j : ℕ in atTop, ∀ m, FineOn q j m → ∀ t, ∀ ξ ≥ log j ^ 2,
    ∀ p : Nat.Primes, (∀ u ∈ T.inertia p, q u = 1) → ∀ k : ℕ, ∫ z in unitBand Z ξ,
      ∫ v, rampDist v (D.thick ((j : ℝ) ^ C)⁻¹ (Z.pos z - t) (p, v)) (T.avg m t z) (T.avg m t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤ ((j : ℝ) ^ A)⁻¹
  pairing {Z' : Flow} [Linear Z'] (q : Onto Z Z') : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ m, FineOn q j m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) →
    y.mean = 0 → y.MomentLE j → ∃ a, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |pair (T.avg m t z) y - a| ≤ ε j
  midpoint {Z' : Flow} [Linear Z'] (q : Onto Z Z') : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ m, FineOn q j m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) →
    y.mean = 0 → y.MomentLE j → ∀ h ∈ Icc (j : ℝ)⁻¹ j, ∃ a, ∀ ξ ≥ log j ^ 2, ∀ P ≥ log j ^ 2, ∫ z in unitBand Z ξ,
      |(∫ ω, midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) y ∂window D 1 P) - a| ≤ ε j

class LieThickStripFlagValues : Prop where
  thick (G ξ₀ x : ℝ) : ∃ C, ∀ ε > 0, ∃ δ > 0, ∀ᶠ B : ℕ in atTop, ∀ (Z' : Flow) [Linear Z'] (q : Onto Z Z'), ∀ᶠ j : ℕ in atTop, ∀ m, IsMarking B ξ₀ m →
    IsAlmostTranslationInvariantOn q (exp (-j)) (exp (-√j)) m → ∀ t, (∀ z, log j ^ 2 / 2 ≤ Z.pos z → ‖T.avg m t z‖ ≤ G) → ∀ S : Set Site, S.Countable →
    ∀ p : Nat.Primes, (∀ u ∈ T.inertia p, q u = 1) → ∀ᵐ v ∂placesOver D p, ∀ k : ℕ, log j ^ 2 ≤ k * log p → ∀ P₀ ≥ log j ^ 2, ∀ P ≥ log j ^ 2,
      volume {z ∈ unitBand Z x | ¬∃ Λ, T.IsValue (T.avg m t) S G C (B ^ 36) δ ε t P₀ P v z (z * T.θ (p, v) ^ k) Λ} ≤ .ofReal ε
  settles (B ξ₀ x : ℝ) {Z' : Flow} [Linear Z'] (q : Onto Z Z') : ∀ h > 0, ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∀ m, IsMarking B ξ₀ m →
    IsAlmostTranslationInvariantOn q (exp (-j)) (exp (-√j)) m → ∀ (t) (S : Set Site), S.Countable → ∀ P ≥ log j ^ 2,
      SlidingFunctions.Cells.Nearly (SlidingFunctions.Cells.onBand Z x) ε fun z => ∀ y, IsConstant S B y → ∃ r,
        SlidingFunctions.Cells.Nearly (window D 1 P) ε fun ω => |response ω.2 (D.thick h (Z.pos z - t) ω) y (T.avg m t (z * T.θ ω)) - r| ≤ ε

end FiniteCoverTheory
