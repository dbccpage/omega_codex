import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.TwoSidedSeries.CyclotomicKernel
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
namespace ArtinGalois.CyclotomicKernelCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def varpiH (m : ℕ) : ℤ → ℂ_[p] := fun i => if 2 * i + 1 = 3 * (p : ℤ) ^ (m - 1) then 1 else 0

def CircGam2 : Prop := (∀ (q : ℕ) [Fact q.Prime], @CircTr q _) →
  ∀ (f : ℕ) (H : Subgroup (Γ p)), 7 ≤ p → 0 < f → IsExt f H →
    (∀ g ∈ H, ∀ x : Qp p, x ^ p ^ 3 = 1 → g x = x) → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ u : ℤ, (u = 1 ∨ u = -1) →
    ∀ γ ∈ H, (∀ g ∈ H, ∃ x : ℤ_[p], logEps g = x * logEps γ) → logEps γ ≠ 0 →
      ∀ c, InL H c → Tendsto (gaussNormTermCp m c) cofinite (𝓝 0) → ∀ a : ℝ, VGe m c a →
        ∃ y, (InL H y ∧ Tendsto (gaussNormTermCp m y) cofinite (𝓝 0) ∧ twistedTwoSidedSeriesAction u γ y - y = c ∧
            VGe m y (a - 1 / ((p : ℝ) - 1) - 2 / (p : ℝ) ^ 3)) ∧
          ∀ y', InL H y' → Tendsto (gaussNormTermCp m y') cofinite (𝓝 0) → twistedTwoSidedSeriesAction u γ y' - y' = c → y' = y

def CircH2 : Prop := (∀ (q : ℕ) [Fact q.Prime], @CircTr q _) → (∀ (q : ℕ) [Fact q.Prime], @CircGam2 q _) →
  ∀ (f : ℕ) (H : Subgroup (Γ p)), 7 ≤ p → 0 < f → IsExt f H →
    (∀ g ∈ H, ∀ x : Qp p, x ^ p ^ 3 = 1 → g x = x) → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ u : ℤ, (u = 1 ∨ u = -1) →
    (∀ x, IsCo m x → (∀ g ∈ H, IsPMultipleIntegralSeries m (twistedTwoSidedSeriesAction u g x - x)) → IsPMultipleIntegralSeries m (mulC (varpiH m) x)) ∧
    ∀ c : Γ p → ℤ → ℂ_[p], (∀ g ∈ H, IsCo m (c g)) →
      (∀ a ∈ H, ∀ b ∈ H, IsPMultipleIntegralSeries m (c (a * b) - c a - twistedTwoSidedSeriesAction u a (c b))) →
      (∀ g₀ ∈ H, ∀ᶠ g in 𝓝[(H : Set (Γ p))] g₀, IsPMultipleIntegralSeries m (c g - c g₀)) →
        ∃ y, IsCo m y ∧ ∀ g ∈ H, IsPMultipleIntegralSeries m (mulC (varpiH m) (c g) - (twistedTwoSidedSeriesAction u g y - y))

def CircDesc2 : Prop := (∀ (q : ℕ) [Fact q.Prime], @CircH2 q _) → ∀ (q : ℕ) [Fact q.Prime], @CircleC q _
end
end ArtinGalois.CyclotomicKernelCohomology
