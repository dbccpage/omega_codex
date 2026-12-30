import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.TwoSidedSeries.Circle
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
namespace ArtinGalois.CyclotomicKernelCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def CyclotomicLogKernel (H : Subgroup (Γ p)) : Set (Γ p) := {g | g ∈ H ∧ logEps g = 0}

def InL (H : Subgroup (Γ p)) (c : ℤ → ℂ_[p]) : Prop :=
  ∀ i, c i ∈ closure ((fun x : Qp p => (x : ℂ_[p])) '' {x | ∀ g ∈ CyclotomicLogKernel H, g x = x})

def VGe (m : ℕ) (c : ℤ → ℂ_[p]) (a : ℝ) : Prop := ∀ i, gaussNormTermCp m c i ≤ (p : ℝ) ^ (-a)

def CircTr : Prop :=
  ∀ (f : ℕ) (H : Subgroup (Γ p)) (δ : ℝ), 7 ≤ p → 0 < f → IsExt f H → 0 < δ →
    (∀ g ∈ H, ∀ x : Qp p, x ^ p ^ 3 = 1 → g x = x) →
    ∀ H'' ≤ H, IsOpen (H'' : Set (Γ p)) → ∃ (b : ℂ_[p]) (S : Finset (Γ p)),
      ‖b‖ ≤ 1 ∧ (∀ g ∈ CyclotomicLogKernel H'', σC g b = b) ∧ (∀ s ∈ S, s ∈ CyclotomicLogKernel H) ∧
      (∀ g ∈ CyclotomicLogKernel H, ∃ s ∈ S, ∃ h ∈ CyclotomicLogKernel H'', g = s * h) ∧
      (∀ s ∈ S, ∀ s' ∈ S, (∃ h ∈ CyclotomicLogKernel H'', s = s' * h) → s = s') ∧
      (p : ℝ) ^ (-δ) ≤ ‖∑ s ∈ S, σC s b‖

def CircGam : Prop := (∀ (q : ℕ) [Fact q.Prime], @CircTr q _) →
  ∀ (f : ℕ) (H : Subgroup (Γ p)), 7 ≤ p → 0 < f → IsExt f H →
    (∀ g ∈ H, ∀ x : Qp p, x ^ p ^ 3 = 1 → g x = x) → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ u : ℤ, (u = 1 ∨ u = -1) →
    ∀ γ ∈ H, (∀ g ∈ H, ∃ x : ℤ_[p], logEps g = x * logEps γ) → logEps γ ≠ 0 →
      ∀ c, InL H c → Tendsto (gaussNormTermCp m c) cofinite (𝓝 0) → ∀ a : ℝ, VGe m c a →
        ∃ y, (InL H y ∧ Tendsto (gaussNormTermCp m y) cofinite (𝓝 0) ∧ twistedTwoSidedSeriesAction u γ y - y = c ∧ VGe m y (a - 2 / p)) ∧
          ∀ y', InL H y' → Tendsto (gaussNormTermCp m y') cofinite (𝓝 0) → twistedTwoSidedSeriesAction u γ y' - y' = c → y' = y

def CircleCohomologyTrivialModP : Prop := (∀ (q : ℕ) [Fact q.Prime], @CircTr q _) → (∀ (q : ℕ) [Fact q.Prime], @CircGam q _) →
  ∀ (f : ℕ) (H : Subgroup (Γ p)), 7 ≤ p → 0 < f → IsExt f H →
    (∀ g ∈ H, ∀ x : Qp p, x ^ p ^ 3 = 1 → g x = x) → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ u : ℤ, (u = 1 ∨ u = -1) →
    (∀ x, IsCo m x → (∀ g ∈ H, IsPMultipleIntegralSeries m (twistedTwoSidedSeriesAction u g x - x)) → IsPMultipleIntegralSeries m (mulC (varpi m) x)) ∧
    ∀ c : Γ p → ℤ → ℂ_[p], (∀ g ∈ H, IsCo m (c g)) →
      (∀ a ∈ H, ∀ b ∈ H, IsPMultipleIntegralSeries m (c (a * b) - c a - twistedTwoSidedSeriesAction u a (c b))) →
      (∀ g₀ ∈ H, ∀ᶠ g in 𝓝[(H : Set (Γ p))] g₀, IsPMultipleIntegralSeries m (c g - c g₀)) →
        ∃ y, IsCo m y ∧ ∀ g ∈ H, IsPMultipleIntegralSeries m (mulC (varpi m) (c g) - (twistedTwoSidedSeriesAction u g y - y))

def CircDesc : Prop := (∀ (q : ℕ) [Fact q.Prime], @CircleCohomologyTrivialModP q _) → ∀ (q : ℕ) [Fact q.Prime], @CircleC q _
end
end ArtinGalois.CyclotomicKernelCohomology
