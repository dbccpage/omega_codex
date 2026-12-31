import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.TwoSidedSeries.Defs
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
namespace ArtinGalois.CyclotomicKernelCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def gaussNormTermCp (m : ℕ) (c : ℤ → ℂ_[p]) (i : ℤ) : ℝ := ‖c i‖ * (p : ℝ) ^ (-(i : ℝ) / (p : ℝ) ^ m)

def IsCo (m : ℕ) (c : ℤ → ℂ_[p]) : Prop := (∀ i, gaussNormTermCp m c i ≤ 1) ∧ Tendsto (gaussNormTermCp m c) cofinite (𝓝 0)

def IsPMultipleIntegralSeries (m : ℕ) (c : ℤ → ℂ_[p]) : Prop := IsCo m fun i => c i / (p : ℂ_[p])

def mulC (a b : ℤ → ℂ_[p]) (n : ℤ) : ℂ_[p] := ∑' i, a i * b (n - i)

def twistedTwoSidedSeriesAction (u : ℤ) (g : Γ p) (c : ℤ → ℂ_[p]) : ℤ → ℂ_[p] :=
  mulC (fun k => ((bin ((u : ℤ_[p]) * logCyclotomicInt₂ g) k : Qp p) : ℂ_[p])) fun i => σC g (c i)

def varpi (m : ℕ) : ℤ → ℂ_[p] := fun i => if i = 3 * (p : ℤ) ^ (m - 1) then 1 else 0

def CircleC : Prop :=
  ∀ (f : ℕ) (H : Subgroup (Γ p)), 7 ≤ p → 0 < f → IsExt f H → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ u : ℤ, (u = 1 ∨ u = -1) →
    (∀ x, IsCo m x → (∀ g ∈ H, IsPMultipleIntegralSeries m (twistedTwoSidedSeriesAction u g x - x)) → IsPMultipleIntegralSeries m (mulC (varpi m) x)) ∧
    ∀ c : Γ p → ℤ → ℂ_[p], (∀ g ∈ H, IsCo m (c g)) →
      (∀ a ∈ H, ∀ b ∈ H, IsPMultipleIntegralSeries m (c (a * b) - c a - twistedTwoSidedSeriesAction u a (c b))) →
      (∀ g₀ ∈ H, ∀ᶠ g in 𝓝[(H : Set (Γ p))] g₀, IsPMultipleIntegralSeries m (c g - c g₀)) →
        ∃ y, IsCo m y ∧ ∀ g ∈ H, IsPMultipleIntegralSeries m (mulC (varpi m) (c g) - (twistedTwoSidedSeriesAction u g y - y))

def CocycleOperationOfCircle : Prop := (∀ (q : ℕ) [Fact q.Prime], @CircleC q _) → ∀ (q : ℕ) [Fact q.Prime], @TwoSidedCocycleOperation q _
end
end ArtinGalois.CyclotomicKernelCohomology
