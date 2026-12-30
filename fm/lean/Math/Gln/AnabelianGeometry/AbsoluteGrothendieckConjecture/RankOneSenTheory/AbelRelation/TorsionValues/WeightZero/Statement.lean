import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.Statement

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def padicLogLimit (x : ℂ_[p]) : ℂ_[p] :=
  limUnder atTop fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * (x ^ (p ^ k) - 1)

def padicLogDiscProperties : Prop :=
  p ≠ 2 →
    (∀ x : ℂ_[p], ‖x - 1‖ ≤ (p : ℝ)⁻¹ →
      Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * (x ^ (p ^ k) - 1)) atTop
        (𝓝 (padicLogLimit p x))) ∧
    (∀ x : ℂ_[p], ‖x - 1‖ ≤ (p : ℝ)⁻¹ → ‖padicLogLimit p x‖ = ‖x - 1‖) ∧
    (∀ x y : ℂ_[p], ‖x - 1‖ ≤ (p : ℝ)⁻¹ → ‖y - 1‖ ≤ (p : ℝ)⁻¹ →
      padicLogLimit p (x * y) = padicLogLimit p x + padicLogLimit p y)

def kerFixedWeightZeroCoboundary : Prop :=
  p ≠ 2 → ∀ (H : Subgroup (padicInertiaSubgroup p)) (ψ : padicInertiaSubgroup p → ℂ_[p]),
    IsOpen (H : Set (padicInertiaSubgroup p)) → ContinuousOn ψ H →
    (∀ σ ∈ H, ∀ τ ∈ H, ψ (σ * τ) = ψ σ + σ • ψ τ) →
    (∀ σ ∈ H, inertiaCyclotomicCharVal p σ = 1 → ψ σ = 0) →
    (∀ σ ∈ H, isFixedBySubgroup p (cyclotomicCharKer p) (ψ σ)) →
    Tendsto (fun σ => ‖((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * ψ σ‖)
      (𝓝[{σ | σ ∈ H ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 0) →
    ∃ (y : ℂ_[p]) (Z : Subgroup (padicInertiaSubgroup p)), IsOpen (Z : Set (padicInertiaSubgroup p)) ∧ Z ≤ H ∧
      ∀ σ ∈ Z, ψ σ = σ • y - y

def weightZeroCoboundary : Prop :=
  p ≠ 2 → ∀ (H : Subgroup (padicInertiaSubgroup p)) (ψ : padicInertiaSubgroup p → ℂ_[p]),
    IsOpen (H : Set (padicInertiaSubgroup p)) → ContinuousOn ψ H →
    (∀ σ ∈ H, ∀ τ ∈ H, ψ (σ * τ) = ψ σ + σ • ψ τ) →
    (∀ σ ∈ H, inertiaCyclotomicCharVal p σ = 1 → ψ σ = 0) →
    Tendsto (fun σ => ‖((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * ψ σ‖)
      (𝓝[{σ | σ ∈ H ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 0) →
    ∃ (y : ℂ_[p]) (Z : Subgroup (padicInertiaSubgroup p)), IsOpen (Z : Set (padicInertiaSubgroup p)) ∧ Z ≤ H ∧
      ∀ σ ∈ Z, ψ σ = σ • y - y

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
