import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.GaloisData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.SenOperatorTilt.Statement

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable (p : ℕ) [Fact (Nat.Prime p)]

def cocycleCoboundaryOnKerChi : Prop :=
  ∀ c : padicInertiaSubgroup p → ℤ_[p], (∀ σ τ, c (σ * τ) = c σ + inertiaCyclotomicCharVal p σ * c τ) →
    (∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), (p : ℤ_[p]) ^ k ∣ c σ) →
    ∃ x0 : ℂ_[p], ∀ σ ∈ cyclotomicCharKer p, (rankOneBaseCp p).ι (c σ) = x0 - σ • x0

def coboundaryOfZeroOnKerChi : Prop :=
  ∀ d : padicInertiaSubgroup p → ℂ_[p],
    (∀ σ τ, d (σ * τ) = d σ + (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • d τ) →
    (∀ σ ∈ cyclotomicCharKer p, d σ = 0) → Tendsto d (𝓝 1) (𝓝 0) →
    ∃ (y : ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      ∀ σ ∈ H, d σ = y - (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • y

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData
