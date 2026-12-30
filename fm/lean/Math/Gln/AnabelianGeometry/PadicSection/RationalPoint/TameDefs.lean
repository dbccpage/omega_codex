import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Products

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point.Tame
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Matrix Topology

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

structure IsRepOn {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G)
    (ρ : G → Matrix n n ℚ_[p]) : Prop where
  isOpen : IsOpen (H : Set G)
  continuousOn : ContinuousOn ρ H
  map_one : ρ 1 = 1
  map_mul : ∀ σ ∈ H, ∀ τ ∈ H, ρ (σ * τ) = ρ σ * ρ τ

def FixesTwist (ρ : padicInertiaSubgroup p → Matrix n n ℚ_[p]) (k : ℕ) (σ : padicInertiaSubgroup p) (v : n → ℂ_[p]) : Prop :=
  ((inertiaCyclotomicChar p σ : ℤ_[p]) : ℚ_[p]) ^ k •
    ((ρ σ).map (algebraMap ℚ_[p] ℂ_[p]) *ᵥ fun i => σ • v i) = v

def IsHodgeTate (ρ : padicInertiaSubgroup p → Matrix n n ℚ_[p]) : Prop :=
  Submodule.span ℂ_[p] {v | ∃ k ≤ 1, ∀ᶠ σ in 𝓝 1, FixesTwist ρ k σ v} = ⊤

def IsTameLimit (H : Subgroup (padicInertiaSubgroup p)) (ρ : padicInertiaSubgroup p → Matrix n n ℚ_[p]) : Prop :=
  ∀ η > (0 : ℝ), ∃ H' ≤ H, ∃ ρ' : padicInertiaSubgroup p → Matrix n n ℚ_[p], ¬ p ∣ H'.relIndex H ∧
    IsRepOn H' ρ' ∧ IsHodgeTate ρ' ∧ ∀ σ ∈ H', ∀ i j, ‖ρ' σ i j - ρ σ i j‖ ≤ η

theorem relIndex_dvd_index {G : Type} [Group G] (H N : Subgroup G) [N.Normal] :
    H.relIndex N ∣ H.index := by
  have h (X : Type) [MulAction G X] [MulAction.IsPretransitive G X] (x : X) :
      (MulAction.stabilizer G x).relIndex N ∣ Nat.card X :=
    (MulAction.index_stabilizer N x).dvd.trans
      ((MulAction.IsBlock.orbit_of_normal x).ncard_dvd_card (MulAction.nonempty_orbit _))
  have := h (G ⧸ H) (1 : G)
  rwa [MulAction.stabilizer_quotient] at this

end MainClauses.AnabelianReciprocity.PadicSection.Point.Tame
