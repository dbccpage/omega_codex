import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.GroupRingStatement

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology

noncomputable section

open Classical

variable (p : ℕ) [Fact p.Prime]

def integralMatrixIndicatorIdentity : Prop :=
  ∀ (h : ℕ) (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) →
  ∀ (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]),
    (∀ σ ∈ H, ∀ τ ∈ H, a (σ * τ) = a τ * a σ) → a 1 = 1 →
    (∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H →
      ∀ i j, (p : ℤ_[p]) ^ k ∣ a σ i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j) →
  ∀ n0 : Fin h → ℕ,
    ∃ (H' : Subgroup (padicInertiaSubgroup p)) (c : ℕ) (C : ℝ), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ H ∧
      ∀ ν : ℕ, ∃ lam x : ℕ → ℂ_[p], Tendsto lam atTop (𝓝 0) ∧ (∀ k, ‖lam k‖ ≤ C) ∧
        (∀ k, ‖x k‖ ≤ C) ∧
        (∀ k, ∀ σ ∈ H', cyclotomicCongrOne p (ν + c) σ →
          matrixActZMod p ν (a σ) (fun i => (n0 i : ZMod (p ^ ν))) = (fun i => (n0 i : ZMod (p ^ ν))) →
          σ • x k = x k) ∧
        ∀ τ ∈ H', cyclotomicCongrOne p (ν + c) τ →
          ∑' k, lam k * τ • x k =
            if matrixActZMod p ν (a τ) (fun i => (n0 i : ZMod (p ^ ν))) =
              (fun i => (n0 i : ZMod (p ^ ν))) then 1 else 0

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
