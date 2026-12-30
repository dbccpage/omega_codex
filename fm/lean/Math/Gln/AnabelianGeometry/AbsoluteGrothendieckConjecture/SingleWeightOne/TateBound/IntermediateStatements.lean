import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Statement.Defs

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section

open Classical

variable (p : ℕ) [Fact p.Prime]

def cyclotomicCongrOne (ν : ℕ) (σ : padicInertiaSubgroup p) : Prop :=
  ‖((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ))

def repCongrOne {H : Subgroup (padicInertiaSubgroup p)} {r : ℕ}
    (ρ : H →* ((Fin r → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p]))) (ν : ℕ) (σ : padicInertiaSubgroup p) : Prop :=
  ∃ h : σ ∈ H, ∀ v i, ‖(ρ ⟨σ, h⟩ v - v) i‖ ≤ (p : ℝ) ^ (-(ν : ℤ))

def tateBoundTrivialRep : Prop :=
  ∀ H' : Subgroup (padicInertiaSubgroup p), IsOpen (H' : Set (padicInertiaSubgroup p)) → ∃ cT : ℝ, ∀ (ν : ℕ) (o : ℂ_[p])
    (ε : ℝ), (∀ σ ∈ H', cyclotomicCongrOne p ν σ →
      ‖(rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) * σ • o - o‖ ≤ ε) →
    ‖o‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * ε

def indicatorSumIdentity : Prop :=
  ∀ (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) →
  ∀ (r : ℕ) (ρ : H →* ((Fin r → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p]))),
    (∀ v, Continuous fun σ : H => ρ σ v) →
    ∃ (H' : Subgroup (padicInertiaSubgroup p)) (c : ℕ) (C : ℝ), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ H ∧
      ∀ ν : ℕ, ∃ lam x : ℕ → ℂ_[p], Tendsto lam atTop (𝓝 0) ∧ (∀ k, ‖lam k‖ ≤ C) ∧
        (∀ k, ‖x k‖ ≤ C) ∧
        (∀ k, ∀ σ ∈ H', cyclotomicCongrOne p (ν + c) σ → repCongrOne p ρ ν σ → σ • x k = x k) ∧
        ∀ τ ∈ H', cyclotomicCongrOne p (ν + c) τ →
          ∑' k, lam k * τ • x k = if repCongrOne p ρ ν τ then 1 else 0

def identityOfEquivariantVectors : Prop :=
  ∀ (Gs : Subgroup (padicInertiaSubgroup p)) (B : Type) [MulAction Gs B] (a : B) (lam : ℕ → ℂ_[p])
    (q : ℕ → B → ℂ_[p]), (∀ k (τ : Gs) b, q k (τ • b) = (τ : padicInertiaSubgroup p) • q k b) →
    (∀ b, Summable fun k => lam k * q k b) →
    (∀ b, ∑' k, lam k * q k b = if b = a then 1 else 0) →
    ∀ τ : Gs, Summable (fun k => lam k * (τ : padicInertiaSubgroup p) • q k a) →
      ∑' k, lam k * (τ : padicInertiaSubgroup p) • q k a = if τ • a = a then 1 else 0

def tateBoundForRep : Prop :=
  ∀ (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) →
  ∀ (r : ℕ) (ρ : H →* ((Fin r → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p]))),
    (∀ v, Continuous fun σ : H => ρ σ v) →
    ∃ cT : ℝ, ∀ (ν : ℕ) (o : ℂ_[p]) (ε : ℝ),
      (∀ σ : H, (∀ v i, ‖(ρ σ v - v) i‖ ≤ (p : ℝ) ^ (-(ν : ℤ))) →
        ‖((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
        ‖(rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) * (σ : padicInertiaSubgroup p) • o - o‖ ≤ ε) →
      ‖o‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * ε

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
