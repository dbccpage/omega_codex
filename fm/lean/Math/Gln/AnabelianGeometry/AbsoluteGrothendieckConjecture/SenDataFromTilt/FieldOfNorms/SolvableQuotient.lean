import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.ChainToFixer

namespace AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch

noncomputable section

attribute [-instance] UniformSpace.Completion.instSMul

variable (p : ℕ) [Fact p.Prime]

def existsSolvableQuotient : Prop :=
  ∀ H1 : Subgroup (baseGaloisGroup p), IsOpen (H1 : Set (baseGaloisGroup p)) →
    ∃ (M : Set ℂ_[p]) (N : Subgroup (baseGaloisGroup p)) (r : ℕ) (K : ℕ → Subgroup (baseGaloisGroup p)),
      (∀ g, g ∈ N ↔ g ∈ cyclotomicCharKer p ∧ ∀ y ∈ M, g • y = y) ∧ N ≤ H1 ∧
      (∃ S : Finset (baseGaloisGroup p), ∀ g ∈ cyclotomicCharKer p, ∃ s ∈ S, s⁻¹ * g ∈ N) ∧
      K 0 = cyclotomicCharKer p ∧ K r = N ∧
      ∀ j < r, K (j + 1) ≤ K j ∧ ∀ a ∈ K j, ∀ b ∈ K j, a * b * a⁻¹ * b⁻¹ ∈ K (j + 1)

end

end AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
