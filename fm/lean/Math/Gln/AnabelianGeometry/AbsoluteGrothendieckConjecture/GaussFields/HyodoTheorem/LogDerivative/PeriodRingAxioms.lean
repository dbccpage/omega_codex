import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.Statement

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

universe u

variable {p : ℕ} [Fact p.Prime] {CC : Type u} [NontriviallyNormedField CC]

def hasAinfModXiSqData (S : gaussFieldSetting p CC) (ε : ℕ → CC) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (θ : A →+* CC) (ξ b : A) (α : isometricAutFixing S.FF → A →+* A),
    θ ξ = 0 ∧ θ b ≠ 0 ∧
    (∀ x y : A, ξ * x = ξ * y ↔ θ x = θ y) ∧
    (∀ x : A, θ x = 0 → ∃ a, x = ξ * a) ∧
    (∀ σ x, θ (α σ x) = σ.1 (θ x)) ∧
    (∀ σ, α σ ξ = ξ) ∧ (∀ σ, α σ (ξ * b) = ξ * b) ∧
    ∀ (a : CC) (ra : ℕ → CC) (κa : isometricAutFixing S.FF → ℤ_[p]), ‖a‖ ≤ 1 →
      isCompatiblePowRoots p a ra → isKummerMap S.FF ε ra κa →
      ∃ T : A, θ T = a ∧ ∀ σ, ∃ B : A, α σ T - T = ξ * B ∧ θ B = S.zp (κa σ) * θ b * a

def ainfModXiSqDataExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC) (ε : ℕ → CC),
    isCompatibleRootsOfUnity p ε → hasAinfModXiSqData S ε

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
