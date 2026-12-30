import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

def DerivationKernelConstants : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (D : Fin S.g → CC → CC), isLogDerivations S D → ∀ v ∈ S.FF, (∀ j, D j v = 0) → v ∈ S.C'

def TateTwistH1VanishingCp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V : Subgroup (padicInertiaSubgroup p)) (m : ℤ) (c : padicInertiaSubgroup p → ℂ_[p]),
    3 ≤ p → IsOpen (V : Set (padicInertiaSubgroup p)) → m ≠ 0 → ContinuousOn c V →
    (∀ u ∈ V, ∀ u' ∈ V,
      c (u * u') = c u + zc p ((inertiaCyclotomicChar p u ^ m : ℤ_[p]ˣ) : ℤ_[p]) * u • c u') →
    ∃ y : ℂ_[p], ∀ u ∈ V, c u = zc p ((inertiaCyclotomicChar p u ^ m : ℤ_[p]ˣ) : ℤ_[p]) * u • y - y

def TateTwistH1VanishingCompletion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC) (A : GaussFieldArithmeticForm S)
    (res : isometricAutFixing A.H →* A.U) (V : Subgroup (padicInertiaSubgroup p)) (m : ℤ) (c : padicInertiaSubgroup p → CC),
    3 ≤ p → IsRes A res → IsOpen (V : Set (padicInertiaSubgroup p)) →
    (∀ u ∈ V, ∃ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) = u) → m ≠ 0 → ContinuousOn c V →
    (∀ u ∈ V, c u ∈ S.FF) →
    (∀ σ τ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) ∈ V → (res τ : padicInertiaSubgroup p) ∈ V →
      c (res σ * res τ) = c (res σ) +
        S.zp ((inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p) ^ m : ℤ_[p]ˣ) : ℤ_[p]) * σ.1 (c (res τ))) →
    ∃ y ∈ S.FF, ∀ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) ∈ V →
      c (res σ) = S.zp ((inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p) ^ m : ℤ_[p]ˣ) : ℤ_[p]) * σ.1 y - y

end AbsoluteGrothendieck.GaussFieldAbelConverse

end
