import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.Statement

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

def kummerDataExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
    (∃ ε : ℕ → CC, isCompatibleRootsOfUnity p ε) ∧
    (∀ a : CC, ∃ r : ℕ → CC, isCompatiblePowRoots p a r) ∧
    (∀ ε : ℕ → CC, isCompatibleRootsOfUnity p ε → ∀ a ∈ S.FF, a ≠ 0 → ∀ r : ℕ → CC, isCompatiblePowRoots p a r →
      ∃ κ : isometricAutFixing S.FF → ℤ_[p], isKummerMap S.FF ε r κ) ∧
    ∃ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
      isKummerData S ε r κ

def logDerivationsExist : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
    ∃ D : Fin S.g → CC → CC, isLogDerivations S D

def logDerivationsExistOfMemBase : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
    S.x ∈ S.FF0 → ∃ D : Fin S.g → CC → CC, isLogDerivations S D

end AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

end
