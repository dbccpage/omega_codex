import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.Statement

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

def isLogDerivations (S : gaussFieldSetting p CC) (D : Fin S.g → CC → CC) : Prop :=
  ∀ i, (∀ a ∈ S.FF, D i a ∈ S.FF) ∧
    (∀ a ∈ S.FF, ∀ b ∈ S.FF, D i (a + b) = D i a + D i b) ∧
    (∀ a ∈ S.FF, ∀ b ∈ S.FF, D i (a * b) = a * D i b + b * D i a) ∧
    (∀ a ∈ S.C', D i a = 0) ∧
    (∀ j, D i (S.y j) = if i = j then S.y j else 0) ∧
    ∃ M : ℝ, ∀ a ∈ S.FF0, ‖a‖ ≤ 1 → ‖D i a‖ ≤ M

def kummerLogDerivCoboundaryAt (S : gaussFieldSetting p CC) : Prop :=
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (D : Fin S.g → CC → CC) (f : CC) (rf : ℕ → CC) (κf : isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ → isLogDerivations S D → f ∈ S.FF → f ≠ 0 →
    isCompatiblePowRoots p f rf → isKummerMap S.FF ε rf κf →
    ∃ u : CC, ∀ σ : isometricAutFixing S.FF,
      S.zp (κf σ) - ∑ i, (D i f / f) * S.zp (κ i σ) = σ.1 u - u

def kummerLogDerivCoboundary.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC), kummerLogDerivCoboundaryAt S

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
