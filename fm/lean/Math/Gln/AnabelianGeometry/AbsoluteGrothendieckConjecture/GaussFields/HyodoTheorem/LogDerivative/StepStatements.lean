import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CochainBounds.Statement

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

def gaussRationalFunctionField (S : gaussFieldSetting p CC) : Subfield CC :=
  Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y)

def kummerLogDerivApproxAt (S : gaussFieldSetting p CC) : Prop :=
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (D : Fin S.g → CC → CC) (f : CC) (rf : ℕ → CC) (κf : isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ → isLogDerivations S D → f ∈ S.FF → f ≠ 0 →
    isCompatiblePowRoots p f rf → isKummerMap S.FF ε rf κf →
    ∀ k : ℕ, ∃ u : CC, ∀ σ : isometricAutFixing S.FF,
      ‖S.zp (κf σ) - ∑ i, (D i f / f) * S.zp (κ i σ) - (σ.1 u - u)‖ ≤ (p : ℝ) ^ (-(k : ℝ))

def kummerLogDerivAlgebraicUnitAt (S : gaussFieldSetting p CC) : Prop :=
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (D : Fin S.g → CC → CC) (f : CC) (rf : ℕ → CC) (κf : isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ → isLogDerivations S D → f ∈ S.FF → isAlgebraicOverSubfield (gaussRationalFunctionField S) f → ‖f‖ = 1 →
    isCompatiblePowRoots p f rf → isKummerMap S.FF ε rf κf →
    ∃ u : CC, ∀ σ : isometricAutFixing S.FF,
      S.zp (κf σ) - ∑ i, (D i f / f) * S.zp (κ i σ) = σ.1 u - u

def valueGroupEqConstantsAt (S : gaussFieldSetting p CC) : Prop :=
  ∀ f ∈ S.FF, f ≠ 0 → ∃ l ∈ S.C', ‖f‖ = ‖l‖

def algebraicElementsDenseAt (S : gaussFieldSetting p CC) : Prop :=
  ∀ f ∈ S.FF, ∀ e : ℝ, 0 < e → ∃ f' ∈ S.FF, isAlgebraicOverSubfield (gaussRationalFunctionField S) f' ∧ ‖f - f'‖ ≤ e

def kummerMapNearOneVanishesAt (S : gaussFieldSetting p CC) : Prop :=
  ∀ (ε : ℕ → CC) (k : ℕ) (w : CC) (rh : ℕ → CC) (κh : isometricAutFixing S.FF → ℤ_[p]),
    isCompatibleRootsOfUnity p ε → w ∈ S.FF → ‖w‖ < (p : ℝ) ^ (-(2 * k : ℝ)) →
    isCompatiblePowRoots p (1 + w) rh → isKummerMap S.FF ε rh κh →
    ∀ σ : isometricAutFixing S.FF, PadicInt.toZModPow k (κh σ) = 0

def logDerivationNormBoundAt (S : gaussFieldSetting p CC) : Prop :=
  ∀ (D : Fin S.g → CC → CC), isLogDerivations S D → ∀ w ∈ S.FF, ∀ i, ‖D i w‖ ≤ ‖S.de‖⁻¹ ^ 3 * ‖w‖

def kummerLogDerivOfAxLemma.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
    axLemmaBaseField S → kummerLogDerivCoboundaryAt S

def kummerLogDerivApprox.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
    kummerLogDerivApproxAt S

def kummerLogDerivAlgebraicUnit.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
    kummerLogDerivAlgebraicUnitAt S

def valueGroupDensityAndBounds.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
    valueGroupEqConstantsAt S ∧ algebraicElementsDenseAt S ∧ kummerMapNearOneVanishesAt S ∧ logDerivationNormBoundAt S

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
