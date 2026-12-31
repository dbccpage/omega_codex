import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.Statement

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

def cupCoefficientMatrix (S : gaussFieldSetting p CC) {h k : ℕ} (m c : ℕ) (ψ : Fin h → Fin h → ZMod (p ^ k))
    (β : Fin h → Fin S.g → CC) (j j' : Fin S.g) : CC :=
  (m : CC) * (p : CC) ^ (2 * c) *
    ∑ i, ∑ l, if l < i then ((ψ i l).val : CC) * β i j * β l j' else 0

def cupCoefficientBoundAt (S : gaussFieldSetting p CC) : Prop :=
  cupSymmetryBoundAt S → ∃ m0 : ℕ, p ^ m0 ≤ S.F.natDegree ∧
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ →
    ∀ (h k m c : ℕ) (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (β : Fin h → Fin S.g → CC)
      (u : Fin h → CC) (ψ : Fin h → Fin h → ZMod (p ^ k)) (n : isometricAutFixing S.FF → ZMod (p ^ k)),
      (∀ i (σ τ : isometricAutFixing S.FF), P i (σ * τ) = P i σ + P i τ) →
      (∀ i, factorsThroughFiniteQuotient S.FF (fun σ => PadicInt.toZModPow k (P i σ))) →
      (∀ i j, β i j ∈ S.FF ∧ ‖(p : CC) ^ c * β i j‖ ≤ 1) →
      (∀ i, ‖(p : CC) ^ c * u i‖ ≤ 1) →
      (∀ i (σ : isometricAutFixing S.FF), S.zp (P i σ) = ∑ j, β i j * S.zp (κ j σ) + (σ.1 (u i) - u i)) →
      factorsThroughFiniteQuotient S.FF n →
      (∀ σ τ : isometricAutFixing S.FF, n τ - n (σ * τ) + n σ =
        (m : ZMod (p ^ k)) * ∑ i, ∑ l, if l < i then
          ψ i l * PadicInt.toZModPow k (P i σ) * PadicInt.toZModPow k (P l τ) else 0) →
      ∀ j j', ‖S.de * (p : CC) ^ (3 + 2 * m0) *
        (cupCoefficientMatrix S m c ψ β j j' - cupCoefficientMatrix S m c ψ β j' j)‖ ≤ (p : ℝ) ^ (-(k : ℝ))

def cupCoefficientBoundKummerAt (S : gaussFieldSetting p CC) : Prop :=
  cupSymmetryBoundAt S → ∃ m0 : ℕ, p ^ m0 ≤ S.F.natDegree ∧
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ →
    ∀ (h k m c : ℕ) (f : Fin h → CC) (rf : Fin h → ℕ → CC)
      (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (β : Fin h → Fin S.g → CC) (u : Fin h → CC)
      (ψ : Fin h → Fin h → ZMod (p ^ k)) (n : isometricAutFixing S.FF → ZMod (p ^ k)),
      (∀ i, f i ∈ S.FF ∧ f i ≠ 0) →
      (∀ i, isCompatiblePowRoots p (f i) (rf i) ∧ isKummerMap S.FF ε (rf i) (P i)) →
      (∀ i j, β i j ∈ S.FF ∧ ‖(p : CC) ^ c * β i j‖ ≤ 1) →
      (∀ i, ‖(p : CC) ^ c * u i‖ ≤ 1) →
      (∀ i (σ : isometricAutFixing S.FF), S.zp (P i σ) = ∑ j, β i j * S.zp (κ j σ) + (σ.1 (u i) - u i)) →
      factorsThroughFiniteQuotient S.FF n →
      (∀ σ τ : isometricAutFixing S.FF, n τ - n (σ * τ) + n σ =
        (m : ZMod (p ^ k)) * ∑ i, ∑ l, if l < i then
          ψ i l * PadicInt.toZModPow k (P i σ) * PadicInt.toZModPow k (P l τ) else 0) →
      ∀ j j', ‖S.de * (p : CC) ^ (3 + 2 * m0) *
        (cupCoefficientMatrix S m c ψ β j j' - cupCoefficientMatrix S m c ψ β j' j)‖ ≤ (p : ℝ) ^ (-(k : ℝ))

def cupCoefficientBound.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
    cupCoefficientBoundAt S

def cupCoefficientBoundKummer.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
    cupCoefficientBoundKummerAt S

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
