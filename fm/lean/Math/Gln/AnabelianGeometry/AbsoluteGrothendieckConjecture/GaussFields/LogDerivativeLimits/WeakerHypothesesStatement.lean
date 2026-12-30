import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.StepStatements

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]

def reducedKummerDerivationHypotheses (S : gaussFieldSetting p CC) (ε : ℕ → CC) (r : Fin S.g → ℕ → CC)
    (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (D : Fin S.g → CC → CC) : Prop :=
  isKummerData S ε r κ ∧ isLogDerivations S D ∧
  (∀ j, ∀ a ∈ S.FF, ‖S.de ^ 3 * D j a‖ ≤ ‖a‖) ∧
  (∀ j l, ∀ a ∈ S.FF, D j (D l a) = D l (D j a)) ∧
  (∀ ε' r' κ', isKummerData S ε' r' κ' → axLemmaTowerLimit S r' κ' ∧ hasAlmostSurjectiveTrace S κ') ∧
  axLemmaBaseField S ∧ kummerLogDerivApproxAt S

def logDerivLimitConclusion (S : gaussFieldSetting p CC) (D : Fin S.g → CC → CC) {h : ℕ}
    (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC) (w : Fin S.g → Fin h → CC) : Prop :=
  (∃ la : Fin h → Fin S.g → CC, (∀ i j, la i j ∈ S.FF) ∧ isLogDerivLimit D f la) ∧
  ∀ la : Fin h → Fin S.g → CC, isLogDerivLimit D f la →
    (∀ i j l, D l (la i j) = D j (la i l)) ∧
    (linearCombinationApproxCoboundary S P w → ∀ j, ∑ i, gaussLinearCombination S w i * la i j = 0) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ ψ : Fin h → Fin h → ℤ_[p], cupIsCoboundaryModPow S P m ψ → ∀ j j',
      ∑ i, ∑ l, (if l < i then S.zp (ψ i l) * (la i j * la l j' - la i j' * la l j)
        else 0) = 0) ∧
    (linearCombinationApproxCoboundary S P w → ∀ (m : ℕ), 1 ≤ m →
      (∀ i0 l0 : Fin h, l0 < i0 → cupIsCoboundaryModPow S P m (elementaryPadicMatrix i0 l0)) →
      ∀ (d : ℕ) (hg : S.g = d + 1), closedFormVanishingWedge S D w la d hg)

def logDerivLimitTheoremReduced : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (D : Fin S.g → CC → CC) (h : ℕ) (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC)
    (rf : Fin h → ℕ → ℕ → CC) (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p])
    (w : Fin S.g → Fin h → CC),
    reducedKummerDerivationHypotheses S ε r κ D → isKummerApproxData S ε P f rf ka w → logDerivLimitConclusion S D P f w

end AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

end
