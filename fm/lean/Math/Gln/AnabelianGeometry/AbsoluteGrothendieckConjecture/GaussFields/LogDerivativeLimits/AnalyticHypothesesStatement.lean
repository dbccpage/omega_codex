import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.WeakerHypothesesStatement

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]

def analyticKummerDerivationHypotheses (S : gaussFieldSetting p CC) (ε : ℕ → CC) (r : Fin S.g → ℕ → CC)
    (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (D : Fin S.g → CC → CC) : Prop :=
  isKummerData S ε r κ ∧ isLogDerivations S D ∧
  (∀ ε' r' κ', isKummerData S ε' r' κ' → axLemmaTowerLimit S r' κ' ∧ hasAlmostSurjectiveTrace S κ') ∧
  axLemmaBaseField S ∧ kummerLogDerivApproxAt S

def logDerivLimitTheoremAnalytic : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (D : Fin S.g → CC → CC) (h : ℕ) (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC)
    (rf : Fin h → ℕ → ℕ → CC) (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p])
    (w : Fin S.g → Fin h → CC),
    analyticKummerDerivationHypotheses S ε r κ D → isKummerApproxData S ε P f rf ka w → logDerivLimitConclusion S D P f w

end AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

end
