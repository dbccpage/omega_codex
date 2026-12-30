import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.AnalyticHypothesesStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.WeakerHypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.LocalHypothesesStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.LocalHypotheses

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.KummerTowerAverages

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem reducedKummerDerivationHypotheses_of_C (hloc : logDerivationsBoundedCommuting) {S : gaussFieldSetting p CC} {ε : ℕ → CC}
    {r : Fin S.g → ℕ → CC} {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} {D : Fin S.g → CC → CC}
    (hC : analyticKummerDerivationHypotheses S ε r κ D) : reducedKummerDerivationHypotheses S ε r κ D := by
  obtain ⟨hK, hD, hAx, hAxF, hL12a⟩ := hC
  exact ⟨hK, hD,
    (hloc p CC S D hD).1,
    (hloc p CC S D hD).2.1,
    hAx, hAxF, hL12a⟩

theorem logDerivLimitTheoremAnalytic_of_local (hloc : logDerivationsBoundedCommuting) : logDerivLimitTheoremAnalytic := by
  intro p _ CC _ _ _ _ _ S ε r κ D h P f rf ka w hC hd
  exact logDerivLimitTheoremReduced_thm p CC S ε r κ D h P f rf ka w (reducedKummerDerivationHypotheses_of_C hloc hC) hd

theorem logDerivLimitTheoremAnalytic_thm : logDerivLimitTheoremAnalytic :=
  logDerivLimitTheoremAnalytic_of_local logDerivationsBoundedCommuting_thm

end AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

end
