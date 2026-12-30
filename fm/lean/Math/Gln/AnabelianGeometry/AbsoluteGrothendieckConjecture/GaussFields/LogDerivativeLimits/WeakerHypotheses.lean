import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.WeakerHypothesesStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.FromApproximation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.Main

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.KummerTowerAverages

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem kummerDerivationHypotheses_of_B {S : gaussFieldSetting p CC} {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
    {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} {D : Fin S.g → CC → CC} (hB : reducedKummerDerivationHypotheses S ε r κ D) :
    kummerDerivationHypotheses S ε r κ D := by
  obtain ⟨hK, hD, hbd, hcomm, hAx, hAxF, hL12a⟩ := hB
  exact ⟨hK, hD, hbd, hcomm,
    gaussFieldSetting_de_ne_zero S,
    isClosed_FF S,
    R6_thm S,
    hAx, hAxF,
    kummerLogDerivCoboundary_of_approx S hAxF hL12a⟩

theorem logDerivLimitTheoremReduced_thm : logDerivLimitTheoremReduced := by
  intro p _ CC _ _ _ _ _ S ε r κ D h P f rf ka w hB hd
  exact logDerivLimitTheorem_thm p CC S ε r κ D h P f rf ka w (kummerDerivationHypotheses_of_B hB) hd

end AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

end
