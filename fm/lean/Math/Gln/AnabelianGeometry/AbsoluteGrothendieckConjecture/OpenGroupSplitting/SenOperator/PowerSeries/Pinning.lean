import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.SubstitutionDerivatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.ActionMatrixContinuity

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

section Defs

variable {p : ℕ} [Fact p.Prime]

theorem senPinning_iff_isSenOperatorAtRadius (d e : ℕ)
    (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))
    (r : ℝ) (H : Subgroup (padicInertiaSubgroup p)) {R : ℕ}
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
    (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) :
    isSenOperatorAtRadius₄ p d e act c th r H U T0 ↔
      isSenOperatorAtRadius (semilinearSeriesAction₂ p act) (senDerivation₂ p d e c th) r H (cocycleOverPadicComplex p U) T0 := Iff.rfl

end Defs

section Diff

variable {p : ℕ} [Fact p.Prime] {g : ℕ}
  (Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]) {R : ℕ}

end Diff

section Leib1

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

section Leib

variable {g : ℕ} (Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p])

end Leib

end Leib1

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O
