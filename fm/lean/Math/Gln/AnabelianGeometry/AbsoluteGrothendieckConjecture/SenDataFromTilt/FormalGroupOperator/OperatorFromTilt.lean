import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.OperatorFromContinuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Cocycle.SupNormConvergence

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

theorem exists_senOperator_of_tilt_bound (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb) (hCl : TiltCongruentCocyclesDerivatives p TD)
    (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (hG : isSenGaloisData p R H0 U) :
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS) (n1 : ℕ) (c : ℝ),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) ∧
      (∀ σ ∈ H, senCocycleMatrixCp p U σ * T.map ((multFormalGroupFunctions p hp3).act σ) =
        (senCocycleMatrixCp p U σ).map (fun f => (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds f) + T * senCocycleMatrixCp p U σ) ∧
      (multFormalGroupData p hp3).n0 ≤ n1 ∧
      (∀ n, n1 ≤ n → ∀ i j, (rankOneBaseCp p).snorm ((multFormalGroupFunctions p hp3).jt n (T i j)) ≤ (p : ℝ) ^ ((n : ℝ) + c)) ∧
      ∀ n : ℕ, isSenOperatorAtRadius₂ p hp3 (torsionPointRadius p n) H U T :=
  O1_of_cont cocycles_tendsto_one_sup_norm p hp3 Cb TD hCl R H0 U hG

theorem senOperatorOfBound_holds : senOperatorOfBound := by
  intro hCl p _ hp3 Cb _ _ _ _ _ _ TD R H0 U hG
  exact exists_senOperator_of_tilt_bound p hp3 Cb TD (hCl p hp3 Cb TD) R H0 U hG

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
