import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.PolydiscOperator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.CyclotomicRadii
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Theorem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Theorem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.B
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator MvPowerSeries Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem existsBoundedActionDerivative_holds_atEveryPrime : existsBoundedActionDerivativeAtEveryPrime p := by
  intro hp3 h R H a U hM
  obtain ⟨hH, ha, haC, hU, hUC⟩ := hM
  have hp2 : 2 ≤ p := by omega
  refine ⟨fun n => AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.norm_sharpRadiusElement_eps_eq_rho (cpTiltDataAtEveryPrime p hp2) n, ?_⟩
  rcases isEmpty_or_nonempty (Fin R × (Fin h →₀ ℕ)) with hI | hI
  · refine ⟨0, fun n => ⟨fun _ _ => 0, ⟨⟨0, fun i => isEmptyElim i⟩, fun j => isEmptyElim j⟩, ?_, ?_⟩⟩
    · have : matrixSupNorm (fun _ _ => (0 : ℂ_[p]) : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p])
          = 0 := by
        unfold matrixSupNorm
        exact Real.iSup_of_isEmpty _
      rw [this]
      positivity
    · refine ⟨fun v w _ _ => funext fun i => isEmptyElim i, fun v _ ε hε =>
        ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0, ?_⟩⟩
      have : vectorSupNorm p (v - ∑ l : Fin 0, (Fin.elim0 l : ℂ_[p]) • (Fin.elim0 l :
          Fin R × (Fin h →₀ ℕ) → ℂ_[p])) = 0 := by
        unfold vectorSupNorm
        exact Real.iSup_of_isEmpty _
      rw [this]
      exact hε
  · obtain ⟨h0, h1, -⟩ := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tiltRadiiCofinal_holds_atEveryPrime p hp3 _ (cpTiltDataAtEveryPrime p hp2)
    obtain ⟨hcb, hcn, hcong⟩ :=
      untiltCocycleMatrix_cocycle_bounds (cpTiltDataAtEveryPrime p hp2) H a U (epsilonSubOneAtEveryPrime p hp2) ha haC hU hUC h0 h1
    have hCl := AbsoluteGrothendieck.SenDataFromTilt.Claim.tiltCongruentCocyclesDerivatives_of_pieces_atEveryPrime AbsoluteGrothendieck.SenDataFromTilt.CharP.charP_tilt_descent_basis_atEveryPrime
      (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_two_le_atEveryPrime hp3)
      (AbsoluteGrothendieck.SenDataFromTilt.Top.derivative_eq_zero_of_fixed_by_open_subgroup_atEveryPrime p hp3 (AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂.tateSenTraceCp_of_tiltData_atEveryPrime p hp3 (cpTiltDataAtEveryPrime p hp2))
        (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_two_le_atEveryPrime hp3)) hp3 (cpTiltDataAtEveryPrime p hp2)
    obtain ⟨c, hc⟩ := hCl _ H _ _ hH hcb hcn hcong
    exact ⟨c, hc⟩

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.B
