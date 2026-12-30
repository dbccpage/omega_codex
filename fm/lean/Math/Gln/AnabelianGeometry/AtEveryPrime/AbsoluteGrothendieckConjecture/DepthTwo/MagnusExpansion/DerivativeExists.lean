import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.PolydiscOperator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch
  AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices MvPowerSeries Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem continuousRep_has_derivative_atEveryPrime : continuousRepHasDerivativeAtEveryPrime p := by
  intro I _ _ Hr U hp2 hHr hU
  have hp3 : 2 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨-, C0, hC⟩ := existsBoundedActionDerivative_holds_atEveryPrime p hp3 Hr _ _ (g1_mod p Hr U hHr hU)
  obtain ⟨Th, -, -, hD⟩ := hC 0
  set f : I ≃ Fin (Fintype.card I) × (Fin 0 →₀ ℕ) :=
    (Fintype.equivFin I).trans (Equiv.prodUnique (Fin (Fintype.card I)) (Fin 0 →₀ ℕ)).symm
  refine ⟨_, g1_deriv p f Hr (repMatrixComplexPadic p U) _ Th (fun σ i i' => ?_) hD⟩
  have h2 : ∀ x : Fin (Fintype.card I) × (Fin 0 →₀ ℕ), x.2 = 0 := fun x => Subsingleton.elim _ _
  rw [show rescaledActionMatrixAtEveryPrime p (by omega) (fun _ => (1 : Matrix (Fin 0) (Fin 0) ℤ_[p])) (repAsZeroVariableModule p U) 0 =
    untiltCocycleMatrix p (cpTiltDataAtEveryPrime p (by omega)) (fun _ => (1 : Matrix (Fin 0) (Fin 0) ℤ_[p]))
      (repAsZeroVariableModule p U) (epsilonSubOneAtEveryPrime p (by omega)) 0 from rfl, untiltCocycleMatrix_apply, h2, h2]
  simp [repAsZeroVariableModule, repMatrixComplexPadic, f]

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
