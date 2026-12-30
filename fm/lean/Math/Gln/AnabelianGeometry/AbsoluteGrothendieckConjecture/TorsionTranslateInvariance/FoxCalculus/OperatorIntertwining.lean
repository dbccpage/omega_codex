import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Statement

namespace AbsoluteGrothendieck.W72.Fox
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R R' : ℕ}

theorem theta_intertwining_of_matrix (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (T0 : Matrix (Fin R') (Fin R') (PowerSeries CC))
    (Ψ : Matrix (Fin R) (Fin R') (PowerSeries CC))
    (hΨ : Ψ.map (fun g => PowerSeries.X * PowerSeries.derivative (R := CC) g) + T * Ψ = Ψ * T0)
    (w : Fin R' → PowerSeries CC) :
    ThetaConnection T (fun r => ∑ l, Ψ r l * w l) = fun r => ∑ l, Ψ r l * ThetaConnection T0 w l := by
  have e1 : (fun r => ∑ l, Ψ r l * w l) = Ψ.mulVec w := rfl
  have e2 : (fun r => ∑ l, Ψ r l * ThetaConnection T0 w l) = Ψ.mulVec (ThetaConnection T0 w) := rfl
  have e3 : ThetaConnection T0 w = (fun l => PowerSeries.X * PowerSeries.derivative (R := CC) (w l)) + T0.mulVec w := rfl
  have e4 : ∀ v : Fin R' → PowerSeries CC, (fun r => PowerSeries.X * PowerSeries.derivative (R := CC) (Ψ.mulVec v r)) =
      (Ψ.map fun g => PowerSeries.X * PowerSeries.derivative (R := CC) g).mulVec v +
        Ψ.mulVec (fun l => PowerSeries.X * PowerSeries.derivative (R := CC) (v l)) := by
    intro v
    funext r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.add_apply, map_sum,
      Derivation.leibniz, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e1, e2, e3, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← hΨ]
  funext r
  have e5 := congrFun (e4 w) r
  simp only [ThetaConnection, Pi.add_apply] at e5 ⊢
  rw [e5, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Pi.add_apply]
  ring
end

end
end AbsoluteGrothendieck.W72.Fox
