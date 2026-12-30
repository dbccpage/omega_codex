import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.HolomorphicSubring

namespace AbsoluteGrothendieck.W72.U
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {h R : ℕ}

theorem exp_mul_exp_neg_of_lin {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC} (hβ : Lin io β) (a : Fin h → ℤ_[p]) :
    es (β a) * es (β (-a)) = 1 := by
  rw [← expSeries_add₅, lin_map_neg hβ, add_neg_cancel, expSeries_zero₅]

theorem transpose_mul_twist_perm_eq (σ : Equiv.Perm (Fin R)) (u v : Fin R → PowerSeries CC) (hu : ∀ i, u i * v i = 1)
    (w : Fin R → Fin R → PowerSeries CC) (A : Matrix (Fin R) (Fin R) (PowerSeries CC)) :
    (Matrix.of fun (i r : Fin R) => u i * w (σ i : Fin R) r).transpose * Matrix.of (fun (i j : Fin R) => v i * A (σ i : Fin R) j) =
      (Matrix.of w).transpose * A := by
  refine Matrix.ext fun r j => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [← Equiv.sum_comp σ (fun k : Fin R => w k r * A k j)]
  exact Finset.sum_congr rfl fun (i : Fin R) _ => by linear_combination (w (σ i) r * A (σ i) j) * hu i

theorem split_perm_twist_exp (hF : FunAuxiliaryStatement p) {io : ℂ_[p] →+* CC} (hio : ∀ a, ‖io a‖ = ‖a‖) {β : (Fin h → ℤ_[p]) → CC}
    (hβ : Lin io β) {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {x : Fin R → CC}
    {w : Fin R → Fin R → PowerSeries CC} (hS : Split p β T x w) (σ : Equiv.Perm (Fin R))
    (a : Fin R → Fin h → ℤ_[p]) :
    Split p β T (fun i => x (σ i) + β (a i)) (fun i r => es (β (a i)) * w (σ i) r) := by
  obtain ⟨hT, hC, heig, A1, A2, hA, e1, e2⟩ := hS
  refine ⟨hT, hC, fun i => isEig_exp_smul hF hio hβ (heig (σ i)) (a i), ?_⟩
  refine ⟨Matrix.of fun (i j : Fin R) => es (β (-a i)) * A1 (σ i : Fin R) j,
    Matrix.of fun (i j : Fin R) => es (β (-a i)) * A2 (σ i : Fin R) j,
    fun i j => ⟨(hol_add_mul_derivative hF hio hβ (holomorphicSubring_hol_es _) (hA (σ i) j).1).2.1,
      (hol_add_mul_derivative hF hio hβ (holomorphicSubring_hol_es _) (hA (σ i) j).2).2.1⟩, ?_, ?_⟩
  · rw [transpose_mul_twist_perm_eq σ (fun i => es (β (a i))) (fun i => es (β (-a i))) (fun i => exp_mul_exp_neg_of_lin hβ (a i)), e1]
  · rw [transpose_mul_twist_perm_eq σ (fun i => es (β (a i))) (fun i => es (β (-a i))) (fun i => exp_mul_exp_neg_of_lin hβ (a i)), e2]

end
end AbsoluteGrothendieck.W72.U
