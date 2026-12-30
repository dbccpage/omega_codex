import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem KZ_expSeries_sub_one_eq_KK {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}
    (β : (Fin h → ℤ_[p]) → CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → Fin h → ℤ_[p])
    (x : CC) : EigensectionsInKernelDelta p β T (fun r => es (β (δ r)) - 1) x = KK β T δ x := by
  unfold EigensectionsInKernelDelta KK
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, dd, dotProduct]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [← h2]; exact Finset.sum_congr rfl fun r _ => mul_comm _ _⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [← h2]; exact Finset.sum_congr rfl fun r _ => mul_comm _ _⟩

theorem T0_idem {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}
    (β : (Fin h → ℤ_[p]) → CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (x : Fin R → CC)
    (w : Fin R → Fin R → PowerSeries CC) (hS : Split p β T x w) :
    T.map PowerSeries.constantCoeff * T.map PowerSeries.constantCoeff = T.map PowerSeries.constantCoeff := by
  obtain ⟨-, ⟨C, -, hC⟩, -⟩ := hS
  have h1 := congrArg (fun A : Matrix (Fin R) (Fin R) (PowerSeries CC) => A.map PowerSeries.constantCoeff) hC
  rw [Matrix.map_mul (f := PowerSeries.constantCoeff), Matrix.map_sub _ (map_sub PowerSeries.constantCoeff)] at h1
  have h2 : ((PowerSeries.X : PowerSeries CC) • C).map PowerSeries.constantCoeff = 0 := by
    ext i j
    simp
  rw [h2, Matrix.map_one _ (map_zero _) (map_one _), sub_mul, one_mul, sub_eq_zero] at h1
  exact h1.symm

end
end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
