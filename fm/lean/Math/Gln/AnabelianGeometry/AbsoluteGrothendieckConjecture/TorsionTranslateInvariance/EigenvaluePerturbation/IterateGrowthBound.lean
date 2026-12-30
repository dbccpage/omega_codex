import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigenvaluePerturbation.EigenvectorLocalisation

namespace AbsoluteGrothendieck.W72.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

open Matrix
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {ι : Type} [Fintype ι]
  {r μ δ : ℝ} {l0 : ι → CC} {E : Matrix ι ι (PowerSeries CC)} {y : CC}

theorem gaussNorm_farRows_le_of_iterate_bound (hr : 0 < r) (hrμ : r⁻¹ ≤ μ) (hδ : 0 ≤ δ) (hδμ : δ < μ) (hE : ∀ i j, Bd r δ (E i j))
    {v : ι → PowerSeries CC} {K : ℝ} (hK : ∀ m i, Bd r (K * μ ^ m) ((perturbedDiffOperator l0 E y)^[m] v i)) :
    vecGaussNorm r (farRowsPart l0 μ y v) ≤ δ / μ * vecGaussNorm r v := by
  have hμ : 0 < μ := (inv_pos.mpr hr).trans_le hrμ
  by_contra hlt
  push_neg at hlt
  set a0 := vecGaussNorm r (farRowsPart l0 μ y v)
  have ha0 : 0 < a0 := lt_of_le_of_lt (mul_nonneg (by positivity) (vecGaussNorm_nonneg hr.le)) hlt
  obtain ⟨i0, hi0⟩ := exists_closedDiscGaussNorm_eq_vecGaussNorm ha0
  have hoff : ¬ ‖l0 i0 - y‖ ≤ μ := by
    intro hD; simp only [farRowsPart, if_pos hD, closedDiscGaussNorm_zero] at hi0; linarith
  set s := Finset.univ.filter fun i => ¬ ‖l0 i - y‖ ≤ μ
  have hs : s.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoff⟩⟩
  set μp := s.inf' hs fun i => ‖l0 i - y‖
  have hμp : μ < μp := (Finset.lt_inf'_iff hs).mpr fun i hi => not_le.mp (Finset.mem_filter.mp hi).2
  have hμp' : ∀ i, ¬ ‖l0 i - y‖ ≤ μ → μp ≤ ‖l0 i - y‖ := fun i hi =>
    Finset.inf'_le (fun i => ‖l0 i - y‖) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hB : ∀ m i, isBoundedOnClosedDisc r ((perturbedDiffOperator l0 E y)^[m] v i) := fun m i => isBoundedOnClosedDisc_of_bd (hK m i)
  have hind : ∀ m : ℕ, δ / μ * vecGaussNorm r ((perturbedDiffOperator l0 E y)^[m] v) < vecGaussNorm r (farRowsPart l0 μ y ((perturbedDiffOperator l0 E y)^[m] v)) ∧
      μp ^ m * a0 ≤ vecGaussNorm r (farRowsPart l0 μ y ((perturbedDiffOperator l0 E y)^[m] v)) := by
    intro m
    induction m with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]; exact ⟨hlt, le_rfl⟩
    | succ m ih =>
      obtain ⟨h1, h2⟩ := gaussNorm_farRows_op_growth hr hrμ hδ hδμ hE hμp hμp' (hB m) ih.1
      rw [Function.iterate_succ_apply']
      refine ⟨h2, le_trans ?_ h1⟩
      rw [pow_succ, mul_comm (μp ^ m) μp, mul_assoc]
      exact mul_le_mul_of_nonneg_left ih.2 (hμ.trans hμp).le
  have hup : ∀ m : ℕ, μp ^ m * a0 ≤ K * μ ^ m := fun m =>
    (hind m).2.trans ((vecGaussNorm_farRowsPart_le hr.le _).trans
      (vecGaussNorm_le (fun i => closedDiscGaussNorm_le_of_bound (hK m i)) (bd_nonneg (hK m i0))))
  have h1 : 1 < μp / μ := (one_lt_div hμ).mpr hμp
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h1).eventually_gt_atTop (K / a0)).exists
  rw [div_pow, div_lt_div_iff₀ ha0 (pow_pos hμ m)] at hm
  linarith [hup m]

end
end AbsoluteGrothendieck.W72.Core
