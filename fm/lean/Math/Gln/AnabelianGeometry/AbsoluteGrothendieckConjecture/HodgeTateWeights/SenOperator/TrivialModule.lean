import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SenOperator.PowerSeriesOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenEquivariance.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.RankAdditivity

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator

open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem map_mem_tateAlgebraEqualRadius (h : ℕ) (n : ℕ) (f : padicIntMvPowerSeries p h) :
    MvPowerSeries.map (GaussFieldAbelConverse.zc p) f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p n) := by
  have hr := AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ (p := p) n
  rw [← AbsoluteGrothendieck.W71.Ch.rankOneBaseCp_iota_eq_zc]
  exact AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.map_padicInt_mem_tateAlgebra (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr).1 (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr).2 f

theorem oMod_trivial_rank_one {h : ℕ} (act : OpenInertiaAction p h) :
    IsContinuousMatrixCocycle p act (fun _ : padicInertiaSubgroup p => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) := by
  refine ⟨rfl, fun σ _ τ _ => ?_, fun k => Eventually.of_forall fun σ _ i j => ?_⟩
  · rw [Matrix.map_one _ (OpenGroupFoxCalculus.openActionSubst_map_zero act σ) (OpenGroupFoxCalculus.openActionSubst_map_one act σ), Matrix.one_mul]
  · rw [sub_self]
    exact Submodule.zero_mem _

theorem inertia_action_map_one {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) : semilinearSeriesAction₂ p act σ 1 = 1 := by
  have e := AbsoluteGrothendieck.W71.Ch.map_substAction_eq_inertiaAction_map act σ (1 : padicIntMvPowerSeries p h)
  rw [OpenGroupFoxCalculus.openActionSubst_map_one, map_one] at e
  exact e.symm

theorem senMatrix_trivial_eq_zero (d e : ℕ) (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (H0 H1 : Subgroup (padicInertiaSubgroup p)) (T' : Matrix (Fin 1) (Fin 1) (padicComplexPowerSeries p (d + 1 + e))) (n1 : ℕ) (c1 : ℝ)
    (hS : isSenOperatorOnSeries p d e act c up H0 H1 (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p (d + 1 + e)))) T' n1 c1) :
    T' = 0 := by
  obtain ⟨hH1, -, -, -, ⟨t, u, hL⟩, hS⟩ := hS
  have hfix : ∀ σ, semilinearVectorAction₂ p act (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p (d + 1 + e)))) σ
      (fun _ => 1) = fun _ => 1 := fun σ => by
    simp only [semilinearVectorAction₂, cocycleOverPadicComplex, inertia_action_map_one]
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  have hD : hasSenDerivativeAtRadius p act (torsionPointRadius p 0) H1 (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p (d + 1 + e))))
      (fun _ => 1) 0 := by
    refine ⟨fun _ => ?_, fun _ => ?_, H1, hH1, le_rfl, fun σ _ _ => hfix σ, ?_⟩
    · have := map_mem_tateAlgebraEqualRadius p (d + 1 + e) 0 1
      rwa [map_one] at this
    · have := map_mem_tateAlgebraEqualRadius p (d + 1 + e) 0 0
      rwa [map_zero] at this
    · refine (tendsto_const_nhds (x := (0 : ℝ))).congr' (Eventually.of_forall fun σ => ?_)
      simp only [hfix σ, sub_self, mul_zero, Pi.zero_apply]
      exact (AbsoluteGrothendieck.PadicPeriodAnalysis.Split.vnorm_zero (torsionPointRadius p 0)).symm
  have h1 := congrFun (((hS t u hL).2 0).1 _ _ hD) 0
  have hE : senDerivation₂ p d e c t 1 = 0 := by
    simp [senDerivation₂]
  rw [hE, zero_add] at h1
  refine Matrix.ext fun i j => ?_
  fin_cases i; fin_cases j
  simpa [Matrix.mulVec, dotProduct] using h1.symm

theorem equivariantMapCommutesSen_proof : EquivariantMapCommutesSen p := by
  intro hp3 d e R act c up U T hB H φ hH hφ t u hL r
  obtain ⟨hHT, hU, H1, n1, c1, hS⟩ := hB
  obtain ⟨H1', T', n1', c1', hS'⟩ := exists_senOperator_powerSeries₂ p hp3 d e act c up hHT 1 _ (oMod_trivial_rank_one p act)
  have hT0 := senMatrix_trivial_eq_zero p d e act c up _ _ T' n1' c1' hS'
  let Φ : Matrix (Fin 1) (Fin R) (padicComplexPowerSeries p (d + 1 + e)) :=
    Matrix.of fun _ l => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (φ l)
  have hT := SenEquivariance.eq_main p hp3 d e act c up hHT R 1 act.G H1 act.G H1' H U _ T T' n1 n1' c1 c1' hS hS' 0 Φ
    (fun i k => map_mem_tateAlgebraEqualRadius p _ 0 (φ k)) hH (fun σ hσ => by
      simp only [cocycleOverPadicComplex, AbsoluteGrothendieck.W71.Ch.rankOneBaseCp_iota_eq_zc]
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
      refine Matrix.ext fun i k => ?_
      simp only [Φ, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]
      rw [← AbsoluteGrothendieck.W71.Ch.map_substAction_eq_inertiaAction_map, ← hφ σ hσ k, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, mul_comm]) t u hL
  have h1 := congrFun (congrFun hT 0) r
  rw [hT0, Matrix.zero_mul, add_zero] at h1
  simp only [Φ, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply] at h1
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator
