import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.DifferentiableVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.FormalExponential
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Jets.SubstitutionBaseChange
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.DerivationEquivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.Instances.CoboundaryData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.MaximalIdealOpen

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sec
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.IwasawaAlgebraModules
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology
open AbsoluteGrothendieck.W71.Sn (mvSeriesVanishesToOrder Z_actV Z_coeff_eq actV_sub mvSeriesVanishesToOrder_sub_jetPolynomial taylorCoeffAt_zero_eq_coeff mvSeriesVanishesToOrder_mul_left mvSeriesVanishesToOrder_sum formalSeriesExp)
open AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.L0 (form chi dZ)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
open AbsoluteGrothendieck.W71.Sn (formalSeriesExp_add seriesAction_formalSeriesExp senJet_ex_const pderiv_formalSeriesExp map_th_eq_formalSeriesExp_sum_log constantCoeff_log_coordinate)

theorem constantCoeff_logForm (b : Fin h → ℂ_[p]) : constantCoeff (lg p b) = 0 := by
  rw [lg, map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_mul, constantCoeff_log_coordinate, mul_zero]

theorem logForm_add (a b : Fin h → ℂ_[p]) : lg p (a + b) = lg p a + lg p b := by
  simp only [lg, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

def logFormLinear (p : ℕ) [Fact p.Prime] (h : ℕ) : (Fin h → ℂ_[p]) →ₗ[ℂ_[p]] padicComplexPowerSeries p h where
  toFun := lg p
  map_add' := logForm_add
  map_smul' c a := by
    simp only [lg, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_C_mul, Finset.mul_sum, mul_assoc]

theorem continuous_logFormLinear : Continuous (logFormLinear p h) := by
  show Continuous fun a : Fin h → ℂ_[p] => ∑ j, (C (a j) : padicComplexPowerSeries p h) * logOneAddX₂ p j
  exact continuous_finsetSum _ fun j _ => ((WithPiTopology.continuous_C).comp (continuous_apply j)).mul continuous_const

theorem sum_log_eq_logForm_vecMul (b : Fin h → ℂ_[p]) (M : Matrix (Fin h) (Fin h) ℂ_[p]) :
    ∑ i, C (b i) * ∑ j, C (M i j) * logOneAddX₂ p j = lg p (Matrix.vecMul b M) := by
  simp only [lg, Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem senDerivation_logForm (b : Fin h → ℂ_[p]) : LogarithmicVectorField p N (lg p b) = lg p (Matrix.vecMul b N) := by
  rw [← sum_log_eq_logForm_vecMul, lg, eulerDerivation_sum₂]
  simp only [eulerDerivation_C_mul, eulerDerivation_log, matrixLogSeries₂]

theorem act_logForm (σ : padicInertiaSubgroup p) (b : Fin h → ℂ_[p]) :
    semilinearSeriesAction₂ p act σ (lg p b) = lg p (Matrix.vecMul (fun i => σ • b i) (latticeMapMatrix (openActionMatrixEntry p act σ))) := by
  rw [← sum_log_eq_logForm_vecMul, lg, AbsoluteGrothendieck.W71.Sn.actA_sum]
  simp only [AbsoluteGrothendieck.W71.Sn.seriesAction_mul, AbsoluteGrothendieck.W71.Sn.seriesAction_C₂, action_log_one_add_X_eq_sum]
  rfl

theorem senDerivation_exp {a : padicComplexPowerSeries p h} (ha : constantCoeff a = 0) : LogarithmicVectorField p N (formalSeriesExp a) = formalSeriesExp a * LogarithmicVectorField p N a := by
  simp only [eulerDerivation_eq_sum_Q_pderiv, pderiv_formalSeriesExp ha, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sc_th_ex (y : Fin h → ℤ_[p]) :
    MvPowerSeries.map (rankOneBaseCp p).ι (th p y) = formalSeriesExp (lg p fun i => (rankOneBaseCp p).ι (y i)) := map_th_eq_formalSeriesExp_sum_log y

theorem sc_ex_lin (b : Fin h → ℂ_[p]) (j : Fin h) : coeff (Finsupp.single j 1) (formalSeriesExp (lg p b)) = b j := by
  classical
  have h1 : ∀ f : padicComplexPowerSeries p h, constantCoeff (pderiv (R := ℂ_[p]) j f) = coeff (Finsupp.single j 1) f := fun f => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
    simp
  rw [← h1, pderiv_formalSeriesExp (constantCoeff_logForm b), map_mul, senJet_ex_const (constantCoeff_logForm b), one_mul, h1, lg, map_sum]
  simp [coeff_C_mul, coeff_single_log_one_add_X]

theorem sc_sub_th (σ : padicInertiaSubgroup p) (a : Fin h → ℤ_[p]) : openActionSubst p act σ (th p a) = th p (acZ p act σ a) := by
  have h1 : MvPowerSeries.map (rankOneBaseCp p).ι (openActionSubst p act σ (th p a)) =
      MvPowerSeries.map (rankOneBaseCp p).ι (th p (acZ p act σ a)) := by
    rw [← semilinearSeriesAction_map_iota, sc_th_ex, sc_th_ex, seriesAction_formalSeriesExp _ _ (constantCoeff_logForm _), act_logForm]
    congr 2
    funext j
    simp only [Matrix.vecMul, dotProduct, acZ, map_sum, map_mul, latticeMapMatrix, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport.ps_smul_ι (σ : padicAbsGaloisGroup p) (a i))
  ext I
  have h2 := congrArg (coeff I) h1
  rw [coeff_map, coeff_map, GaussFieldAbelConverse.Ch.rankOneBaseCp_iota, GaussFieldAbelConverse.Ch.rankOneBaseCp_iota, ← sub_eq_zero, ← map_sub, ← norm_eq_zero,
    GaussFieldAbelConverse.GaloisRestriction.norm_zc₂, norm_eq_zero, sub_eq_zero] at h2
  exact h2

theorem rankOne_module_of_cocycle {H : Subgroup (padicInertiaSubgroup p)} {y : padicInertiaSubgroup p → Fin h → ℤ_[p]} (hL : Lat p act N) (hy : Coc p act H y) :
    IsContinuousMatrixCocycle p (AbsoluteGrothendieck.W71.Ex.restrictToOpenSubgroup act H hy.1 hy.2.1)
      (fun σ => (Matrix.of fun _ _ => th p (y σ) : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) := by
  classical
  obtain ⟨hH, hle, hc, hcoc⟩ := hy
  have h1 : y 1 = 0 := by
    have e := hcoc 1 H.one_mem 1 H.one_mem
    have e2 : acZ p act 1 (y 1) = y 1 := funext fun j => by
      have e3 : ∀ i, openActionMatrixEntry p act 1 i j = (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j := fun i =>
        congrFun (congrFun (actionMatrix_one_eq_one act hL.2.1) i) j
      simp [acZ, e3, Matrix.one_apply]
    rw [one_mul, e2] at e
    simpa using e
  refine ⟨?_, fun σ hσ τ hτ => ?_, fun k => ?_⟩
  · ext1 i j
    beta_reduce
    rw [Matrix.of_apply, h1, (BinomialCharacter.binomialCharacterProperties_holds p h).2.1, Subsingleton.elim i j, Matrix.one_apply_eq]
  · ext1 i j
    rw [AbsoluteGrothendieck.W71.Ex.restrictToOpenSubgroup_sub (show σ ∈ H from hσ), Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply]
    simp only [Matrix.of_apply]
    rw [sc_sub_th, hcoc σ hσ τ hτ, (BinomialCharacter.binomialCharacterProperties_holds p h).1]
  · have h2 : ContinuousAt y 1 := hc.continuousAt (hH.mem_nhds H.one_mem)
    have h3 : ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), ∀ i, (p : ℤ_[p]) ^ k ∣ y σ i := eventually_all.2 fun i =>
      ((continuous_apply i).continuousAt.comp h2).eventually
        ((AbsoluteGrothendieck.W71.Du.dvd_open (p := p) k).mem_nhds (by simp [h1]))
    filter_upwards [h3] with σ hσ _ i j
    rw [Matrix.of_apply, Subsingleton.elim i j, Matrix.one_apply_eq]
    refine (Ideal.span_le.2 ?_ : OmegaIdeal p h k ≤ _) ((BinomialCharacter.binomialCharacterProperties_holds p h).2.2.2 k _ hσ)
    rintro _ ⟨l, rfl⟩
    exact Ideal.pow_le_pow_right (Nat.le_succ k) (AbsoluteGrothendieck.AbelRelationTateTwists.U.one_add_X_pow_sub_one_mem_pow_succ l k)

end
end AbsoluteGrothendieck.OpenSubgroupModule.Sec
