import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.ExponentialTwist
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements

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

theorem rankOne_module_of_cocycle_atEveryPrime {H : Subgroup (padicInertiaSubgroup p)} {y : padicInertiaSubgroup p → Fin h → ℤ_[p]} (hL : IsHodgeTateLatticeWithSenMatrixAtEveryPrime p act N) (hy : Coc p act H y) :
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
