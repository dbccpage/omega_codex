import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Pullback.CocycleContinuity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Pullback.Statement


namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O
open AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
open AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

theorem pulledCocycleIntegral_holds₂_atEveryPrime : pulledCocycleIntegral₂AtEveryPrime := by
  intro p _ _ d e act c up F S O L Y _ _ _ R H0 U _ σ _ i j
  rw [Matrix.map_apply]
  exact iwasawaPullback_mem_integralPowerSeries O Y _

theorem pulled_cocycle_one₂_atEveryPrime : pulledCocycleOneAtEveryPrime := by
  intro p _ _ d e act c up F S O L Y _ _ _ R H0 U hGD
  rw [map_one, hGD.2.1, iwasawaPullback_eq_integralPullbackRingHom]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem pulledCocycleMul_holds₂_atEveryPrime : pulledCocycleMul₂AtEveryPrime := by
  intro p _ _ d e act c up F S O L Y hHT _ _ R H0 U hGD σ hσ τ hτ
  have hσ' : O.res σ ∈ H0 := hσ
  have hτ' : O.res τ ∈ H0 := hτ
  rw [map_mul, hGD.2.2.1 _ hσ' _ hτ', iwasawaPullback_eq_integralPullbackRingHom, Matrix.map_mul]
  congr 1
  ext i j
  simp only [Matrix.map_apply]
  rw [integralPullbackRingHom_apply, integralPullbackRingHom_apply, iwasawaPullback_equivariant hHT O Y σ]

theorem pulledCocycleContinuous_holds₂_atEveryPrime : pulledCocycleContinuous₂AtEveryPrime := by
  intro p _ _ d e act c up F S O L Y _ _ _ R H0 U hGD r hr ε hε
  have hr0 : 0 < r :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) hr.1
  have hr1 : r < 1 := hr.2.1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hρ1 : max r (p : ℝ)⁻¹ < 1 := max_lt hr1 (inv_lt_one_of_one_lt₀ hp1)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hρ1
  have hcont := hGD.2.2.2.1 k
  have ht : Tendsto O.res (𝓝 1) (𝓝 1) := by
    have := O.res_cont.tendsto 1
    rwa [map_one] at this
  filter_upwards [ht.eventually hcont] with σ hσ hσH i j
  have hmem := hσ hσH i j
  have e1 : (U (O.res σ)).map (iwasawaPullback O Y) i j - (1 : Matrix (Fin R) (Fin R) S.PS) i j =
      iwasawaPullback O Y (U (O.res σ) i j - (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) i j) := by
    rw [Matrix.map_apply, ← integralPullbackRingHom_apply, ← integralPullbackRingHom_apply, map_sub]
    congr 1
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs
    · exact (map_one _).symm
    · exact (map_zero _).symm
  rw [e1, iwasawaPullback_eq_iwasawaPullbackCp_map]
  have htate := map_padicInt_mem_tateAlgebraEqualRadius (U (O.res σ) i j - (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) i j)
    hr0.le hr1
  refine ((iwasawaPullbackCp_mem_and_gaussNorm_le O Y hr htate).2).trans ?_
  exact (gaussNorm_map_le_max_inv_pow hmem hr0.le hr1.le).trans hk.le

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O
