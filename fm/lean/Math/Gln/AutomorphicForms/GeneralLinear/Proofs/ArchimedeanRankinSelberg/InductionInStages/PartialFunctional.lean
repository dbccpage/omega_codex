import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InductionInStages.BlockEmbedding
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InductionInStages.TwoStepBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InductionInStagesFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.LeviFunctionalBound GeneralLinearForms.Proofs₂.CellWordDerivatives GeneralLinearForms.Proofs₂.JacquetIntegralConvergence

variable {n₁ n₂ : ℕ}

theorem blockDiag_one_comm (a : GL (Fin n₁) ℝ) (m : GL (Fin n₂) ℝ) : bl (1 : GL (Fin n₁) ℝ) m * bl a (1 : GL (Fin n₂) ℝ) = bl a 1 * bl 1 m := by
  rw [blockDiag_mul₃, blockDiag_mul₃]; simp

theorem main : ArchimedeanWhittaker.St_lam → JacquetFunctionals.ExponentListShiftRules → JacquetFunctionals.St_k1 → JacquetFunctionals.LieDerivativeRules → JacquetFunctionals.InducedSpaceStability → JacquetFunctionals.SmoothNormPolynomialGrowth → JacquetFunctionals.FirstOrderTaylorSmoothNorm → JacquetFunctionals.SmoothOfTaylorClosedFamily → St_rs2 → ConcatenatedPartialIntegralSmooth := by
  intro hl lst k1 k1b k1d k3 k6 smo rs μ hμ n₁ n₂ L₁ L₂ h₁ h₂ f hf
  obtain ⟨hs, hfl⟩ := core hl lst k1b k1d k3 k6 smo rs μ hμ L₁ L₂ h₁ h₂ f hf
  obtain ⟨r1, r2, r3⟩ := (rs n₁ n₂ L₁ L₂ h₁ h₂).1 f hf
  refine ⟨hs, fun X => ?_, fun u g => ?_, fun g => ⟨?_, fun y t m hy => ?_⟩, fun m₂ g => ?_⟩
  · rw [li_eq_sum_cf_smul_fld k1b hs X, li_eq_sum_cf_smul_fld k1b hf.1 X]
    funext g
    rw [← PL_apply_eq_P2, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, PL_apply_eq_P2, hfl q]
    rfl
  · unfold ArchimedeanRankinSelberg.P2
    congr 1
    funext m
    obtain ⟨u', hu'⟩ := exists_blockDiag_mul_upperBlock (1 : GL (Fin n₁) ℝ) m u
    rw [← mul_assoc, hu', mul_assoc, r1]
  · exact (k1 ℝ _ _ _ (smooth_comp_blockDiag_left k1 hs g) (smooth_modulusPow_det (-(n₂ : ℂ) / 2))).2.2.2.1
  · have e1 : bl (y * dg t * m) (1 : GL (Fin n₂) ℝ) * g = bl (y * dg t) 1 * (bl m 1 * g) := by
      rw [← mul_assoc, blockDiag_mul₃, mul_one]
    have e2 : ∀ g', P2 μ L₂ f (bl (y * dg t) (1 : GL (Fin n₂) ℝ) * g') =
        (∏ i : Fin n₁, ch (L₁.getD i 0) (t i) * mp (t i).val (((n₁ : ℂ) - 1) / 2 - i.val + (n₂ : ℂ) / 2)) * P2 μ L₂ f g' := by
      intro g'
      unfold ArchimedeanRankinSelberg.P2
      rw [← smul_eq_mul (a := ∏ i : Fin n₁, _), ← map_smul]
      congr 1
      funext m₂
      rw [← mul_assoc, blockDiag_one_comm, mul_assoc, r3 y t _ hy]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp only []
    rw [e1, e2, mp_det y t m hy]
    have e3 : (∏ i : Fin n₁, ch (L₁.getD i 0) (t i) * mp (t i).val (((n₁ : ℂ) - 1) / 2 - i.val + (n₂ : ℂ) / 2)) * ∏ i, mp (t i).val (-(n₂ : ℂ) / 2) =
        ∏ i : Fin n₁, ch (L₁.getD i 0) (t i) * mp (t i).val (((n₁ : ℂ) - 1) / 2 - i.val) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_assoc]
      congr 1
      simp only [mp, ← Complex.exp_add]
      congr 1
      ring
    rw [← e3]
    ring
  · unfold ArchimedeanRankinSelberg.P2 Wf
    have e : (fun x : GL (Fin n₂) ℝ => f (bl (1 : GL (Fin n₁) ℝ) (x * m₂) * g) * mp (x * m₂).val.det ((n₁ : ℂ) / 2)) =
        mp m₂.val.det ((n₁ : ℂ) / 2) • fun x : GL (Fin n₂) ℝ => f (bl (1 : GL (Fin n₁) ℝ) x * (bl 1 m₂ * g)) * mp x.val.det ((n₁ : ℂ) / 2) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc (bl 1 x), blockDiag_mul₃, mul_one, Units.val_mul, det_mul, mp_mul (det_ne x) (det_ne m₂)]
      ring
    rw [e, map_smul, smul_eq_mul, ← mul_assoc, mul_comm (mp m₂.val.det (-(n₁ : ℂ) / 2)), LeviFunctionalBound.mp_inv, one_mul]

end GeneralLinearForms.Proofs₂.InductionInStagesFunctional
