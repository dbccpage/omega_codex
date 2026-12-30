import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.IntegrandDecay
set_option autoImplicit false
open Matrix MeasureTheory Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GindikinIntegralSplit
open ArtinGalois.Z

theorem measurable_Fo {N m : ℕ} (P : MvPolynomial (Fin N × Fin N) ℂ) (s : ℂ) : Measurable (GindikinIntegrandAtOne N m P s) := by
  have hc1 : Continuous fun y : Fin N → Fin N → ℝ => (hm y).det := (continuous_hermitianMatrix N).matrix_det
  have hm1 : Measurable fun y : Fin N → Fin N → ℝ => ((hm y).det.re : ℂ) ^ s :=
    (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hc1)).measurable.pow_const s
  have hm2 : Measurable fun y : Fin N → Fin N → ℝ => cexp (-(hm y).trace) :=
    (Complex.continuous_exp.comp (continuous_hermitianMatrix N).matrix_trace.neg).measurable
  have hc3 : Continuous fun y : Fin N → Fin N → ℝ => MvPolynomial.eval (fun x => hm y x.1 x.2) P :=
    (MvPolynomial.continuous_eval P).comp (continuous_pi fun x => (continuous_hermitianMatrix N).matrix_elem x.1 x.2)
  exact ((hm1.mul hm2).mul_const _).mul ((hc1.pow N).measurable.inv.mul (hc3.measurable.div (hc1.pow m).measurable))

theorem intOne_holds : IntOne := by
  intro N hN k _ d ξ hw
  obtain ⟨ξ', hξ', hHW⟩ := hw
  obtain ⟨⟨m, P, hP⟩, -, -⟩ := hHW
  refine ⟨N + m, fun s hs a b => ?_⟩
  have hs' : (N : ℝ) + m < s.re := by exact_mod_cast hs
  obtain ⟨C, hC⟩ := exists_norm_Fo_le_one_add_norm_rpow (m := m) (P b a) s hs'
  have hfin : ((Module.finrank ℝ (Fin N → Fin N → ℝ) : ℕ) : ℝ) < ((N * N + 1 : ℕ) : ℝ) := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fintype_fun_eq_card]
  have hG : Integrable (fun y : Fin N → Fin N → ℝ => C * (1 + ‖y‖) ^ (-((N * N + 1 : ℕ) : ℝ))) :=
    (integrable_one_add_norm hfin).const_mul C
  have hF : IntegrableOn (GindikinIntegrandAtOne N m (P b a) s) (PosDefHermitianCone N) :=
    Integrable.mono' hG.integrableOn (measurable_Fo (P b a) s).aestronglyMeasurable
      ((ae_restrict_iff' (measurableSet_posDefHermitianCone N)).2 (Filter.Eventually.of_forall fun y hy => hC y hy))
  refine hF.congr_fun (fun y hy => ?_) (measurableSet_posDefHermitianCone N)
  have hdet : (hm y).det ≠ 0 := (PosDef.det_pos hy).ne'
  rw [gindikinIntegrandAtBase_one, tE_inv_eq_contragredient hN ξ ξ' hξ']
  simp only [GindikinIntegrandAtOne, tE, dif_pos hdet]
  have h := hP (GeneralLinearGroup.mkOfDetNeZero (hm y) hdet) b a
  simp only [GeneralLinearGroup.val_mkOfDetNeZero] at h
  rw [← h, _root_.zpow_neg, zpow_natCast, mul_div_cancel_right₀ _ (pow_ne_zero _ hdet)]

end ArtinGaloisProofs.GindikinIntegralSplit
