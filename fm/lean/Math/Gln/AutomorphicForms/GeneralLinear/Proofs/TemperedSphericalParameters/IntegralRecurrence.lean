import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedSphericalParameters.CutoffTestFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedSphericalParameters.WeierstrassMoments

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedSphericalParameters_loc
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def TwistedCoefficientIntegrand (c : GL (Fin n) 𝕜 → ℂ) (s : ℂ) (g : GL (Fin n) 𝕜) : ℂ := c g * ArchimedeanWhittaker.ch (0, s) (dt g) * (md (dt g).val ^ (((n : ℝ) - 1) / 2) : ℝ)
def uu (g : GL (Fin n) 𝕜) : ℝ := ‖g.val.det‖ ^ 2

theorem md_pos (t : 𝕜ˣ) : 0 < md t.val := pow_pos (norm_pos_iff.2 t.ne_zero) _
theorem continuous_Ws {c : GL (Fin n) 𝕜 → ℂ} (hc : Continuous c) (s : ℂ) : Continuous (TwistedCoefficientIntegrand c s) := by
  have c1 : Continuous fun y : GL (Fin n) 𝕜 => md (dt y).val :=
    (Continuous.matrix_det (Units.continuous_val : Continuous fun y : GL (Fin n) 𝕜 => y.val)).norm.pow _
  exact (hc.mul (RealCapelliEigenvalues.continuous_of_smoothGL (DeterminantCharacterSmoothness.Sm_ch_comp_dt _))).mul (continuous_ofReal.comp (c1.rpow_const fun y => Or.inl (md_pos _).ne'))
theorem norm_Ws_eq_mul_norm_det_rpow (c : GL (Fin n) 𝕜 → ℂ) (s : ℂ) (g : GL (Fin n) 𝕜) : ‖TwistedCoefficientIntegrand c s g‖ = ‖c g‖ * ‖g.val.det‖ ^ ((dd 𝕜 : ℝ) * (s.re + (n - 1) / 2)) := by
  have p := md_pos (dt g)
  rw [TwistedCoefficientIntegrand, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ArchimedeanWhittaker.ch, zpow_zero, one_mul, norm_exp, re_mul_ofReal, mul_assoc,
    mul_comm s.re, ← Real.rpow_def_of_pos p, ← Real.rpow_add p, md, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  rfl
theorem Ws_add_two_div_dd (c : GL (Fin n) 𝕜 → ℂ) (s : ℂ) (g : GL (Fin n) 𝕜) : TwistedCoefficientIntegrand c (s + 2 / dd 𝕜) g = uu g * TwistedCoefficientIntegrand c s g := by
  have p : 0 < ‖(dt g).val‖ := norm_pos_iff.2 (dt g).ne_zero
  have e : exp (2 / dd 𝕜 * (Real.log (md (dt g).val) : ℂ)) = uu g := by
    have := realDegree_ne_zero (𝕜 := 𝕜)
    rw [md, Real.log_pow, show uu g = Real.exp ((2 : ℕ) * Real.log ‖(dt g).val‖) by rw [← Real.log_pow, Real.exp_log (pow_pos p _)]; rfl]
    push_cast; congr 1; field_simp
  simp only [TwistedCoefficientIntegrand, ArchimedeanWhittaker.ch, zpow_zero, one_mul, add_mul, exp_add, e]; ring
theorem Ws_eq_of_norm_det_eq_one (c : GL (Fin n) 𝕜 → ℂ) (s : ℂ) (g : GL (Fin n) 𝕜) (h : ‖g.val.det‖ = 1) : TwistedCoefficientIntegrand c s g = c g := by
  have : ‖(dt g).val‖ = 1 := h
  simp [TwistedCoefficientIntegrand, ArchimedeanWhittaker.ch, md, this]
theorem character_add_e1 (s : ℂ) (t : 𝕜ˣ) : ArchimedeanWhittaker.ch ((0, s) + e1 𝕜) t = cc t.val * ArchimedeanWhittaker.ch (0, s) t := by
  have p : 0 < ‖t.val‖ := norm_pos_iff.2 t.ne_zero
  have e : exp (1 / dd 𝕜 * (Real.log (md t.val) : ℂ)) = ‖t.val‖ := by
    have := realDegree_ne_zero (𝕜 := 𝕜)
    rw [md, Real.log_pow]
    conv_rhs => rw [← Real.exp_log p]
    push_cast; congr 1; field_simp
  have : (‖t.val‖ : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  simp only [e1, Prod.mk_add_mk, ArchimedeanWhittaker.ch, zpow_zero, one_mul, add_mul, exp_add, e, zero_add, zpow_one]; field_simp

theorem capelli_eq_det_mul_pdet (hA : ArchimedeanModels.TwistedCapelliIdentityOnGroup) {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (g : GL (Fin n) 𝕜) :
    capelli (MonoidHom.id _) (((n : ℂ) - 1) / 2) f g = cc g.val.det * partialDerivDet f g := by
  simpa [rA, ArchimedeanWhittaker.ch] using hA 𝕜 n f (0, 0) g hf

variable {ν : Measure (GL (Fin n) 𝕜)} {c : GL (Fin n) 𝕜 → ℂ} {l : Multiset ℂ}

theorem key [MeasurableSpace 𝕜] (hA : ArchimedeanModels.TwistedCapelliIdentityOnGroup) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (hν : ∀ F, GeneralLinearIntegral μ F = ∫ x, F x ∂ν) (hc : Continuous c) (hW : DeterminantOperators.WAt (MonoidHom.id _) c l)
    (s : ℂ) (i1 : IntegrableOn (TwistedCoefficientIntegrand c s) (CutoffPositiveDeterminantSet n 𝕜) ν) (i2 : IntegrableOn (TwistedCoefficientIntegrand c (s + 2 / dd 𝕜)) (CutoffPositiveDeterminantSet n 𝕜) ν) {B : ℝ → ℂ} (hB : Bc n B) (hb : Bc n (deriv^[n] B)) :
    (2 / (dd 𝕜 : ℂ)) ^ n * ∫ g in CutoffPositiveDeterminantSet n 𝕜, deriv^[n] B (NN (vl g)) * TwistedCoefficientIntegrand c (s + 2 / dd 𝕜) g ∂ν = (-1) ^ n * (l.map (s + ·)).prod * ∫ g in CutoffPositiveDeterminantSet n 𝕜, B (NN (vl g)) * TwistedCoefficientIntegrand c s g ∂ν := by
  let ρ : ℝ → ℂ := fun r => (Real.smoothTransition (r - 1) : ℝ)
  have h : ContDiff ℝ ∞ ρ := ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have h0 : ∀ r, r < 1 → ρ r = 0 := fun r hr => by simp only [ρ]; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
  have h1 : ∀ r, 2 < r → ρ r = 1 := fun r hr => by simp only [ρ]; rw [Real.smoothTransition.one_of_one_le (by linarith)]; simp
  have g1 : Gd fun g : GL (Fin n) 𝕜 => B (NN (vl g)) := ⟨_, good_rad hB, rfl⟩
  have g2 : Gd fun g : GL (Fin n) 𝕜 => deriv^[n] B (NN (vl g)) := ⟨_, good_rad hb, rfl⟩
  obtain ⟨E, e1, e2⟩ := capelli_cutoff_mul_eq_add_error h (rho_th h h0 h1) g1 (((n : ℂ) - 1) / 2)
  have d1 := dom h h0 h1 g1 (continuous_Ws hc s) i1
  have d2 := dom h h0 h1 g2 (continuous_Ws hc _) i2
  have d3 := e1.lim (continuous_Ws hc s) i1
  have t1 := d1.2.const_mul ((-1) ^ n * (l.map (s + ·)).prod)
  have t2 := (d2.2.const_mul ((2 / (dd 𝕜 : ℂ)) ^ n)).add d3.2
  rw [one_mul] at t1
  rw [one_mul, add_zero] at t2
  refine tendsto_nhds_unique_of_eventuallyEq t2 t1 ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have := hW μ hμ _ (0, s) 1 (cutoff_isTestFunction h h0 hB t)
  rw [GodementJacquetIntegralLeft, GodementJacquetIntegralLeft, hν, hν, show rA 𝕜 (0, s) = s by simp [rA]] at this
  beta_reduce
  rw [← integral_const_mul, ← integral_add ((d2.1 t ht).const_mul _) (d3.1 t ht)]
  convert this using 2
  · funext g
    have a1 := capelli_eq_det_mul_pdet hA (ArchimedeanHaarMeasure.smooth_mul₂ (smooth_cutoff₂ h t) g1.sm) g
    rw [e2, capelli_eq_det_mul_pdet hA g1.sm, pdet_radial_eq_iterate_deriv hB.1] at a1
    have a2 : DeterminantOperators.MatrixDetOperator (fun x : Mx n 𝕜 => ρ (t * Hh x) * B (NN x)) g.val = partialDerivDet (fun g => ct ρ t g * B (NN (vl g))) g := extendZero_apply_toMatrix _ g
    have a3 : cc g.val.det * conj (cc g.val.det) = uu g := cc_sq _
    have a4 : cc (dt g).val = cc g.val.det := rfl
    rw [a2, character_add_e1, Ws_add_two_div_dd, a4, ← a3]
    simp only [one_mul, MonoidHom.id_apply, TwistedCoefficientIntegrand]
    linear_combination (c g * ArchimedeanWhittaker.ch (0, s) (dt g) * (md (dt g).val ^ (((n : ℝ) - 1) / 2) : ℝ)) * a1
  · congr 1; funext g
    simp only [one_mul, MonoidHom.id_apply, TwistedCoefficientIntegrand, ct, vl, mul_assoc]

end GeneralLinearForms.Proofs₂.TemperedSphericalParameters_loc
