import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinKernels

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜]

theorem modulus_map_mul (x y : 𝕜) : md (x * y) = md x * md y := by
  simp only [md, norm_mul, mul_pow]
theorem md_pos {x : 𝕜} (h : x ≠ 0) : 0 < md x := pow_pos (norm_pos_iff.2 h) _
theorem continuous_modulus₆ : Continuous (md : 𝕜 → ℝ) := by unfold md; fun_prop
theorem modulus_units_pos (t : 𝕜ˣ) : 0 < md t.val := md_pos t.ne_zero
theorem modulus_one₆ : md (1 : 𝕜) = 1 := by simp [md]
theorem modulus_units_inv (t : 𝕜ˣ) : md (t⁻¹ : 𝕜ˣ).val = (md t.val)⁻¹ := by
  simp only [md, Units.val_inv_eq_inv_val, norm_inv, inv_pow]

def w (t : 𝕜ˣ) : ℂ := cc t.val / ‖t.val‖
def lg (t : 𝕜ˣ) : ℝ := Real.log (md t.val)

theorem quasiChar_eq_zpow_mul_exp (x : CharacterEntry) (t : 𝕜ˣ) : ch x t = w t ^ x.1 * exp (x.2 * lg t) := rfl
theorem logModulus_mul (t u : 𝕜ˣ) : lg (t * u) = lg t + lg u := by
  simp only [lg, Units.val_mul, modulus_map_mul]
  exact Real.log_mul (modulus_units_pos t).ne' (modulus_units_pos u).ne'
theorem logModulus_one : lg (1 : 𝕜ˣ) = 0 := by simp [lg, modulus_one₆]
theorem continuous_logModulus : Continuous (lg : 𝕜ˣ → ℝ) := by
  unfold lg
  exact Continuous.log (continuous_modulus₆.comp Units.continuous_val) (fun t => (modulus_units_pos t).ne')

section
variable (h : St_rc)
include h
theorem nrm (x : 𝕜) : ‖cc x‖ = ‖x‖ := ((h 𝕜).1 x x).2.2
theorem w_norm (t : 𝕜ˣ) : ‖w t‖ = 1 := by
  have : ‖t.val‖ ≠ 0 := norm_ne_zero_iff.2 t.ne_zero
  simp [w, nrm h, this]
theorem w_ne (t : 𝕜ˣ) : w t ≠ 0 := by
  intro h0; have := w_norm h t; rw [h0] at this; simp at this
theorem w_mul (t u : 𝕜ˣ) : w (t * u) = w t * w u := by
  simp only [w, Units.val_mul, ((h 𝕜).1 _ _).2.1, norm_mul, ofReal_mul]
  rw [mul_div_mul_comm]
theorem w_one : w (1 : 𝕜ˣ) = 1 := by simp [w, (h 𝕜).2.1]
theorem w_cont : Continuous (w : 𝕜ˣ → ℂ) := by
  unfold w
  refine Continuous.div ((h 𝕜).2.2.1.comp Units.continuous_val)
    (continuous_ofReal.comp (continuous_norm.comp Units.continuous_val)) fun t => ?_
  exact ofReal_ne_zero.2 (norm_ne_zero_iff.2 t.ne_zero)
theorem continuous_quasiChar (x : CharacterEntry) : Continuous (ch x : 𝕜ˣ → ℂ) := by
  have : (ch x : 𝕜ˣ → ℂ) = fun t => w t ^ x.1 * exp (x.2 * lg t) := rfl
  rw [this]
  refine ((w_cont h).zpow₀ x.1 fun t => Or.inl (w_ne h t)).mul ?_
  exact continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp continuous_logModulus))
theorem quasiChar_apply_one (x : CharacterEntry) : ch x (1 : 𝕜ˣ) = 1 := by simp [quasiChar_eq_zpow_mul_exp, w_one h, logModulus_one]
theorem quasiChar_apply_mul (x : CharacterEntry) (t u : 𝕜ˣ) : ch x (t * u) = ch x t * ch x u := by
  simp only [quasiChar_eq_zpow_mul_exp, w_mul h, logModulus_mul, mul_zpow, ofReal_add, mul_add, exp_add]; ring
theorem quasiChar_ne_zero (x : CharacterEntry) (t : 𝕜ˣ) : ch x t ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (w_ne h t)) (exp_ne_zero _)
theorem quasiChar_apply_inv (x : CharacterEntry) (t : 𝕜ˣ) : ch x t⁻¹ = (ch x t)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← quasiChar_apply_mul h, inv_mul_cancel, quasiChar_apply_one h]
theorem quasiChar_add (x y : CharacterEntry) (t : 𝕜ˣ) : ch (x + y) t = ch x t * ch y t := by
  simp only [quasiChar_eq_zpow_mul_exp, Prod.fst_add, Prod.snd_add, zpow_add₀ (w_ne h t), add_mul, exp_add]; ring
theorem quasiChar_zero (t : 𝕜ˣ) : ch (0 : CharacterEntry) t = 1 := by simp [quasiChar_eq_zpow_mul_exp]
theorem quasiChar_neg (x : CharacterEntry) (t : 𝕜ˣ) : ch (-x) t = (ch x t)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← quasiChar_add h, neg_add_cancel, quasiChar_zero h]
theorem norm_quasiChar (x : CharacterEntry) (t : 𝕜ˣ) : ‖ch x t‖ = md t.val ^ x.2.re := by
  rw [quasiChar_eq_zpow_mul_exp, norm_mul, norm_zpow, w_norm h, _root_.one_zpow, one_mul, norm_exp, Real.rpow_def_of_pos (modulus_units_pos t)]
  simp [lg, mul_comm]
theorem quasiChar_eq_angular_mul_exp_log_modulus (x : CharacterEntry) (t : 𝕜ˣ) : ch x t = ch (x.1, 0) t * exp (x.2 * Real.log (md t.val)) := by
  simp [quasiChar_eq_zpow_mul_exp, lg]
end
end GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties
