import Gln.Functoriality.SmallRank.TraceFormula.EulerPoincarePairs.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.ParametricIntegrals
import Gln.Functoriality.SmallRank.AutomorphicForms.Cuspidality.SupercuspidalComponent
section
open scoped ComplexConjugate Classical
open MeasureTheory Filter Matrix Complex
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
noncomputable section
namespace QuaternionJacquetLanglands.LoweringOperator
def DiagonalSignMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
def SwapMatrix₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
theorem rot_val (θ : ℝ) : (rot θ).val = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := rfl
theorem diagonal_dg_val (s r : ℝ) : (dg s r).val = !![Real.exp (s / 2 + r), 0; 0, Real.exp (s / 2 - r)] := rfl
theorem rot_exp (θ : ℝ) : rot θ = matrixExpGL AutomorphicRepresentationsGL.CM.RotationGeneratorMatrix θ := Units.ext (AutomorphicRepresentationsGL.CM.exp_W θ).symm
theorem dg_zero_eq_expG_Hm (r : ℝ) : dg 0 r = matrixExpGL DiagonalSignMatrix r := Units.ext (by
  rw [DiagonalSignMatrix, AutomorphicRepresentationsGL.CM.exp_D, diagonal_dg_val]; simp)
theorem rot_add (a b : ℝ) : rot (a + b) = rot a * rot b := by simp only [rot_exp, expG_add]
theorem rot_zero : rot 0 = 1 := by simp only [rot_exp, expG_zero]
theorem diagonal_dg_zero_zero : dg 0 0 = 1 := by simp only [dg_zero_eq_expG_Hm, expG_zero]
theorem rot_per (a : ℝ) : rot (2 * Real.pi + a) = rot a := Units.ext (by
  rw [rot_val, rot_val, add_comm, Real.cos_add_two_pi, Real.sin_add_two_pi])
theorem diagonal_dg_eq_mul (s r : ℝ) : dg s r = dg s 0 * dg 0 r := Units.ext (by
  simp [diagonal_dg_val, ← Real.exp_add, sub_eq_add_neg])
theorem scalar_dg_central (s : ℝ) (g : RealGL2) : g * dg s 0 = dg s 0 * g := Units.ext (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal_dg_val, mul_apply, mul_comm])
theorem diagonalElement_zero_inv (r : ℝ) : (dg 0 r)⁻¹ = dg 0 (-r) := by simp only [dg_zero_eq_expG_Hm, expG_neg]
theorem rot_cont : Continuous rot := by
  rw [show rot = matrixExpGL AutomorphicRepresentationsGL.CM.RotationGeneratorMatrix from funext rot_exp]; exact continuous_expG _
theorem continuous_diagonal_dg_zero : Continuous (dg 0) := by
  rw [show dg 0 = matrixExpGL DiagonalSignMatrix from funext dg_zero_eq_expG_Hm]; exact continuous_expG _
theorem cartan (g : RealGL2) (h : 0 < g.val.det) : ∃ a s r b, g = rot a * dg s r * rot b := by
  obtain ⟨s, hs⟩ : ∃ s, Real.exp (s / 2) ^ 2 = g.val.det :=
    ⟨Real.log g.val.det, by rw [sq, ← Real.exp_add, add_halves, Real.exp_log h]⟩
  have he := Real.exp_pos (s / 2)
  obtain ⟨r, hr⟩ : ∃ r, Real.exp (s / 2) * Real.sinh r = ‖qq g‖ :=
    ⟨Real.arsinh (‖qq g‖ / Real.exp (s / 2)), by rw [Real.sinh_arsinh]; field_simp⟩
  have p1 : (pp g).re = (g.val 0 0 + g.val 1 1) / 2 := by simp [pp]
  have p2 : (pp g).im = (g.val 0 1 - g.val 1 0) / 2 := by simp [pp]
  have q1 : (qq g).re = (g.val 0 0 - g.val 1 1) / 2 := by simp [qq]
  have q2 : (qq g).im = (g.val 0 1 + g.val 1 0) / 2 := by simp [qq]
  have hp : Real.exp (s / 2) * Real.cosh r = ‖pp g‖ := by
    refine (pow_left_inj₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
    rw [mul_pow, Real.cosh_sq, mul_add, ← mul_pow, hr, hs, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply,
      p1, p2, q1, q2, det_fin_two]
    ring
  have a1 := norm_mul_cos_arg (pp g)
  have a2 := norm_mul_sin_arg (pp g)
  have a3 := norm_mul_cos_arg (qq g)
  have a4 := norm_mul_sin_arg (qq g)
  rw [← hp] at a1 a2
  rw [← hr] at a3 a4
  obtain ⟨a, b, h1, h2⟩ : ∃ a b, arg (pp g) = a + b ∧ arg (qq g) = b - a :=
    ⟨(arg (pp g) - arg (qq g)) / 2, (arg (pp g) + arg (qq g)) / 2, by ring, by ring⟩
  rw [h1, p1, Real.cos_add, Real.cosh_eq] at a1
  rw [h1, p2, Real.sin_add, Real.cosh_eq] at a2
  rw [h2, q1, Real.cos_sub, Real.sinh_eq] at a3
  rw [h2, q2, Real.sin_sub, Real.sinh_eq] at a4
  refine ⟨a, s, r, b, Units.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot_val, diagonal_dg_val, mul_apply, sub_eq_add_neg, Real.exp_add] <;> linarith
theorem det_c (a s r b : ℝ) : (rot a * dg s r * rot b).val.det = Real.exp s := by
  have : ∀ t, (rot t).val.det = 1 := fun t => by
    rw [rot_val, det_fin_two_of]; nlinarith [Real.sin_sq_add_cos_sq t]
  simp only [Units.val_mul, det_mul, this, diagonal_dg_val, det_fin_two_of, ← Real.exp_add]
  simp
theorem ls_rot_mul_dg_mul_rot (a s r b : ℝ) : ls (rot a * dg s r * rot b) = s := by rw [ls, det_c, Real.log_exp]
theorem uu_rot_mul_dg_mul_rot (a s r b : ℝ) : uu (rot a * dg s r * rot b) = Real.sinh r ^ 2 := by
  rw [uu, det_c, div_eq_iff (Real.exp_pos s).ne', Complex.sq_norm, normSq_apply]
  have e : Real.exp s = Real.exp (s / 2) ^ 2 := by rw [sq, ← Real.exp_add, add_halves]
  rw [e, Real.sinh_eq]
  simp only [qq, div_ofNat_re, div_ofNat_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
  simp [rot_val, diagonal_dg_val, mul_apply, sub_eq_add_neg, Real.exp_add]
  have h1 := Real.sin_sq_add_cos_sq a
  have h2 := Real.sin_sq_add_cos_sq b
  generalize Real.exp (s / 2) = E
  generalize Real.exp r = x
  generalize Real.exp (-r) = y
  linear_combination (E ^ 2 * (x - y) ^ 2 / 4 * (Real.sin b ^ 2 + Real.cos b ^ 2)) * h1 + (E ^ 2 * (x - y) ^ 2 / 4) * h2
variable {Φ : RealGL2 → ℂ}
theorem hasDerivAt_mul_expG_mul (h : SmoothG Φ) (X) (g k : RealGL2) (t : ℝ) : HasDerivAt (fun t => Φ (g * matrixExpGL X t * k))
    (lD ((k⁻¹).val * X * (k⁻¹⁻¹).val) Φ (g * matrixExpGL X t * k)) t := by
  have := hasDerivAt_lD_of_smoothG h ((k⁻¹).val * X * (k⁻¹⁻¹).val) (g * matrixExpGL X t * k)
  simp only [expG_conj] at this
  have h2 := HasDerivAt.comp_sub_const t t (by rwa [sub_self])
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  simp only [inv_inv, mul_assoc, mul_inv_cancel_left, ← mul_assoc (matrixExpGL X t), ← expG_add, add_sub_cancel]
theorem cont (h : SmoothG Φ) : Continuous Φ := smoothG_continuous_comp h (γ := id) fun a b =>
  Units.continuous_val.matrix_elem a b
theorem lD_Wm_of_weight_two (w : Wt (MonoidHom.id _) 2 Φ) (g) : lD AutomorphicRepresentationsGL.CM.RotationGeneratorMatrix Φ g = 2 * I * Φ g := by
  refine lD_eq_of_hasDerivAt ?_
  have e : ∀ t : ℝ, Φ (g * matrixExpGL AutomorphicRepresentationsGL.CM.RotationGeneratorMatrix t) = cexp (t * (2 * I)) * Φ g := fun t => by
    rw [← rot_exp]; have := w g t; simp only [MonoidHom.id_apply] at this; rw [this]; congr 2; push_cast; ring
  simp only [e]
  simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (2 * I)).cexp).mul_const (Φ g)
theorem lowering_eq_zero_polar_coordinates (h : SmoothG Φ) (w : Wt (MonoidHom.id _) 2 Φ) (g) (L : dS (MonoidHom.id _) (-1) Φ g = 0) (r : ℝ) :
    lD (((dg 0 r)⁻¹).val * AutomorphicRepresentationsGL.CM.RotationGeneratorMatrix * ((dg 0 r)⁻¹⁻¹).val) Φ g =
      (Real.cosh (2 * r) : ℂ) * (2 * I * Φ g) + (Real.sinh (2 * r) : ℂ) * I * lD DiagonalSignMatrix Φ g := by
  have e : ((dg 0 r)⁻¹).val * AutomorphicRepresentationsGL.CM.RotationGeneratorMatrix * ((dg 0 r)⁻¹⁻¹).val =
      Real.cosh (2 * r) • AutomorphicRepresentationsGL.CM.RotationGeneratorMatrix + (-Real.sinh (2 * r)) • SwapMatrix₂ := by
    rw [inv_inv, diagonalElement_zero_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagonal_dg_val, mul_apply, AutomorphicRepresentationsGL.CM.RotationGeneratorMatrix, SwapMatrix₂, ← Real.exp_add, Real.cosh_eq, Real.sinh_eq, two_mul] <;> ring
  have e2 := congrFun ((lX h).map_add (Real.cosh (2 * r) • AutomorphicRepresentationsGL.CM.RotationGeneratorMatrix) ((-Real.sinh (2 * r)) • SwapMatrix₂)) g
  rw [map_smul, map_smul] at e2
  have e3 : lD DiagonalSignMatrix Φ g = I * lD SwapMatrix₂ Φ g := by
    have : (lD DiagonalSignMatrix Φ g + (-1) * I * lD SwapMatrix₂ Φ g) / 2 = 0 := L
    linear_combination 2 * this
  rw [e, ← lD_Wm_of_weight_two w, e3]
  refine e2.trans ?_
  change Real.cosh (2 * r) • lD AutomorphicRepresentationsGL.CM.RotationGeneratorMatrix Φ g + (-Real.sinh (2 * r)) • lD SwapMatrix₂ Φ g = _
  simp only [real_smul, ofReal_neg]
  linear_combination (-(Real.sinh (2 * r) : ℂ) * lD SwapMatrix₂ Φ g) * I_mul_I
theorem avg (h : SmoothG Φ) (w : Wt (MonoidHom.id _) 2 Φ)
    (L : ∀ g : RealGL2, 0 < g.val.det → dS (MonoidHom.id _) (-1) Φ g = 0) (m : ℤ) {ρ ρ' : ℝ → ℝ}
    (hd : ∀ r, HasDerivAt ρ (ρ' r) r) (hc : Continuous ρ')
    (he : ∀ r, r ≠ 0 → ∃ c, ρ' r = c * (2 * Real.cosh (2 * r) - m) ∧ ρ r = c * Real.sinh (2 * r)) (a R : ℝ) :
    ρ R * ∫ θ in (0 : ℝ)..2 * Real.pi, cexp (-(m * θ * I)) * Φ (rot a * rot θ * dg 0 R) =
      ρ 0 * ∫ θ in (0 : ℝ)..2 * Real.pi, cexp (-(m * θ * I)) * Φ (rot a * rot θ * dg 0 0) := by
  have cρ : Continuous ρ := continuous_iff_continuousAt.2 fun r => (hd r).continuousAt
  have c1 := cont h
  have c2 := cont (smoothG_lieDerivative h DiagonalSignMatrix)
  have c3 := rot_cont
  have c4 := continuous_diagonal_dg_zero
  let W : ℝ → ℝ → ℂ := fun θ r => cexp (-(m * θ * I)) *
    (ρ' r * Φ (rot a * rot θ * dg 0 r) + ρ r * lD DiagonalSignMatrix Φ (rot a * rot θ * dg 0 r))
  have cW : Continuous W.uncurry := by unfold W Function.uncurry; fun_prop
  have dW : ∀ θ r : ℝ, HasDerivAt (fun r => ρ r * (cexp (-(m * θ * I)) * Φ (rot a * rot θ * dg 0 r))) (W θ r) r := by
    intro θ r
    have := hasDerivAt_mul_expG_mul h DiagonalSignMatrix (rot a * rot θ) 1 r
    simp only [← dg_zero_eq_expG_Hm, mul_one, inv_one, Units.val_one, one_mul] at this
    exact ((hd r).ofReal_comp.mul (this.const_mul _)).congr_deriv (by simp only [W]; ring)
  have z : ∀ r, r ≠ 0 → ∫ θ in (0 : ℝ)..2 * Real.pi, W θ r = 0 := by
    intro r hr
    obtain ⟨c, e1, e2⟩ := he r hr
    have d : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => -(c * I) * (cexp (-(m * θ * I)) * Φ (rot a * rot θ * dg 0 r))) (W θ r) θ := by
      intro θ
      have := hasDerivAt_mul_expG_mul h AutomorphicRepresentationsGL.CM.RotationGeneratorMatrix (rot a) (dg 0 r) θ
      simp only [← rot_exp] at this
      rw [lowering_eq_zero_polar_coordinates h w _ (L _ (by
        have := det_c (a + θ) 0 r 0
        rw [rot_zero, mul_one, rot_add] at this
        rw [this]; positivity))] at this
      have d2 : HasDerivAt (fun θ : ℝ => cexp (-(m * θ * I))) (cexp (-(m * θ * I)) * -(m * I)) θ := by
        simpa using ((((hasDerivAt_id θ).ofReal_comp.const_mul (m : ℂ)).mul_const I).neg).cexp
      refine ((d2.mul this).const_mul _).congr_deriv ?_
      simp only [W, e1, e2]
      push_cast
      linear_combination (c * cexp (-(m * θ * I)) * ((m - 2 * Complex.cosh (2 * r)) * Φ (rot a * rot θ * dg 0 r) -
        Complex.sinh (2 * r) * lD DiagonalSignMatrix Φ (rot a * rot θ * dg 0 r))) * I_mul_I
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => d θ)
      ((cW.uncurry_right r).intervalIntegrable _ _)]
    have := rot_per 0
    rw [add_zero] at this
    have e : cexp (-(m * (2 * Real.pi : ℝ) * I)) = 1 := by
      rw [← exp_int_mul_two_pi_mul_I (-m)]; congr 1; push_cast; ring
    rw [this, e]; simp
  have s := intervalIntegral_intervalIntegral_swap (F := W) (a := 0) (b := 2 * Real.pi) (c := 0) (d := R)
    ((cW.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
  rw [intervalIntegral.integral_congr_ae (g := fun _ => 0) (a := 0) (b := R)
    (by filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with r hr _ using z r hr)] at s
  simp only [fun θ => intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R) (fun r _ => dW θ r)
    ((cW.uncurry_left θ).intervalIntegrable _ _)] at s
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_zero, sub_eq_zero] at s
  exact s
theorem ee (x : ℂ) : cexp (-x) * cexp x = 1 := by rw [← Complex.exp_add]; simp
theorem left_weight_two_component (h : SmoothG Φ) (w : Wt (MonoidHom.id _) 2 Φ)
    (L : ∀ g : RealGL2, 0 < g.val.det → dS (MonoidHom.id _) (-1) Φ g = 0) (a R : ℝ) :
    (Real.cosh R ^ 2 : ℝ) * ∫ θ in (0 : ℝ)..2 * Real.pi, cexp (-((2 : ℤ) * θ * I)) * Φ (rot a * rot θ * dg 0 R) =
      2 * Real.pi * (cexp ((2 : ℤ) * a * I) * Φ 1) := by
  rw [avg h w L 2 (ρ := fun r => Real.cosh r ^ 2) (ρ' := fun r => 2 * Real.cosh r * Real.sinh r)
    (fun r => ((Real.hasDerivAt_cosh r).fun_pow 2).congr_deriv (by simp)) (by fun_prop) (fun r hr =>
      ⟨Real.cosh r / (2 * Real.sinh r), by
        have := Real.sinh_ne_zero.2 hr
        rw [Real.cosh_two_mul, Real.cosh_sq]; field_simp; push_cast; ring, by
        have := Real.sinh_ne_zero.2 hr
        rw [Real.sinh_two_mul]; field_simp⟩)]
  have : ∀ θ : ℝ, cexp (-((2 : ℤ) * θ * I)) * Φ (rot a * rot θ * dg 0 0) = cexp ((2 : ℤ) * a * I) * Φ 1 := fun θ => by
    have e1 := w (rot a) θ
    have e2 := w 1 a
    simp only [MonoidHom.id_apply, one_mul] at e1 e2
    rw [diagonal_dg_zero_zero, mul_one, e1, ← mul_assoc, ee, one_mul, e2]
  simp only [this]
  simp
  ring
theorem left_weight_neg_two_component_eq_zero (h : SmoothG Φ) (w : Wt (MonoidHom.id _) 2 Φ)
    (L : ∀ g : RealGL2, 0 < g.val.det → dS (MonoidHom.id _) (-1) Φ g = 0) (a R : ℝ) :
    (Real.sinh R ^ 2 : ℝ) * ∫ θ in (0 : ℝ)..2 * Real.pi, cexp (-((-2 : ℤ) * θ * I)) * Φ (rot a * rot θ * dg 0 R) = 0 := by
  rw [avg h w L (-2) (ρ := fun r => Real.sinh r ^ 2) (ρ' := fun r => 2 * Real.sinh r * Real.cosh r)
    (fun r => ((Real.hasDerivAt_sinh r).fun_pow 2).congr_deriv (by simp)) (by fun_prop) (fun r hr =>
      ⟨Real.sinh r / (2 * Real.cosh r), by
        have := (Real.cosh_pos r).ne'
        rw [Real.cosh_two_mul, Real.sinh_sq]; field_simp; push_cast; ring, by
        have := (Real.cosh_pos r).ne'
        rw [Real.sinh_two_mul]; field_simp⟩)]
  simp
end QuaternionJacquetLanglands.LoweringOperator
end
end
section
open scoped ComplexConjugate Classical Topology
open MeasureTheory Filter Matrix Complex
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
noncomputable section
namespace QuaternionJacquetLanglands.LoweringOperator
variable {Φ : RealGL2 → ℂ} {G : ℝ × ℝ → ℂ}
theorem red (w : Wt (MonoidHom.id _) 2 Φ) (z : ∀ s g, Φ (dg s 0 * g) = Φ g) (g : RealGL2) (s r b : ℝ) :
    Φ (g * dg s r * rot b) = cexp ((2 : ℤ) * b * I) * Φ (g * dg 0 r) := by
  have := w (g * dg s r) b
  simp only [MonoidHom.id_apply] at this
  rw [this, diagonal_dg_eq_mul, ← mul_assoc, scalar_dg_central, mul_assoc (dg s 0), z]
theorem lw {m : ℤ} (l : ∀ θ g, Φ (rot θ * g) = cexp (m * θ * I) * Φ g) (a R : ℝ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, cexp (-(m * θ * I)) * Φ (rot a * rot θ * dg 0 R) =
      2 * Real.pi * Φ (rot a * dg 0 R) := by
  have : ∀ θ : ℝ, cexp (-(m * θ * I)) * Φ (rot a * rot θ * dg 0 R) = Φ (rot a * dg 0 R) := fun θ => by
    rw [← rot_add, add_comm, rot_add, mul_assoc (rot θ), l, ← mul_assoc, ee, one_mul]
  simp only [this]
  simp
theorem bound (h : IsContinuousCompactSupport₈ G) : ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ × ℝ, R ≤ |x.1| ∨ R ≤ x.2 → G x = 0 := by
  obtain ⟨R, h0, hR⟩ := h.2.isCompact.isBounded.subset_ball_lt 0 0
  refine ⟨R, h0, fun x hx => image_eq_zero_of_notMem_tsupport fun hm => ?_⟩
  have := hR hm
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at this
  rcases hx with hx | hx
  · linarith [this.1]
  · linarith [this.2, le_abs_self x.2]
theorem tail_integral_eq_zero {R : ℝ} (hR : ∀ x : ℝ × ℝ, R ≤ |x.1| ∨ R ≤ x.2 → G x = 0) {s u : ℝ} (h : R ≤ |s| ∨ R ≤ u) :
    tl G s u = 0 := setIntegral_eq_zero_of_forall_eq_zero fun _ ht => hR _ (h.imp id fun h => h.trans (le_of_lt ht))
theorem tail_integral_eq_neg_intervalIntegral (h : IsContinuousCompactSupport₈ G) {R : ℝ} (hR : ∀ x : ℝ × ℝ, R ≤ |x.1| ∨ R ≤ x.2 → G x = 0) (s u : ℝ) :
    tl G s u = -∫ t in R..u, G (s, t) := by
  have c : Continuous fun t => G (s, t) := h.1.comp (by fun_prop)
  have i : IntegrableOn (fun t => G (s, t)) (Set.Ioi R) :=
    integrableOn_zero.congr_fun (fun t ht => (hR (s, t) (Or.inr (le_of_lt ht))).symm) measurableSet_Ioi
  have := intervalIntegral.integral_interval_add_Ioi' (c.intervalIntegrable u R) i
  rw [show ∫ t in Set.Ioi R, G (s, t) = 0 from tail_integral_eq_zero hR (Or.inr le_rfl), add_zero] at this
  rw [← intervalIntegral.integral_symm, this, tl]
def EvenWeightedTailCombination (G : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ := (G (x.1, |x.2|) + tl G x.1 |x.2| / (1 + (|x.2| : ℝ))) / (1 + (|x.2| : ℝ))
theorem ne1 {u : ℝ} (h : 0 ≤ u) : (1 + u : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + u : ℝ) ≠ 0)
theorem cc_FF_of_cc (h : IsContinuousCompactSupport₈ G) : IsContinuousCompactSupport₈ (EvenWeightedTailCombination G) := by
  obtain ⟨R, h0, hR⟩ := bound h
  have hG := h.1
  have c : Continuous fun x : ℝ × ℝ => tl G x.1 |x.2| := by
    simp only [tail_integral_eq_neg_intervalIntegral h hR]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (x : ℝ × ℝ) t => G (x.1, t)) (by unfold Function.uncurry; fun_prop) (by fun_prop)).neg
  refine ⟨Continuous.div (Continuous.add (by fun_prop) (c.div (by fun_prop) fun x => ne1 (abs_nonneg _)))
    (by fun_prop) fun x => ne1 (abs_nonneg _), HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx => ?_⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, not_and_or] at hx
  have : R ≤ |x.1| ∨ R ≤ |x.2| := hx.imp (fun h => (not_le.1 h).le) fun h => (not_le.1 h).le
  rw [EvenWeightedTailCombination, tail_integral_eq_zero hR this, hR (x.1, |x.2|) this]; simp
theorem integral_evenWeightedTailCombination (h : IsContinuousCompactSupport₈ G) (s : ℝ) : ∫ u in Set.Ioi (0 : ℝ), EvenWeightedTailCombination G (s, u) = tl G s 0 := by
  obtain ⟨R, h0, hR⟩ := bound h
  have c : Continuous fun t => G (s, t) := h.1.comp (by fun_prop)
  have i : Integrable fun u => EvenWeightedTailCombination G (s, u) := by
    refine ((cc_FF_of_cc h).1.comp (by fun_prop : Continuous fun u : ℝ => (s, u))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx => ?_)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at hx
    simp only [Function.comp, EvenWeightedTailCombination]
    rw [tail_integral_eq_zero hR (Or.inr hx.le), hR (s, |x|) (Or.inr hx.le)]; simp
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun u : ℝ => -tl G s u / (1 + u)) (m := 0) ?_
    i.integrableOn ?_]
  · simp
  · intro u hu
    have d : HasDerivAt (fun u => -tl G s u) (G (s, u)) u := by
      simp only [tail_integral_eq_neg_intervalIntegral h hR, neg_neg]
      exact (c.integral_hasStrictDerivAt R u).hasDerivAt
    have n := ne1 (u := u) hu
    refine (d.fun_div ((hasDerivAt_id u).ofReal_comp.const_add 1) n).congr_deriv ?_
    simp only [EvenWeightedTailCombination, abs_of_nonneg (show 0 ≤ u from hu), id]
    field_simp
    push_cast
    ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop R] with u hu
    rw [tail_integral_eq_zero hR (Or.inr hu)]; simp
theorem fG_true_diagonal (G : ℝ × ℝ → ℂ) (s r : ℝ) :
    fG G true (dg s r) = (Real.cosh r ^ 2 : ℝ) * EvenWeightedTailCombination G (s, Real.sinh r ^ 2) := by
  have e : dg s r = rot 0 * dg s r * rot 0 := by simp [rot_zero]
  have h1 := det_c 0 s r 0
  have h2 := ls_rot_mul_dg_mul_rot 0 s r 0
  have h3 := uu_rot_mul_dg_mul_rot 0 s r 0
  rw [← e] at h1 h2 h3
  obtain ⟨x, hx, p⟩ : ∃ x : ℝ, 0 < x ∧ pp (dg s r) = x :=
    ⟨(Real.exp (s / 2 + r) + Real.exp (s / 2 - r)) / 2, by positivity, by simp [pp, diagonal_dg_val]⟩
  have n := ne1 (sq_nonneg (Real.sinh r))
  have n2 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [fG, if_pos (h1 ▸ Real.exp_pos s), if_pos rfl, h2, h3, p, conj_ofReal, norm_real, Real.norm_eq_abs, sq_abs, EvenWeightedTailCombination,
    abs_of_nonneg (sq_nonneg _), Real.cosh_sq', ofReal_add, ofReal_one, ofReal_pow x]
  field_simp
theorem point (h : SmoothG Φ) (w : Wt (MonoidHom.id _) 2 Φ) (z : ∀ s g, Φ (dg s 0 * g) = Φ g)
    (L : ∀ g : RealGL2, 0 < g.val.det → dS (MonoidHom.id _) (-1) Φ g = 0) (T : HasWeightType₂ 2 2 (fG G true)) (g : RealGL2) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, fG G true g * (cexp (-((2 : ℤ) * θ * I)) * Φ (rot θ * g)) =
      (if 0 < g.val.det then EvenWeightedTailCombination G (ls g, uu g) else 0) * (2 * Real.pi * Φ 1) := by
  rw [intervalIntegral.integral_const_mul]
  split_ifs with hg
  · obtain ⟨a, s, r, b, rfl⟩ := cartan g hg
    have e : ∀ θ : ℝ, cexp (-((2 : ℤ) * θ * I)) * Φ (rot θ * (rot a * dg s r * rot b)) =
        cexp ((2 : ℤ) * b * I) * (cexp (-((2 : ℤ) * θ * I)) * Φ (rot a * rot θ * dg 0 r)) := fun θ => by
      rw [← mul_assoc, ← mul_assoc, red w z, ← rot_add, add_comm, rot_add]; ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, T.wt, fG_true_diagonal, ls_rot_mul_dg_mul_rot, uu_rot_mul_dg_mul_rot]
    have e1 := left_weight_two_component h w L a r
    have e2 : cexp (-(((2 : ℤ) * a + (2 : ℤ) * b) * I)) * (cexp ((2 : ℤ) * a * I) * cexp ((2 : ℤ) * b * I)) = 1 := by
      rw [← Complex.exp_add, ← add_mul, ee]
    linear_combination (cexp (-(((2 : ℤ) * a + (2 : ℤ) * b) * I)) * EvenWeightedTailCombination G (s, Real.sinh r ^ 2) *
      cexp ((2 : ℤ) * b * I)) * e1 + (EvenWeightedTailCombination G (s, Real.sinh r ^ 2) * (2 * Real.pi * Φ 1)) * e2
  · simp [fG, hg]
end QuaternionJacquetLanglands.LoweringOperator
namespace QuaternionJacquetLanglands
open LoweringOperator
theorem hol (S : RealGL2BasicProperties) (A : AbelTransformEquality) : WeightTwoKilledByLowering := by
  intro Φ h w z L
  have pi0 : (2 * Real.pi : ℂ) ≠ 0 := by simp
  refine ⟨fun μ κ hμ P f ⟨G, hG, hf⟩ => ?_, fun m l => ⟨fun hm h1 g hg => ?_, fun hm g hg => ?_⟩⟩
  · have := S.1
    have T : HasWeightType₂ 2 2 (fG G true) := S.2.2.2.1 G hG true
    have c1 := cont h
    have c2 := T.cc.1
    have c3 := rot_cont
    have i : Integrable (Function.uncurry fun (θ : ℝ) (g : RealGL2) =>
        fG G true g * (cexp (-((2 : ℤ) * θ * I)) * Φ (rot θ * g)))
        ((volume.restrict (Set.uIoc 0 (2 * Real.pi))).prod μ) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      refine IntegrableOn.mono_set ?_ (Set.prod_mono Set.uIoc_subset_uIcc subset_rfl)
      refine IntegrableOn.of_forall_sdiff_eq_zero (s := Set.uIcc 0 (2 * Real.pi) ×ˢ tsupport (fG G true))
        (ContinuousOn.integrableOn_compact (isCompact_uIcc.prod T.cc.2.isCompact)
          (Continuous.continuousOn (by unfold Function.uncurry; fun_prop)))
        (measurableSet_uIcc.prod MeasurableSet.univ) fun x hx => ?_
      have : x.2 ∉ tsupport (fG G true) := fun hh => hx.2 ⟨hx.1.1, hh⟩
      simp only [Function.uncurry, image_eq_zero_of_notMem_tsupport this, zero_mul]
    have s := intervalIntegral_integral_swap i
    have e : ∀ θ : ℝ, ∫ g, fG G true g * (cexp (-((2 : ℤ) * θ * I)) * Φ (rot θ * g)) ∂μ =
        ∫ g, fG G true g * Φ g ∂μ := fun θ => by
      rw [← integral_mul_left_eq_self (fun g => fG G true g * Φ g) (rot θ)]
      congr 1
      funext g
      have := T.wt θ 0 g
      rw [rot_zero, mul_one, ofReal_zero, mul_zero, add_zero] at this
      rw [this]; ring
    simp only [e, point h w z L T] at s
    rw [integral_mul_const, P _ (cc_FF_of_cc hG), intervalIntegral.integral_const] at s
    simp only [integral_evenWeightedTailCombination hG, sub_zero, real_smul] at s
    simp only [hf, (A G hG).2.2, integral_const_mul]
    refine mul_left_cancel₀ pi0 ?_
    push_cast at s
    rw [s]
    field_simp
  · subst hm
    obtain ⟨a, s, r, b, rfl⟩ := cartan g hg
    have e := left_weight_two_component h w L a r
    rw [lw l, h1, mul_zero, mul_zero] at e
    have n : ((Real.cosh r ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (Real.cosh_pos r) 2).ne'
    rw [red w z, (mul_eq_zero.1 ((mul_eq_zero.1 e).resolve_left n)).resolve_left pi0, mul_zero]
  · subst hm
    obtain ⟨a, s, r, b, rfl⟩ := cartan g hg
    have c1 := cont h
    have c2 := continuous_diagonal_dg_zero
    have : (fun r => Φ (rot a * dg 0 r)) = fun _ => 0 :=
      Continuous.ext_on (dense_compl_singleton 0) (by fun_prop) continuous_const fun r hr => by
        have e := left_weight_neg_two_component_eq_zero h w L a r
        rw [lw l] at e
        have n : ((Real.sinh r ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (Real.sinh_ne_zero.2 hr)
        exact (mul_eq_zero.1 ((mul_eq_zero.1 e).resolve_left n)).resolve_left pi0
    rw [red w z, congrFun this r, mul_zero]
end QuaternionJacquetLanglands
end
end
section
open scoped ContDiff Topology Pointwise
open MeasureTheory Filter Matrix Set AutomorphicRepresentationsGL.CM
noncomputable section
namespace QuaternionJacquetLanglands.RealMatrixTestFunctions
abbrev M2 := Fin 2 → Fin 2 → ℝ
def pr (m v : M2) : M2 := fun i j => ∑ c, m i c * v c j
theorem contDiff_pr : ContDiff ℝ ∞ fun p : M2 × M2 => pr p.1 p.2 :=
  contDiff_pi.2 fun i => contDiff_pi.2 fun j => by unfold pr; fun_prop
theorem map_action_compat (A B : Matrix (Fin 2) (Fin 2) ℝ) : pr (mv A) (mv B) = mv (A * B) := by
  ext i j; show ∑ c, A i c * B c j = (A * B) i j; rw [mul_apply]
abbrev en (g : RealGL2) : M2 := mv g.val
theorem continuous_en : Continuous en :=
  continuous_pi fun i => continuous_pi fun j => SymplecticTransfer.gl_entry_cont i j
theorem hasDerivAt_left_translate_expG_for_lie {f : RealGL2 → ℂ} {a : M2 → ℂ} (ha : ContDiff ℝ ∞ a) (e : ∀ g, f g = a (en g))
    (X : Matrix (Fin 2) (Fin 2) ℝ) (g : RealGL2) :
    HasDerivAt (fun t : ℝ => f (AutomorphicRepresentationsGL.matrixExpGL X (-t) * g)) (-fderiv ℝ a (en g) (pr (mv X) (en g))) 0 := by
  have c := curve 1 g X
  have d : HasFDerivAt a (fderiv ℝ a (en g)) (mv ((1 : RealGL2) * AutomorphicRepresentationsGL.matrixExpGL X (-(0 : ℝ)) * g).val) := by
    have : (1 : RealGL2) * AutomorphicRepresentationsGL.matrixExpGL X (-(0 : ℝ)) * g = g := by simp [expG_zero]
    rw [this]; exact (ha.differentiable (by simp) _).hasFDerivAt
  have c' : HasDerivAt (fun t : ℝ => mv ((1 : RealGL2) * AutomorphicRepresentationsGL.matrixExpGL X t * g).val) (mv ((1 : RealGL2).val * X * g.val)) (-(0 : ℝ)) := by
    simpa using c
  have h := (d.comp_hasDerivAt (-(0 : ℝ)) c').scomp (0 : ℝ) (hasDerivAt_neg 0)
  have e2 : mv ((1 : RealGL2).val * X * g.val) = pr (mv X) (en g) := by
    rw [map_action_compat]; simp
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
  · rw [e2]; simp
  · simp [e, Function.comp]; rfl
theorem lieL_eq_neg_fderiv {f : RealGL2 → ℂ} {a : M2 → ℂ} (ha : ContDiff ℝ ∞ a) (e : ∀ g, f g = a (en g))
    (X : Matrix (Fin 2) (Fin 2) ℝ) (g : RealGL2) : leftLieDerivative X f g = -fderiv ℝ a (en g) (pr (mv X) (en g)) :=
  (hasDerivAt_left_translate_expG_for_lie ha e X g).deriv
theorem smooth_lieL {f : RealGL2 → ℂ} {a : M2 → ℂ} (ha : ContDiff ℝ ∞ a) (e : ∀ g, f g = a (en g))
    (X : Matrix (Fin 2) (Fin 2) ℝ) : AutomorphicRepresentationsGL.SmoothG (leftLieDerivative X f) := by
  have c : ContDiff ℝ ∞ fun m : M2 => -fderiv ℝ a m (pr (mv X) m) :=
    ((ha.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_pr.comp (contDiff_const.prodMk contDiff_id))).neg
  exact ⟨_, c.contDiffOn, fun g => lieL_eq_neg_fderiv ha e X g⟩
theorem lieL_eq_zero_off_tsupport {f : RealGL2 → ℂ} (X : Matrix (Fin 2) (Fin 2) ℝ) {g : RealGL2}
    (hg : g ∉ tsupport f) : leftLieDerivative X f g = 0 := by
  have c : ContinuousAt (fun t : ℝ => AutomorphicRepresentationsGL.matrixExpGL X (-t) * g) 0 :=
    (((exp_cont X).comp continuous_neg).mul continuous_const).continuousAt
  have h : (fun t : ℝ => f (AutomorphicRepresentationsGL.matrixExpGL X (-t) * g)) =ᶠ[𝓝 0] fun _ => 0 := by
    have : f =ᶠ[𝓝 (AutomorphicRepresentationsGL.matrixExpGL X (-(0 : ℝ)) * g)] 0 := by
      simpa [expG_zero] using notMem_tsupport_iff_eventuallyEq.1 hg
    exact c.eventually this
  rw [leftLieDerivative, h.deriv_eq]; simp
theorem lieL_compactSupport_and_smooth {f : RealGL2 → ℂ} (hf : AutomorphicRepresentationsGL.SmoothG f) (hc : HasCompactSupport f) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    IsContinuousCompactSupport₈ (leftLieDerivative X f) ∧ AutomorphicRepresentationsGL.SmoothG (leftLieDerivative X f) := by
  obtain ⟨a, a1, a2⟩ := KFiniteVectors.SmoothedCuspBound.exists_contDiff_extension hf hc
  have s := smooth_lieL a1 a2 X
  exact ⟨⟨continuous_of_smoothG₃ s, HasCompactSupport.intro hc.isCompact fun g hg => lieL_eq_zero_off_tsupport X hg⟩, s⟩
def mkG (m : M2) : RealGL2 := if h : (of m).det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero (of m) h else 1
theorem ofEntries_entries_realGL2 (g : RealGL2) : mkG (en g) = g := by
  have : (of (en g)).det ≠ 0 := g.det_ne_zero
  rw [mkG, dif_pos this]; exact Units.ext rfl
theorem val_mkG {m : M2} (h : m ∈ Om (Fin 2)) : (mkG m).val = of m := by
  have h' : (of m).det ≠ 0 := h
  rw [mkG, dif_pos h']; rfl
def iv (x : M2) : M2 := fun i j => (of x)⁻¹ i j
theorem contDiffOn_iv : ContDiffOn ℝ ∞ iv (Om (Fin 2)) := contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => fun x hx => by
  simp only [iv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  have D : ContDiff ℝ ∞ fun x : M2 => (of x).det := AutomorphicRepresentationsGL.Loc.contDiff_det_matrixOf
  refine ((D.contDiffAt.inv hx).mul (AutomorphicRepresentationsGL.Loc.contDiff_det_of_entries fun c d => ?_).contDiffAt).contDiffWithinAt
  simp only [updateRow_apply, of_apply]; split_ifs <;> fun_prop
theorem en_mkG_inv {m : M2} (h : m ∈ Om (Fin 2)) : en (mkG m)⁻¹ = iv m := by
  show mv ((mkG m)⁻¹).val = _
  rw [coe_units_inv, val_mkG h]; rfl
theorem continuousOn_mkG : ContinuousOn mkG (Om (Fin 2)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Units.continuous_iff.2 ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · have c : Continuous fun x : Om (Fin 2) => x.1 i j := (continuous_apply_apply i j).comp continuous_subtype_val
    refine c.congr fun x => ?_
    show x.1 i j = (mkG x.1).val i j
    rw [val_mkG x.2]; rfl
  · have c : Continuous fun x : Om (Fin 2) => iv x.1 i j := (continuous_apply_apply i j).comp
      (continuousOn_iff_continuous_domRestrict.1 contDiffOn_iv.continuousOn)
    exact c.congr fun x => (congrFun (congrFun (en_mkG_inv x.2) i) j).symm
section int
variable {μ : Measure RealGL2} [μ.IsHaarMeasure]
theorem int_shift (f ψ : RealGL2 → ℂ) (x : RealGL2) : ∫ g, f g * ψ (x * g) ∂μ = ∫ h, f (x⁻¹ * h) * ψ h ∂μ := by
  rw [← integral_mul_left_eq_self (fun h => f (x⁻¹ * h) * ψ h) x]; simp
theorem key {f ψ : RealGL2 → ℂ} {a : M2 → ℂ} (ha : ContDiff ℝ ∞ a) (e : ∀ g, f g = a (en g))
    (hc : HasCompactSupport f) (cψ : Continuous ψ) (x₀ : RealGL2) :
    ∃ Ξ : M2 → ℂ, ContDiff ℝ ∞ Ξ ∧ (∀ᶠ x in 𝓝 x₀, ∫ g, f g * ψ (x * g) ∂μ = Ξ (en x⁻¹)) ∧
      ∀ X, fderiv ℝ Ξ (en x₀⁻¹) (pr (mv X) (en x₀⁻¹)) = -∫ g, leftLieDerivative X f g * ψ (x₀ * g) ∂μ := by
  obtain ⟨N, cN, hN⟩ := exists_compact_mem_nhds x₀
  have cK : IsCompact (N * tsupport f) := cN.mul hc.isCompact
  let z : RealGL2 → M2 × ℂ := fun h => (en h, ψ h)
  have hz : Continuous z := continuous_en.prodMk cψ
  let Θ : M2 × (M2 × ℂ) → ℂ := fun p => p.2.2 * a (pr p.1 p.2.1)
  have hΘ : ContDiff ℝ ∞ Θ := contDiff_snd.snd.mul (ha.comp (contDiff_pr.comp (contDiff_fst.prodMk contDiff_snd.fst)))
  have out {x h : RealGL2} (hx : x ∈ N) (hh : h ∉ N * tsupport f) : x⁻¹ * h ∉ tsupport f := fun m =>
    hh ⟨x, hx, _, m, by simp⟩
  have pe (x h : RealGL2) : f (x⁻¹ * h) * ψ h = Θ (en x⁻¹, z h) := by
    simp only [Θ, z, e]; rw [map_action_compat, ← Units.val_mul, mul_comm]
  refine ⟨fun m => ∫ h in N * tsupport f, Θ (m, z h) ∂μ, UnitaryBaseChange.contDiff_infty_parametric_setIntegral μ cK hz hΘ, ?_, fun X => ?_⟩
  · filter_upwards [hN] with x hx
    rw [int_shift, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := N * tsupport f) fun h hh => by
      rw [image_eq_zero_of_notMem_tsupport (out hx hh), zero_mul]]
    simp only [pe]
  · have T : ∫ g, leftLieDerivative X f g * ψ (x₀ * g) ∂μ = ∫ h in N * tsupport f, leftLieDerivative X f (x₀⁻¹ * h) * ψ h ∂μ := by
      rw [int_shift]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun h hh => by
        rw [lieL_eq_zero_off_tsupport X (out (mem_of_mem_nhds hN) hh), zero_mul]).symm
    rw [UnitaryBaseChange.par_fderiv μ cK hz hΘ, T, ← integral_neg]
    refine integral_congr_ae (.of_forall fun h => ?_)
    have l : ∀ m, pr m (en h) = lr 1 h.val m := fun m => by
      have := lr_ap 1 h.val (of m)
      rw [Matrix.one_mul] at this
      rw [show lr 1 h.val m = lr 1 h.val (mv (of m)) from rfl, this, ← map_action_compat]; rfl
    have d : ∀ m, HasFDerivAt (fun m => Θ (m, z h)) (ψ h • (fderiv ℝ a (pr m (en h))).comp (lr 1 h.val)) m := fun m => by
      have h1 : HasFDerivAt a (fderiv ℝ a (pr m (en h))) (lr 1 h.val m) := by
        rw [← l]; exact (ha.differentiable (by simp) _).hasFDerivAt
      have h2 := (h1.comp m (lr 1 h.val).hasFDerivAt).const_smul (ψ h)
      refine h2.congr_of_eventuallyEq (.of_forall fun m' => ?_)
      simp [Θ, z, l]
    have as : pr (pr (mv X) (en x₀⁻¹)) (en h) = pr (mv X) (en (x₀⁻¹ * h)) := by
      simp only [map_action_compat, Units.val_mul, Matrix.mul_assoc]
    have b : pr (en x₀⁻¹) (en h) = en (x₀⁻¹ * h) := by rw [map_action_compat]; rfl
    show fderiv ℝ (fun m => Θ (m, z h)) (en x₀⁻¹) (pr (mv X) (en x₀⁻¹)) = -(leftLieDerivative X f (x₀⁻¹ * h) * ψ h)
    rw [(d _).fderiv, lieL_eq_neg_fderiv ha e]
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ← l, as, b, smul_eq_mul]
    ring
theorem smooth_convolution_lie_derivative {f ψ : RealGL2 → ℂ} (hf : AutomorphicRepresentationsGL.SmoothG f) (hc : HasCompactSupport f) (cψ : Continuous ψ) :
    AutomorphicRepresentationsGL.SmoothG (fun x => ∫ g, f g * ψ (x * g) ∂μ) ∧ ∀ X x,
      AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X (fun x => ∫ g, f g * ψ (x * g) ∂μ) x = ∫ g, leftLieDerivative X f g * ψ (x * g) ∂μ := by
  obtain ⟨a, a1, a2⟩ := KFiniteVectors.SmoothedCuspBound.exists_contDiff_extension hf hc
  refine ⟨⟨fun m => ∫ g, f g * ψ (mkG m * g) ∂μ, fun m hm => ?_, fun g => ?_⟩, fun X x => ?_⟩
  · obtain ⟨Ξ, h1, h2, -⟩ := key (μ := μ) a1 a2 hc cψ (mkG m)
    have o := isOpen_invertibleRealMatrixSet.mem_nhds hm
    have ev : (fun m => ∫ g, f g * ψ (mkG m * g) ∂μ) =ᶠ[𝓝 m] fun m => Ξ (iv m) := by
      filter_upwards [(continuousOn_mkG.continuousAt o).eventually h2, o] with y hy hm
      rw [hy, en_mkG_inv hm]
    exact ((h1.contDiffAt.comp m (contDiffOn_iv.contDiffAt o)).congr_of_eventuallyEq ev).contDiffWithinAt
  · show _ = ∫ y, f y * ψ (mkG (en g) * y) ∂μ
    rw [ofEntries_entries_realGL2]
  · obtain ⟨Ξ, h1, h2, h3⟩ := key (μ := μ) a1 a2 hc cψ x
    have c : ContinuousAt (fun t : ℝ => x * AutomorphicRepresentationsGL.matrixExpGL X t) 0 := (continuous_const.mul (exp_cont X)).continuousAt
    have h2' : ∀ᶠ y in 𝓝 (x * AutomorphicRepresentationsGL.matrixExpGL X 0), ∫ g, f g * ψ (y * g) ∂μ = Ξ (en y⁻¹) := by
      simpa [expG_zero] using h2
    have d := hasDerivAt_left_translate_expG_for_lie (f := fun g => Ξ (en g)) h1 (fun _ => rfl) X x⁻¹
    have ev : (fun t : ℝ => ∫ g, f g * ψ (x * AutomorphicRepresentationsGL.matrixExpGL X t * g) ∂μ) =ᶠ[𝓝 0]
        fun t => Ξ (en (AutomorphicRepresentationsGL.matrixExpGL X (-t) * x⁻¹)) := (c.eventually h2').mono fun t ht => by
      show ∫ g, f g * ψ (x * AutomorphicRepresentationsGL.matrixExpGL X t * g) ∂μ = Ξ (en (AutomorphicRepresentationsGL.matrixExpGL X (-t) * x⁻¹))
      rw [ht, _root_.mul_inv_rev, expG_neg]
    show deriv (fun t : ℝ => ∫ g, f g * ψ (x * AutomorphicRepresentationsGL.matrixExpGL X t * g) ∂μ) 0 = _
    rw [ev.deriv_eq, d.deriv, h3, neg_neg]
theorem convolutionDerivative_holds : ConvolutionDerivative := fun μ hμ f ψ hf hc cψ => by
  have h := smooth_convolution_lie_derivative (μ := μ) hf hc cψ
  exact ⟨h.1, fun X x => ⟨(lieL_compactSupport_and_smooth hf hc X).1, (lieL_compactSupport_and_smooth hf hc X).2, h.2 X x⟩⟩
end int
end QuaternionJacquetLanglands.RealMatrixTestFunctions
end
end
section
open scoped ContDiff Topology
open MeasureTheory Filter Matrix Set AutomorphicRepresentationsGL.CM
noncomputable section
namespace QuaternionJacquetLanglands.RealMatrixTestFunctions
section lin
variable {μ : Measure RealGL2} [μ.IsHaarMeasure]
theorem intg {a b : RealGL2 → ℂ} (ha : IsContinuousCompactSupport₈ a) (hb : Continuous b) (g : RealGL2) :
    Integrable (fun y => a y * b (y⁻¹ * g)) μ :=
  (ha.1.mul (hb.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport ha.2.mul_right
theorem convolution_half_combination_left {p q b : RealGL2 → ℂ} (hp : IsContinuousCompactSupport₈ p) (hq : IsContinuousCompactSupport₈ q) (hb : Continuous b) (c : ℂ) (g : RealGL2) :
    SimpleTraceFormula.cv μ (fun y => (p y + c * q y) / 2) b g = (SimpleTraceFormula.cv μ p b g + c * SimpleTraceFormula.cv μ q b g) / 2 := by
  unfold SimpleTraceFormula.cv
  rw [← integral_const_mul, ← integral_add (intg hp hb g) ((intg hq hb g).const_mul c), ← integral_div]
  exact integral_congr_ae (.of_forall fun y => by simp only; ring)
theorem convolution_half_combination_right {a p q : RealGL2 → ℂ} (ha : IsContinuousCompactSupport₈ a) (hp : Continuous p) (hq : Continuous q) (c : ℂ) (g : RealGL2) :
    SimpleTraceFormula.cv μ a (fun y => (p y + c * q y) / 2) g = (SimpleTraceFormula.cv μ a p g + c * SimpleTraceFormula.cv μ a q g) / 2 := by
  unfold SimpleTraceFormula.cv
  rw [← integral_const_mul, ← integral_add (intg ha hp g) ((intg ha hq g).const_mul c), ← integral_div]
  exact integral_congr_ae (.of_forall fun y => by simp only; ring)
omit [μ.IsHaarMeasure] in
theorem cv_neg (p b : RealGL2 → ℂ) (g : RealGL2) : SimpleTraceFormula.cv μ (fun y => -p y) b g = -SimpleTraceFormula.cv μ p b g := by
  unfold SimpleTraceFormula.cv
  rw [← integral_neg]
  exact integral_congr_ae (.of_forall fun y => by simp)
theorem lieL_convolution {a b : RealGL2 → ℂ} (ha : AutomorphicRepresentationsGL.SmoothG a) (ca : HasCompactSupport a) (hb : Continuous b)
    (X : Matrix (Fin 2) (Fin 2) ℝ) (g : RealGL2) : leftLieDerivative X (SimpleTraceFormula.cv μ a b) g = SimpleTraceFormula.cv μ (leftLieDerivative X a) b g := by
  have h := (smooth_convolution_lie_derivative (μ := μ) ha ca (hb.comp continuous_inv)).2 X g⁻¹
  simp only [Function.comp, _root_.mul_inv_rev, inv_inv] at h
  refine Eq.trans ?_ h
  show deriv _ 0 = deriv _ 0
  congr 1
  funext t
  show ∫ y, a y * b (y⁻¹ * (AutomorphicRepresentationsGL.matrixExpGL X (-t) * g)) ∂μ = ∫ y, a y * b (y⁻¹ * (g⁻¹ * AutomorphicRepresentationsGL.matrixExpGL X t)⁻¹) ∂μ
  simp only [_root_.mul_inv_rev, inv_inv, expG_neg]
theorem dL_cv_eq_cv_dL_left {a b : RealGL2 → ℂ} (ha : AutomorphicRepresentationsGL.SmoothG a) (ca : HasCompactSupport a) (hb : Continuous b)
    (c : ℂ) (g : RealGL2) : dL c (SimpleTraceFormula.cv μ a b) g = SimpleTraceFormula.cv μ (dL c a) b g := by
  have e := convolution_half_combination_left (μ := μ) (lieL_compactSupport_and_smooth ha ca !![1, 0; 0, -1]).1 (lieL_compactSupport_and_smooth ha ca !![0, 1; 1, 0]).1 hb (c * Complex.I) g
  refine Eq.trans ?_ e.symm
  simp only [dL, lieL_convolution ha ca hb]
end lin
theorem smooth_comp_inv {a : RealGL2 → ℂ} (ha : AutomorphicRepresentationsGL.SmoothG a) : AutomorphicRepresentationsGL.SmoothG fun z => a z⁻¹ :=
  AutomorphicRepresentationsGL.Loc.smoothG_comp ha (θ := fun g => g⁻¹) fun i j => ⟨fun x => iv x i j,
    (contDiffOn_pi.1 (contDiffOn_pi.1 contDiffOn_iv i) j), fun g => by
      have := en_mkG_inv (mv_mem_Om g)
      rw [ofEntries_entries_realGL2] at this
      exact congrFun (congrFun this i) j⟩
theorem lieD_eq_lieL_comp_inv (a : RealGL2 → ℂ) (X : Matrix (Fin 2) (Fin 2) ℝ) (y : RealGL2) :
    AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X a y = leftLieDerivative X (fun z => a z⁻¹) y⁻¹ := by
  simp only [AutomorphicRepresentationsGL.lieDerivativeAlong, leftLieDerivative, MonoidHom.id_apply, _root_.mul_inv_rev, inv_inv, expG_neg]
theorem lieD_continuous_compactSupport {a : RealGL2 → ℂ} (ha : AutomorphicRepresentationsGL.SmoothG a) (ca : HasCompactSupport a) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    IsContinuousCompactSupport₈ (AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X a) := by
  have c := ca.comp_homeomorph (Homeomorph.inv RealGL2)
  have h := (lieL_compactSupport_and_smooth (smooth_comp_inv ha) c X).1
  have e : AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X a = leftLieDerivative X (fun z => a z⁻¹) ∘ Homeomorph.inv RealGL2 :=
    funext fun y => lieD_eq_lieL_comp_inv a X y
  rw [e]
  exact ⟨h.1.comp (Homeomorph.inv RealGL2).continuous, h.2.comp_homeomorph _⟩
section two
variable {μ : Measure RealGL2} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
theorem cv_lieL_eq_neg_cv_lieD {a b : RealGL2 → ℂ} (ha : AutomorphicRepresentationsGL.SmoothG a) (ca : HasCompactSupport a) (hb : AutomorphicRepresentationsGL.SmoothG b)
    (cb : HasCompactSupport b) (X : Matrix (Fin 2) (Fin 2) ℝ) (g : RealGL2) :
    SimpleTraceFormula.cv μ a (leftLieDerivative X b) g = -SimpleTraceFormula.cv μ (AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X a) b g := by
  have c1 : Continuous fun u : RealGL2 => a (g * u⁻¹) := (continuous_of_smoothG₃ ha).comp (continuous_const.mul continuous_inv)
  have c2 : Continuous fun u : RealGL2 => b (u * g) := (continuous_of_smoothG₃ hb).comp (continuous_id.mul continuous_const)
  have h1 := smooth_convolution_lie_derivative (μ := μ) hb cb c1
  have h2 := smooth_convolution_lie_derivative (μ := μ) (smooth_comp_inv ha) (ca.comp_homeomorph (Homeomorph.inv RealGL2)) c2
  have E (x : RealGL2) : ∫ w, b w * a (g * (x * w)⁻¹) ∂μ = ∫ z, a z⁻¹ * b (x⁻¹ * z * g) ∂μ := by
    rw [← integral_mul_left_eq_self (fun z => a z⁻¹ * b (x⁻¹ * z * g)) x,
      ← integral_mul_right_eq_self (fun z => a (x * z)⁻¹ * b (x⁻¹ * (x * z) * g)) g⁻¹]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [_root_.mul_inv_rev, inv_inv, ← mul_assoc, mul_comm (b _)]
    simp [mul_assoc]
  have D1 := hasDerivAt_lieDerivativeGL h2.1 X 1
  have D2 := D1.scomp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) (by simp)
  have ev : (fun t : ℝ => ∫ w, b w * a (g * (1 * AutomorphicRepresentationsGL.matrixExpGL X t * w)⁻¹) ∂μ) =
      (fun t : ℝ => ∫ z, a z⁻¹ * b (1 * AutomorphicRepresentationsGL.matrixExpGL X t * z * g) ∂μ) ∘ Neg.neg := by
    funext t
    show _ = ∫ z, a z⁻¹ * b (1 * AutomorphicRepresentationsGL.matrixExpGL X (-t) * z * g) ∂μ
    rw [E]
    simp only [one_mul, expG_neg]
  have L : AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X (fun x => ∫ w, b w * a (g * (x * w)⁻¹) ∂μ) 1 =
      (-1 : ℝ) • AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X (fun x => ∫ z, a z⁻¹ * b (x * z * g) ∂μ) 1 := by
    show deriv (fun t : ℝ => ∫ w, b w * a (g * (1 * AutomorphicRepresentationsGL.matrixExpGL X t * w)⁻¹) ∂μ) 0 = _
    rw [ev]; exact D2.deriv
  have F1 : SimpleTraceFormula.cv μ a (leftLieDerivative X b) g = ∫ w, leftLieDerivative X b w * a (g * (1 * w)⁻¹) ∂μ := by
    unfold SimpleTraceFormula.cv
    rw [← integral_mul_left_eq_self (fun y => a y * leftLieDerivative X b (y⁻¹ * g)) g,
      ← integral_inv_eq_self (fun y => a (g * y) * leftLieDerivative X b ((g * y)⁻¹ * g)) μ]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp [_root_.mul_inv_rev, mul_comm]
  have F2 : SimpleTraceFormula.cv μ (AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X a) b g = ∫ z, leftLieDerivative X (fun z => a z⁻¹) z * b (1 * z * g) ∂μ := by
    unfold SimpleTraceFormula.cv
    rw [← integral_inv_eq_self (fun y => AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X a y * b (y⁻¹ * g)) μ]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [lieD_eq_lieL_comp_inv a X w⁻¹, inv_inv, one_mul]
  rw [F1, F2, ← h1.2 X 1, L, h2.2 X 1]
  simp
theorem cv_dL_eq_neg_cv_dS {a b : RealGL2 → ℂ} (ha : AutomorphicRepresentationsGL.SmoothG a) (ca : HasCompactSupport a) (hb : AutomorphicRepresentationsGL.SmoothG b)
    (cb : HasCompactSupport b) (c : ℂ) (g : RealGL2) :
    SimpleTraceFormula.cv μ a (dL c b) g = -SimpleTraceFormula.cv μ (dS (MonoidHom.id _) c a) b g := by
  have e1 : SimpleTraceFormula.cv μ a (dL c b) g = _ := convolution_half_combination_right (μ := μ) ⟨continuous_of_smoothG₃ ha, ca⟩ (lieL_compactSupport_and_smooth hb cb !![1, 0; 0, -1]).1.1
    (lieL_compactSupport_and_smooth hb cb !![0, 1; 1, 0]).1.1 (c * Complex.I) g
  have e2 : SimpleTraceFormula.cv μ (dS (MonoidHom.id _) c a) b g = _ := convolution_half_combination_left (μ := μ) (lieD_continuous_compactSupport ha ca !![1, 0; 0, -1])
    (lieD_continuous_compactSupport ha ca !![0, 1; 1, 0]) (continuous_of_smoothG₃ hb) (c * Complex.I) g
  rw [e1, e2, cv_lieL_eq_neg_cv_lieD ha ca hb cb, cv_lieL_eq_neg_cv_lieD ha ca hb cb]
  ring
end two
end QuaternionJacquetLanglands.RealMatrixTestFunctions
end
end
section
open scoped ContDiff Topology ComplexConjugate
open MeasureTheory Filter Matrix Set AutomorphicRepresentationsGL.CM
noncomputable section
namespace QuaternionJacquetLanglands.RealMatrixTestFunctions
abbrev sg (g : RealGL2) : RealGL2 := eta * g * eta
theorem eta_sq : eta * eta = 1 := Units.ext (by
  show !![(1 : ℝ), 0; 0, -1] * !![1, 0; 0, -1] = 1
  rw [mul_fin_two]; simp [Matrix.one_fin_two])
theorem eta_mul_eta_mul (z : RealGL2) : eta * (eta * z) = z := by rw [← mul_assoc, eta_sq, one_mul]
theorem eta_inv : eta⁻¹ = eta := inv_eq_of_mul_eq_one_left eta_sq
theorem multiplicativeMap_mul_realGL2 (x y : RealGL2) : sg (x * y) = sg x * sg y := by simp only [sg, mul_assoc, eta_mul_eta_mul]
theorem multiplicativeMap_inv_realGL2 (x : RealGL2) : sg x⁻¹ = (sg x)⁻¹ := by
  simp only [sg, _root_.mul_inv_rev, eta_inv, mul_assoc]
theorem continuous_sg₃ : Continuous sg := (continuous_const.mul continuous_id).mul continuous_const
def sgH : RealGL2 ≃ₜ RealGL2 := (Homeomorph.mulLeft eta).trans (Homeomorph.mulRight eta)
theorem det_sg₂ (g : RealGL2) : (sg g).val.det = g.val.det := by
  have e : eta.val.det = -1 := by
    show det !![(1 : ℝ), 0; 0, -1] = -1
    simp [det_fin_two_of]
  show (eta.val * g.val * eta.val).det = _
  rw [det_mul, det_mul, e]; ring
theorem sg_rot_eq_rot_neg (θ : ℝ) : sg (rot θ) = rot (-θ) := Units.ext (by
  show !![(1 : ℝ), 0; 0, -1] * !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] * !![1, 0; 0, -1] =
    !![Real.cos (-θ), Real.sin (-θ); -Real.sin (-θ), Real.cos (-θ)]
  rw [mul_fin_two, mul_fin_two]; simp)
theorem sg_nx_eq_nx_neg (x : ℝ) : sg (nx x) = nx (-x) := Units.ext (by
  show !![(1 : ℝ), 0; 0, -1] * !![1, x; 0, 1] * !![1, 0; 0, -1] = !![1, -x; 0, 1]
  rw [mul_fin_two, mul_fin_two]; simp)
theorem sg_diagonal (s r : ℝ) : sg (dg s r) = dg s r := Units.ext (by
  show !![(1 : ℝ), 0; 0, -1] * !![Real.exp (s / 2 + r), 0; 0, Real.exp (s / 2 - r)] * !![1, 0; 0, -1] =
    !![Real.exp (s / 2 + r), 0; 0, Real.exp (s / 2 - r)]
  rw [mul_fin_two, mul_fin_two]; simp)
theorem typ_zero_comp_sg {W : RealGL2 → ℂ} (h : HasWeightType₂ 0 0 W) : HasWeightType₂ 0 0 fun g => W (sg g) where
  cc := ⟨h.cc.1.comp continuous_sg₃, h.cc.2.comp_homeomorph sgH⟩
  neg g hg := h.neg _ (by rwa [det_sg₂])
  wt a b g := by
    have w := h.wt (-a) (-b) (sg g)
    rw [← sg_rot_eq_rot_neg, ← sg_rot_eq_rot_neg, ← multiplicativeMap_mul_realGL2, ← multiplicativeMap_mul_realGL2] at w
    simpa using w
theorem abelTransform_comp_sg (W : RealGL2 → ℂ) : AbelTransform₂ (fun g => W (sg g)) = AbelTransform₂ W := by
  funext s r
  unfold AbelTransform₂
  simp only [multiplicativeMap_mul_realGL2, sg_diagonal, sg_nx_eq_nx_neg]
  rw [integral_neg_eq_self (fun x => W (dg s r * nx x)) volume]
theorem integral_comp_sg {μ : Measure RealGL2} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (F : RealGL2 → ℂ) :
    ∫ y, F (sg y) ∂μ = ∫ y, F y ∂μ :=
  (integral_mul_left_eq_self (fun y => F (y * eta)) eta).trans (integral_mul_right_eq_self F eta)
theorem cv_adj_comp_sg {μ : Measure RealGL2} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {e e' : RealGL2 → ℂ}
    (h : ∀ g, e' g = e (sg g)) (g : RealGL2) : SimpleTraceFormula.cv μ (SimpleTraceFormula.adj e') e' g = SimpleTraceFormula.cv μ (SimpleTraceFormula.adj e) e (sg g) := by
  unfold SimpleTraceFormula.cv SimpleTraceFormula.adj
  rw [← integral_comp_sg (fun y => conj (e y⁻¹) * e (y⁻¹ * sg g))]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [h, multiplicativeMap_mul_realGL2, multiplicativeMap_inv_realGL2]
theorem chain2 (hS : RealGL2BasicProperties) (hC : ChainRelation) (hM : AbelMultiplicativity) (hP : PolarIntegration) (hI : AbelInjectivity) : ChainRelationConvolution := fun μ hμ ε t hε ht => by
  obtain ⟨-, hUH, -, hTy, hSm, -, -, -, hAd, hCv⟩ := hS
  have := hUH μ hμ
  obtain ⟨κ, -, hκ⟩ := hP μ hμ
  have T {f : Bool → RealGL2 → ℂ} (h : SmP f) (b : Bool) : HasWeightType₂ (kw b) (kw b) (f b) ∧ AutomorphicRepresentationsGL.SmoothG (f b) := by
    obtain ⟨⟨G, g1, g2⟩, s⟩ := hSm f h
    exact ⟨g2 b ▸ hTy G g1 b, s b⟩
  have e0 := T hε false
  have t0 := T ht false
  have t2 := T ht true
  obtain ⟨c1, -, -, c4⟩ := hC ε hε
  obtain ⟨-, d2, -, -⟩ := hC t ht
  refine ⟨funext fun g => ?_, funext fun g => ?_⟩
  · have d : dS (MonoidHom.id _) 1 (t true) = fun y => -dL 1 (t false) y := by rw [d2]; funext y; simp
    rw [cv_dL_eq_neg_cv_dS t2.2 t2.1.cc.2 e0.2 e0.1.cc.2 1 g, d, cv_neg, neg_neg, ← dL_cv_eq_cv_dL_left t0.2 t0.1.cc.2 (continuous_of_smoothG₃ e0.2),
      (hM μ hμ κ hκ false _ _ t0.1 e0.1).1, dL_cv_eq_cv_dL_left e0.2 e0.1.cc.2 (continuous_of_smoothG₃ t0.2)]
  · have ty : HasWeightType₂ 0 0 (SimpleTraceFormula.cv μ (SimpleTraceFormula.adj (dL 1 (ε false))) (dL 1 (ε false))) :=
      hCv μ hμ _ _ 0 2 0 (hAd _ 2 0 c1).1 c1
    have inv := hI.1 false _ _ (typ_zero_comp_sg ty) ty (abelTransform_comp_sg _)
    rw [cv_adj_comp_sg c4]
    exact (congrFun inv g).symm
end QuaternionJacquetLanglands.RealMatrixTestFunctions
end
end
