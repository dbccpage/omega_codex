import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Smoothing.SmoothKernels
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.SizeFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SmoothingBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives (V U uv vl mulL mulL_apply Rep ex ex_zero ex_deriv elemDeriv_eq_deriv mem_U U_open)
open GeneralLinearForms.GodementJacquet.DifferentiationUnderIntegral (iv contDiffOn_inverse_entry₂ det_smooth smooth_of_rep₂)

variable {n : ℕ}

def dl (y : GL (Fin n) ℝ) : ℂ := (((|y.val.det|)⁻¹ ^ n : ℝ) : ℂ)
def cf (f : GL (Fin n) ℝ → ℂ) (x : V n) : ℂ := ex0 (fun y => f y * dl y) x

theorem ex0_uv_val (F : GL (Fin n) ℝ → ℂ) (X : GL (Fin n) ℝ) : ex0 F (uv X.val) = F X := by
  have h : IsUnit (of (uv X.val)) := X.isUnit
  rw [ex0, dif_pos h]; congr 1; exact Units.ext rfl

theorem continuous_dl₃ : Continuous (dl (n := n)) :=
  continuous_ofReal.comp (((Units.continuous_val.matrix_det).abs.inv₀ fun y => abs_ne_zero.2 (mem_U y)).pow n)

theorem lm (h : GL (Fin n) ℝ) : (fun x : V n => uv (h.inv * of x)) = mulL h.inv 1 := by
  funext x; rw [mulL_apply, mul_one]

theorem measurable_kc_cf {f : GL (Fin n) ℝ → ℂ} (hf : Continuous f) {κ : V n → ℂ} (hκ : Continuous κ) (h : GL (Fin n) ℝ) :
    Measurable fun x => kc (cf f x) κ x h := by
  have h1 : Measurable (cf f) := GeneralLinearForms.GodementJacquet.ZetaIntegrability.measurable_ex0 _ (hf.mul continuous_dl₃)
  have h2 : Continuous fun x : V n => κ (uv (h.inv * of x)) := by
    have : Continuous fun x : V n => uv (h.inv * of x) := by rw [lm]; exact (mulL h.inv 1).continuous
    exact hκ.comp this
  exact h1.mul h2.measurable

theorem tinv_real_one : transposeInverse₃ (1 : GL (Fin n) ℝ) = 1 := Units.ext (by show ((1 : GL (Fin n) ℝ).inv)ᵀ = 1; simp)

theorem det_inv_abs (X : GL (Fin n) ℝ) : |X.val.det|⁻¹ = |X.inv.det| := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← abs_mul, ← Matrix.det_mul, X.val_inv, Matrix.det_one, abs_one]

theorem bd (h2 : ConverseTheoremPreliminaries.St_r2) {χ : ℕ → ℝˣ → ℂ} (hm : Mod χ) {κ : V n → ℂ} (hκ : Cpt κ) (C : ℝ) : ∃ M R : ℝ, 0 ≤ M ∧
    ∀ f, Ind χ f → ∀ B, HasOrthogonalDerivativeBound 0 f B → ∀ x h, HasEntriesBoundedBy C h →
      ‖kc (cf f x) κ x h‖ ≤ M * B * Set.indicator (Metric.closedBall (0 : V n) R) (fun _ => (1 : ℝ)) x := by
  have hsub : tsupport κ ⊆ U n := fun y hy => ((Matrix.isUnit_iff_isUnit_det _).1 (hκ.2.2 hy)).ne_zero
  obtain ⟨R1, hR1⟩ := hκ.2.1.exists_bound_of_continuousOn (f := fun y : V n => y) continuous_id.continuousOn
  obtain ⟨R2, hR2⟩ := hκ.2.1.exists_bound_of_continuousOn (f := fun y : V n => (fun a b => iv y a b : V n))
    (continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ((contDiffOn_inverse_entry₂ a b).continuousOn).mono hsub)
  obtain ⟨Mκ, hMκ⟩ := hκ.1.bounded_above_of_compact_support hκ.2.1
  set C1 : ℝ := max C 0 with hC1
  set R : ℝ := max (max R1 R2) 0 with hR
  have hC10 : 0 ≤ C1 := le_max_right _ _
  have hR0 : 0 ≤ R := le_max_right _ _
  set C' : ℝ := n * (C1 * R) with hC'
  have hC'0 : 0 ≤ C' := by positivity
  obtain ⟨K, hK⟩ := GeneralLinearForms.GodementJacquet.ConvolutionRealPlace.exists_iwasawa_factor_bound h2 hm C' (n := n)
  set D : ℝ := n.factorial * C' ^ n with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨max K 0 * D ^ n * max Mκ 0, C', by positivity, fun f hf B hB x h hh => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB [] le_rfl 1 tinv_real_one)
  by_cases h0 : κ (uv (h.inv * of x)) = 0
  · rw [kc, h0, mul_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hB0) (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
  have hy : uv (h.inv * of x) ∈ tsupport κ := subset_tsupport _ h0
  have hyU : IsUnit (h.inv * of x) := hκ.2.2 hy
  obtain ⟨Y, hY⟩ := hyU
  have hx : x = uv (h * Y).val := by
    show x = uv (h.val * Y.val)
    rw [hY, ← Matrix.mul_assoc, h.val_inv, Matrix.one_mul]; rfl
  have hYv : ∀ a b, ‖Y.val a b‖ ≤ R := fun a b => by
    rw [hY]
    exact ((GeneralLinearForms.GodementJacquet.ZetaIntegrability.ent_le (uv (h.inv * of x)) a b).trans (hR1 _ hy)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hYi : ∀ a b, ‖Y.inv a b‖ ≤ R := fun a b => by
    have e : Y.inv a b = iv (uv (h.inv * of x)) a b := by
      have := congrFun (congrFun (Matrix.coe_units_inv Y) a) b
      rw [hY] at this; exact this
    rw [e]
    exact ((GeneralLinearForms.GodementJacquet.ZetaIntegrability.ent_le (fun a b => iv (uv (h.inv * of x)) a b) a b).trans (hR2 _ hy)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have hBn : HasEntriesBoundedBy C' (h * Y) := fun a b => by
    constructor
    · rw [Units.val_mul]
      exact GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.norm_mul_apply_le_of_norm_apply_le _ _ C1 R hC10 (fun a b => ((hh a b).1).trans (le_max_left _ _)) hYv a b
    · show ‖((h * Y)⁻¹).val a b‖ ≤ C'
      rw [_root_.mul_inv_rev, Units.val_mul]
      exact (GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.norm_mul_apply_le_of_norm_apply_le _ _ R C1 hR0 hYi (fun a b => ((hh a b).2).trans (le_max_left _ _)) a b).trans
        (le_of_eq (by rw [hC']; ring))
  have e1 : cf f x = f (h * Y) * dl (h * Y) := by rw [cf, hx, ex0_uv_val]
  have b1 : ‖f (h * Y)‖ ≤ max K 0 * B := by
    obtain ⟨o, ho, a, haK, ha⟩ := hK _ hBn
    rw [ha f hf, norm_mul]
    exact mul_le_mul (haK.trans (le_max_left _ _)) (hB [] le_rfl o ho) (norm_nonneg _) (le_max_right _ _)
  have b2 : ‖dl (h * Y)‖ ≤ D ^ n := by
    rw [dl, Complex.norm_real, det_inv_abs, Real.norm_eq_abs, abs_pow, abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (GeneralLinearForms.GodementJacquet.ZetaIntegrability.det_bd fun a b => (hBn a b).2) n
  have b3 : x ∈ Metric.closedBall (0 : V n) C' := by
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg hC'0).2 fun a => (pi_norm_le_iff_of_nonneg hC'0).2 fun b => ?_
    rw [hx]; exact (hBn a b).1
  rw [Set.indicator_of_mem b3, mul_one, kc, e1, norm_mul, norm_mul]
  calc ‖f (h * Y)‖ * ‖dl (h * Y)‖ * ‖κ (uv (h.inv * of x))‖ ≤ (max K 0 * B) * D ^ n * max Mκ 0 :=
        mul_le_mul (mul_le_mul b1 b2 (norm_nonneg _) (by positivity)) ((hMκ _).trans (le_max_left _ _)) (norm_nonneg _)
          (by positivity)
    _ = _ := by ring

theorem cov (hl : ∀ g : GL (Fin n) ℝ, (muM (volume : Measure ℝ) n n).map (fun x => of.symm (g.val * of x)) =
      ENNReal.ofReal (‖g.val.det‖⁻¹ ^ n) • muM volume n n) {β : V n → ℂ} (hβ : Cpt β) (hβs : ContDiff ℝ ∞ β)
    {f : GL (Fin n) ℝ → ℂ} (hf : Continuous f) (h : GL (Fin n) ℝ) :
    ∫ x, ex0 (fun y => f (h * y)) x * β x ∂muM volume n n = ∫ x, kc (cf f x) (k0 β) x h ∂muM volume n n := by
  have hT : Continuous fun x : V n => (of.symm (h.val * of x) : V n) := by
    have : (fun x : V n => (of.symm (h.val * of x) : V n)) = mulL h.val 1 := by
      funext x; rw [mulL_apply, mul_one]; rfl
    rw [this]; exact (mulL h.val 1).continuous
  have hφ := measurable_kc_cf hf (good_k0 hβ hβs).cpt.1 h
  have A := integral_map (μ := muM (volume : Measure ℝ) n n) hT.measurable.aemeasurable hφ.aestronglyMeasurable
  rw [hl h, integral_smul_measure] at A
  have hd : 0 < ‖h.val.det‖⁻¹ ^ n := by
    have : h.val.det ≠ 0 := mem_U h
    positivity
  rw [ENNReal.toReal_ofReal hd.le] at A
  have Cc : ∀ x : V n, kc (cf f (of.symm (h.val * of x))) (k0 β) (of.symm (h.val * of x)) h =
      ((‖h.val.det‖⁻¹ ^ n : ℝ) : ℂ) * (ex0 (fun y => f (h * y)) x * β x) := by
    intro x
    have e : uv (h.inv * of (of.symm (h.val * of x))) = x := by
      show h.inv * (h.val * of x) = of x
      rw [← Matrix.mul_assoc, h.inv_val, Matrix.one_mul]
    rw [kc, e]
    by_cases hx : IsUnit (of x)
    · obtain ⟨X, rfl⟩ : ∃ X : GL (Fin n) ℝ, x = uv X.val := ⟨hx.unit, rfl⟩
      have e2 : (of.symm (h.val * of (uv X.val)) : V n) = uv (h * X).val := rfl
      rw [e2, cf, ex0_uv_val, ex0_uv_val, k0, dl]
      have hX : |X.val.det| ≠ 0 := abs_ne_zero.2 (mem_U X)
      have hh : |h.val.det| ≠ 0 := abs_ne_zero.2 (mem_U h)
      have e3 : (of (uv X.val)).det = X.val.det := rfl
      rw [e3, Units.val_mul, Matrix.det_mul, abs_mul, Real.norm_eq_abs]
      have e4 : ((|h.val.det| * |X.val.det|)⁻¹ ^ n) * |X.val.det| ^ n = |h.val.det|⁻¹ ^ n := by
        rw [← mul_pow]; congr 1; field_simp
      have e5 : ((((|h.val.det| * |X.val.det|)⁻¹ ^ n : ℝ) : ℂ)) * ((|X.val.det| ^ n : ℝ) : ℂ) = ((|h.val.det|⁻¹ ^ n : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, e4]
      linear_combination (f (h * X) * β (uv X.val)) * e5
    · rw [k0, GeneralLinearForms.GodementJacquet.ConvolutionRealPlace.cutoff_eq_zero_of_not_isUnit hβ hx]; simp
  simp only [Cc] at A
  rw [integral_const_mul, Complex.real_smul] at A
  exact (mul_left_cancel₀ (by exact_mod_cast hd.ne') A).symm

end GeneralLinearForms.GodementJacquet.SmoothingBound
