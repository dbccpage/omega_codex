import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealCalculus.DifferentiationUnderIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealInducedVectors.CutoffIntegrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.ExtensionByZero
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.ColumnMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SmoothingBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives (V U uv vl mulL mulL_apply Rep ex ex_zero ex_deriv elemDeriv_eq_deriv mem_U U_open)
open GeneralLinearForms.GodementJacquet.DifferentiationUnderIntegral (iv contDiffOn_inverse_entry₂ det_smooth smooth_of_rep₂)

variable {n : ℕ}

structure Good (κ : V n → ℂ) : Prop where
  sm : ContDiff ℝ ∞ κ
  cpt : Cpt κ

def KernelDerivative (a b : Fin n) (κ : V n → ℂ) : V n → ℂ := fun y => -(fderiv ℝ κ y (mulL (single a b 1) 1 y))

theorem tsupport_Dk_subset (a b : Fin n) (κ : V n → ℂ) : tsupport (KernelDerivative a b κ) ⊆ tsupport κ :=
  closure_minimal (fun y hy => support_fderiv_subset ℝ (fun h => hy (by
    show -(fderiv ℝ κ y (mulL (single a b 1) 1 y)) = 0
    rw [h]; simp))) (isClosed_tsupport _)

theorem good_kernelDerivative {κ : V n → ℂ} (h : Good κ) (a b : Fin n) : Good (KernelDerivative a b κ) :=
  have hs : ContDiff ℝ ∞ (KernelDerivative a b κ) := ((contDiff_infty_iff_fderiv.1 h.sm).2.clm_apply (mulL _ _).contDiff).neg
  ⟨hs, hs.continuous, IsCompact.of_isClosed_subset h.cpt.2.1 (isClosed_tsupport _) (tsupport_Dk_subset a b κ),
    (tsupport_Dk_subset a b κ).trans h.cpt.2.2⟩

def k0 (β : V n → ℂ) : V n → ℂ := fun y => β y * ((|(of y).det| ^ n : ℝ) : ℂ)

theorem good_k0 {β : V n → ℂ} (hβ : Cpt β) (hs : ContDiff ℝ ∞ β) : Good (k0 β) := by
  have hsm : ContDiff ℝ ∞ (k0 β) := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ tsupport β
    · have hd : (of y).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (hβ.2.2 hy)).ne_zero
      have h1 : ContDiffAt ℝ ∞ (fun y : V n => (of y).det) y :=
        (det_smooth _ fun a b => contDiff_apply_apply ℝ ℝ a b).contDiffAt
      have h2 : ContDiffAt ℝ ∞ (fun y : V n => |(of y).det|) y := (contDiffAt_abs hd).comp y h1
      exact hs.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp y (h2.pow n))
    · have h2 : β =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (h2.mono fun η h => by simp [k0, h])
  have hsub : tsupport (k0 β) ⊆ tsupport β := tsupport_mul_subset_left
  exact ⟨hsm, hsm.continuous, IsCompact.of_isClosed_subset hβ.2.1 (isClosed_tsupport _) hsub, hsub.trans hβ.2.2⟩

def kc (c : ℂ) (κ : V n → ℂ) (x : V n) (h : GL (Fin n) ℝ) : ℂ := c * κ (uv (h.inv * of x))

theorem rep_kc_of_contDiff (c : ℂ) {κ : V n → ℂ} (hκ : ContDiff ℝ ∞ κ) (x : V n) :
    Rep (kc c κ x) (fun m => c * κ (fun a b => ∑ e, iv m a e * x e b)) :=
  ⟨contDiffOn_const.mul (hκ.comp_contDiffOn (contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b =>
    ContDiffOn.sum fun e _ => (contDiffOn_inverse_entry₂ a e).mul contDiffOn_const)), fun h => by
    show c * κ (uv (h.inv * of x)) = c * κ _
    congr 2; funext a b
    show (h.inv * of x) a b = _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    exact congrFun (congrFun (Matrix.coe_units_inv h) a) e⟩

theorem ex_inv (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : (ex X t).inv = (ex X (-t)).val := by
  show ((ex X t)⁻¹).val = _
  rw [Matrix.coe_units_inv]
  simp [ex, Matrix.exp_neg]

theorem dE_kc_eq_kc_Dk (c : ℂ) {κ : V n → ℂ} (hκ : Differentiable ℝ κ) (x : V n) (a b : Fin n) :
    elementaryLieDerivative (MonoidHom.id _) a b (kc c κ x) = kc c (KernelDerivative a b κ) x := by
  funext h
  rw [elemDeriv_eq_deriv]
  set Y : Matrix (Fin n) (Fin n) ℝ := h.inv * of x with hY
  set E : Matrix (Fin n) (Fin n) ℝ := single a b 1 with hE
  have h1 : HasDerivAt (fun t : ℝ => vl (ex E (-t))) (-(uv E)) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => vl (ex E t)) (uv E) (-(0 : ℝ)) := by rw [neg_zero]; exact ex_deriv E
    have h2 : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have h3 := HasDerivAt.scomp (0 : ℝ) h0 h2
    rw [neg_smul, one_smul] at h3
    exact h3
  have h2 : HasDerivAt (fun t : ℝ => mulL 1 Y (vl (ex E (-t)))) (mulL 1 Y (-(uv E))) 0 :=
    (mulL 1 Y).hasFDerivAt.comp_hasDerivAt 0 h1
  have e0 : mulL 1 Y (vl (ex E (-0))) = uv Y := by
    rw [neg_zero, ex_zero, mulL_apply]
    show uv (1 * 1 * Y) = uv Y
    rw [one_mul, one_mul]
  have h3 : HasDerivAt (fun t : ℝ => κ (mulL 1 Y (vl (ex E (-t))))) (fderiv ℝ κ (uv Y) (mulL 1 Y (-(uv E)))) 0 := by
    have h4 : HasFDerivAt κ (fderiv ℝ κ (uv Y)) (mulL 1 Y (vl (ex E (-0)))) := by rw [e0]; exact (hκ (uv Y)).hasFDerivAt
    exact h4.comp_hasDerivAt 0 h2
  have e1 : ∀ t : ℝ, kc c κ x (h * ex E t) = c * κ (mulL 1 Y (vl (ex E (-t)))) := by
    intro t
    show c * κ (uv ((h * ex E t).inv * of x)) = _
    have e2 : (h * ex E t).inv = (ex E (-t)).val * h.inv := by
      show ((h * ex E t)⁻¹).val = _
      rw [_root_.mul_inv_rev, Units.val_mul, ← ex_inv]; rfl
    rw [e2, mulL_apply, Matrix.mul_assoc]
    show _ = c * κ (uv (1 * (ex E (-t)).val * Y))
    rw [one_mul]
  simp only [e1]
  rw [(h3.const_mul c).deriv]
  show c * _ = c * -(fderiv ℝ κ (uv Y) (mulL E 1 (uv Y)))
  rw [map_neg, map_neg, mulL_apply, mulL_apply]
  show c * -(fderiv ℝ κ (uv Y) (uv (1 * E * Y))) = c * -(fderiv ℝ κ (uv Y) (uv (E * Y * 1)))
  rw [one_mul, mul_one]

def kw (w : List (Fin n × Fin n)) (κ : V n → ℂ) : V n → ℂ := w.foldr (fun p k => KernelDerivative p.1 p.2 k) κ

theorem good_iteratedKernelDerivative {κ : V n → ℂ} (h : Good κ) : ∀ w, Good (kw w κ)
  | [] => h
  | p :: w => good_kernelDerivative (good_iteratedKernelDerivative h w) p.1 p.2

theorem wd_kc_eq_kc_kw (c : ℂ) {κ : V n → ℂ} (h : Good κ) (x : V n) : ∀ w, wd w (kc c κ x) = kc c (kw w κ) x
  | [] => rfl
  | p :: w => by
    show elementaryLieDerivative (MonoidHom.id _) p.1 p.2 (wd w (kc c κ x)) = _
    rw [wd_kc_eq_kc_kw c h x w, dE_kc_eq_kc_Dk c ((good_iteratedKernelDerivative h w).sm.differentiable (by simp))]
    rfl

theorem smo_kc_of_good (c : ℂ) {κ : V n → ℂ} (h : Good κ) (x : V n) : IsSmoothOnRealGroup (kc c κ x) := smooth_of_rep₂ (rep_kc_of_contDiff c h.sm x)

end GeneralLinearForms.GodementJacquet.SmoothingBound
