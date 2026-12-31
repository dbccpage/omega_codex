import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.DixmierMalliavin.DifferentialOperators
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.FundamentalSolution

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {K : Set (Mx n 𝕜)}

theorem IsSupportedDifferentialOperator.D {T : (GL (Fin n) 𝕜 → ℂ) → Mx n 𝕜 → ℂ} (hK : K ⊆ U n 𝕜) (h : IsSupportedDifferentialOperator K T) (v : Mx n 𝕜) : IsSupportedDifferentialOperator K (fun f => MatrixDerivatives.D v (T f)) := by
  obtain ⟨S, b, h1, h2⟩ := h
  have hop : IsSupportedDifferentialOperator K (fun f y => ∑ w ∈ S, (MatrixDerivatives.D v (b w) y * ex0 (wordDerivative w f) y + ∑ p ∈ (Finset.univ : Finset (Q n)), (b w y * coef v p y) * ex0 (wordDerivative (p :: w) f) y)) :=
    IsSupportedDifferentialOperator.sum S fun w _ => (IsSupportedDifferentialOperator.single ((h1 w).D v) w).add (IsSupportedDifferentialOperator.sum Finset.univ fun p _ => IsSupportedDifferentialOperator.single (Good.mul U_open hK le_rfl (h1 w) (contDiffOn_vectorFieldCoefficient v p)) (p :: w))
  refine hop.congr fun f hf y => ?_
  have e : T f = fun y => ∑ w ∈ S, b w y * ex0 (wordDerivative w f) y := funext (h2 f hf)
  rw [e]
  show fderiv ℝ (fun y => ∑ w ∈ S, b w y * ex0 (wordDerivative w f) y) y v = _
  rw [fderiv_fun_sum (fun w _ => ((Good.mul U_open hK le_rfl (h1 w) ((smooth_iff_contDiffOn_extendZero _).1 (smoothGL_wordDeriv hf w))).1.differentiable (by simp)).differentiableAt),
    ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  refine (D_mul' U_open hK (h1 w) ((smooth_iff_contDiffOn_extendZero _).1 (smoothGL_wordDeriv hf w)) v y).trans ?_
  congr 1
  by_cases hy : y ∈ U n 𝕜
  · rw [deriv_extendByZero_eq_sum (smoothGL_wordDeriv hf w) v hy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_assoc]; rfl
  · have h0 : b w y = 0 := ((h1 w).ev hK hy).eq_of_nhds
    simp [h0]

theorem IsSupportedDifferentialOperator.isSupportedDifferentialOperator_comp_family {T : (GL (Fin n) 𝕜 → ℂ) → Mx n 𝕜 → ℂ} (hK : K ⊆ U n 𝕜) (h : IsSupportedDifferentialOperator K T) {d : ℕ} (e : Fin d → Mx n 𝕜) : IsSupportedDifferentialOperator K (fun f => LpF e (T f)) := by
  refine (h.add (IsSupportedDifferentialOperator.neg (IsSupportedDifferentialOperator.sum Finset.univ fun i _ => (h.D hK (e i)).D hK (e i)))).congr fun f _ y => ?_
  rw [LpF, sub_eq_add_neg]; rfl

theorem IsSupportedDifferentialOperator.iter {T : (GL (Fin n) 𝕜 → ℂ) → Mx n 𝕜 → ℂ} (hK : K ⊆ U n 𝕜) (h : IsSupportedDifferentialOperator K T) {d : ℕ} (e : Fin d → Mx n 𝕜) (m : ℕ) : IsSupportedDifferentialOperator K (fun f => (LpF e)^[m] (T f)) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.isSupportedDifferentialOperator_comp_family hK e

theorem IsSupportedDifferentialOperator.smooth {T : (GL (Fin n) 𝕜 → ℂ) → Mx n 𝕜 → ℂ} (hK : K ⊆ U n 𝕜) (hc : IsClosed K) (h : IsSupportedDifferentialOperator K T) {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) :
    ContDiff ℝ ∞ (T f) ∧ tsupport (T f) ⊆ K := by
  obtain ⟨S, b, h1, h2⟩ := h
  have e : T f = fun y => ∑ w ∈ S, b w y * ex0 (wordDerivative w f) y := funext (h2 f hf)
  rw [e]
  refine ⟨ContDiff.sum fun w _ => (Good.mul U_open hK le_rfl (h1 w) ((smooth_iff_contDiffOn_extendZero _).1 (smoothGL_wordDeriv hf w))).1, closure_minimal ?_ hc⟩
  intro y hy
  by_contra hyK
  apply hy
  refine Finset.sum_eq_zero fun w _ => ?_
  have : b w y = 0 := by
    by_contra h0
    exact hyK ((h1 w).2 (subset_tsupport _ h0))
  rw [this, zero_mul]

theorem contDiffOn_norm_ne_zero : ContDiffOn ℝ ∞ (fun z : 𝕜 => ‖z‖) {z | z ≠ 0} := by
  have e : (fun z : 𝕜 => ‖z‖) = fun z => Real.sqrt (RCLike.re z * RCLike.re z + RCLike.im z * RCLike.im z) := by
    funext z; rw [← RCLike.normSq_apply, RCLike.sqrt_normSq_eq_norm]
  rw [e]
  intro z hz
  have h1 : ContDiff ℝ ∞ (fun z : 𝕜 => RCLike.re z * RCLike.re z + RCLike.im z * RCLike.im z) :=
    ((RCLike.reCLM (K := 𝕜)).contDiff.mul (RCLike.reCLM (K := 𝕜)).contDiff).add ((RCLike.imCLM (K := 𝕜)).contDiff.mul (RCLike.imCLM (K := 𝕜)).contDiff)
  refine (h1.contDiffAt.sqrt ?_).contDiffWithinAt
  rw [← RCLike.normSq_apply]
  exact fun h => hz (RCLike.normSq_eq_zero.1 h)

def detModulusPow (y : Mx n 𝕜) : ℂ := (md (Matrix.of y).det : ℂ) ^ n

theorem contDiffOn_detModulusPow : ContDiffOn ℝ ∞ (detModulusPow : Mx n 𝕜 → ℂ) (U n 𝕜) := by
  have h1 : ContDiffOn ℝ ∞ (fun y : Mx n 𝕜 => ‖(Matrix.of y).det‖) (U n 𝕜) :=
    contDiffOn_norm_ne_zero.comp (contDiff_det_matrixFun (fun x : Mx n 𝕜 => Matrix.of x) (fun i j => contDiff_apply_apply ℝ 𝕜 i j)).contDiffOn (fun _ hy => hy)
  unfold detModulusPow md
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (h1.pow _)).pow _

theorem detModulusPow_ne_zero {y : Mx n 𝕜} (hy : y ∈ U n 𝕜) : detModulusPow y ≠ 0 := by
  unfold detModulusPow md
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.2 (pow_ne_zero _ (norm_ne_zero_iff.2 hy)))

theorem extendByZero_of_notMem_invertible (F : GL (Fin n) 𝕜 → ℂ) {y : Mx n 𝕜} (hy : y ∉ U n 𝕜) : ex0 F y = 0 := by
  unfold ex0
  rw [dif_neg]
  intro h
  exact hy ((Matrix.isUnit_iff_isUnit_det _).1 h).ne_zero

end GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear
