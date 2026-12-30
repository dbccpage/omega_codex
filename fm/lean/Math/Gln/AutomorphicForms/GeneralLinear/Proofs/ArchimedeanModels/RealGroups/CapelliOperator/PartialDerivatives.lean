import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LieTheory.RowDeterminants.ActionOnSmoothFunctions

open Filter Complex MeasureTheory Set Matrix
open scoped Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.CapelliTranslationInvariance
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.GodementJacquet RamanujanSelberg GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.FirstRowExpansion

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem mulRight_single_eq_sum (y : Matrix (Fin n) (Fin n) 𝕜) (k b : Fin n) (c : 𝕜) :
    mulR y (singleTerm₂ k b c) = ∑ c', singleTerm₂ k c' (y b c' * c) := by
  ext i j
  show (Matrix.of (singleTerm₂ k b c) * y : Matrix (Fin n) (Fin n) 𝕜) i j = (∑ c', singleTerm₂ k c' (y b c' * c)) i j
  rw [Finset.sum_apply, Finset.sum_apply, Matrix.mul_apply]
  simp only [singleEntry_apply, Matrix.of_apply]
  by_cases h : k = i
  · subst h
    simp [mul_comm]
  · simp [h]

theorem mulR_U (y : GL (Fin n) 𝕜) {x : Mx n 𝕜} (hx : x ∈ U n 𝕜) : mulR y.val x ∈ U n 𝕜 := by
  show (Matrix.of x * y.val).det ≠ 0
  rw [Matrix.det_mul]
  exact mul_ne_zero hx (mem_U y)

theorem tr_eq (a : ℂ) (y : GL (Fin n) 𝕜) (f : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜) :
    a * f (g * y) = a * ex0 f (mulR y.val (vl g)) := by
  rw [← extendZero_apply_toMatrix f (g * y)]; rfl

theorem smoothGL_const_mul_translate (a : ℂ) (y : GL (Fin n) 𝕜) {f : GL (Fin n) 𝕜 → ℂ} (hf : MatrixDerivatives.Sm f) :
    MatrixDerivatives.Sm (fun z => a * f (z * y)) :=
  smooth_of_contDiffOn (Ψ := fun x => a * ex0 f (mulR y.val x)) (tr_eq a y f)
    (contDiffOn_const.mul (((smooth_iff_contDiffOn_extendZero f).1 hf).comp (mulR y.val).contDiff.contDiffOn fun _ hx => mulR_U y hx))

theorem D_tr (a : ℂ) (y : GL (Fin n) 𝕜) {f : GL (Fin n) 𝕜 → ℂ} (hf : MatrixDerivatives.Sm f) (v : Mx n 𝕜) (x : GL (Fin n) 𝕜) :
    D v (fun x => a * ex0 f (mulR y.val x)) (vl x) = a * D (mulR y.val v) (ex0 f) (vl (x * y)) := by
  have h1 : DifferentiableAt ℝ (ex0 f) (mulR y.val (vl x)) := dat U_open ((smooth_iff_contDiffOn_extendZero f).1 hf) (mulR_U y (mem_U x))
  have h2 := (h1.hasFDerivAt.comp (vl x) (mulR y.val).hasFDerivAt).const_mul a
  unfold D
  rw [show (fun x => a * ex0 f (mulR y.val x)) = fun x => a * (ex0 f ∘ mulR y.val) x from rfl, h2.fderiv]
  rfl

theorem partialDerivGL_const_mul_translate (a : ℂ) (y : GL (Fin n) 𝕜) {f : GL (Fin n) 𝕜 → ℂ} (hf : MatrixDerivatives.Sm f) (k b : Fin n) (x : GL (Fin n) 𝕜) :
    pd k b (fun z => a * f (z * y)) x = a * ∑ c, cc (y.val b c) * pd k c f (x * y) := by
  rw [partialDeriv_eq_entryDeriv_extendZero, P_congr (extendZero_eq_of_forall_eq (Ψ := fun x => a * ex0 f (mulR y.val x)) (tr_eq a y f)) k b (mem_U x), P, D_tr a y hf, D_tr a y hf, mulRight_single_eq_sum, mulRight_single_eq_sum, D_sum, D_sum,
    ← mul_assoc, mul_comm I a, mul_assoc, ← mul_sub, mul_div_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  have := hol (ll (ex0 f) (vl (x * y)) k c) (y.val b c)
  simp only [entryDerivMap_apply] at this
  rw [mul_one, this, partialDeriv_eq_entryDeriv_extendZero, P, mul_div_assoc]

theorem partialDerivGL_const_mul (a : ℂ) {f : GL (Fin n) 𝕜 → ℂ} (hf : MatrixDerivatives.Sm f) (k b : Fin n) (x : GL (Fin n) 𝕜) :
    pd k b (fun z => a * f z) x = a * pd k b f x := by
  have := partialDerivGL_const_mul_translate a 1 hf k b x
  simp only [mul_one] at this
  rw [this, Finset.sum_eq_single b]
  · simp [cc]
  · intro c _ hc
    simp [cc, Ne.symm hc]
  · simp

end GeneralLinearForms.Proofs₂.CapelliTranslationInvariance
