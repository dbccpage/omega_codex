import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Differentiation.InverseSmooth

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.DifferentiationUnderGLIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def xt (f : GL (Fin n) 𝕜 → ℂ) (y : V 𝕜 n) : ℂ := if h : y ∈ U 𝕜 n then f (un y h) else 0

theorem extendByZero_of_mem₇ (f : GL (Fin n) 𝕜 → ℂ) (y : V 𝕜 n) (hy : y ∈ U 𝕜 n) : xt f y = f (un y hy) := dif_pos hy

theorem extendByZero_val₂ (f : GL (Fin n) 𝕜 → ℂ) (h : GL (Fin n) 𝕜) : xt f (vl h) = f h := by
  rw [extendByZero_of_mem₇ f _ (mem_U h), unitOf_val₂]

theorem rep_extendByZero {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) : Rep f (xt f) := by
  obtain ⟨Φ, H⟩ := rep_one hf
  exact ⟨H.sm.congr fun y hy => by rw [extendByZero_of_mem₇ f y hy, H.eq, val_unitOf₂], fun h => (extendByZero_val₂ f h).symm⟩

theorem wd_app (w w' : List (Q n)) (f : GL (Fin n) 𝕜 → ℂ) : wordDerivative w (wordDerivative w' f) = wordDerivative (w ++ w') f := by
  simp [wordDerivative, List.foldr_append]

theorem expand {f : GL (Fin n) 𝕜 → ℂ} {Φ : V 𝕜 n → ℂ} (H : Rep f Φ) (y : V 𝕜 n) (hy : y ∈ U 𝕜 n) (Y : V 𝕜 n) :
    fderiv ℝ Φ y Y = ∑ q : Q n, fld q f (un y hy) * el y q Y := by
  have e : Y = mulL (Matrix.of y) 1 (uv ((Matrix.of y)⁻¹ * Matrix.of Y)) := by
    rw [mulL_apply]
    show Y = uv (Matrix.of y * ((Matrix.of y)⁻¹ * Matrix.of Y) * 1)
    rw [mul_one, Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hy)]
    rfl
  conv_lhs => rw [e, dec]
  simp only [map_sum, map_smul, Complex.real_smul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [el_apply_eq_rp_inv_mul, mul_comm]
  congr 1
  have := H.lieDerivative_eq_fderiv_of_rep (RealMatrixBasis q) (un y hy)
  rw [mulL_apply]
  show fderiv ℝ Φ y (uv (Matrix.of y * RealMatrixBasis q * 1)) = _
  rw [mul_one]
  exact this.symm

theorem hasFDerivAt_extendByZero {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (y : V 𝕜 n) (hy : y ∈ U 𝕜 n) :
    HasFDerivAt (xt f) (∑ q : Q n, xt (fld q f) y • el y q) y := by
  have H := rep_extendByZero hf
  have h1 : HasFDerivAt (xt f) (fderiv ℝ (xt f) y) y := (H.diff (un y hy)).hasFDerivAt
  convert h1 using 1
  refine ContinuousLinearMap.ext fun Y => ?_
  rw [expand H y hy Y]
  simp only [_root_.sum_apply, _root_.smul_apply, extendByZero_of_mem₇ _ y hy, smul_eq_mul]

structure Hy {X : Type} [MeasurableSpace X] (μ : Measure X) (F : X → GL (Fin n) 𝕜 → ℂ) : Prop where
  sm : ∀ x, Sm (F x)
  ms : ∀ w g, AEStronglyMeasurable (fun x => wordDerivative w (F x) g) μ
  bd : ∀ w (C : ℝ), ∃ b, Integrable b μ ∧ ∀ x g, HasEntriesBoundedBy C g → ‖wordDerivative w (F x) g‖ ≤ b x

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {F : X → GL (Fin n) 𝕜 → ℂ}

theorem smooth_wordDeriv (hk : JacquetFunctionals.St_k1) {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (w : List (Q n)) : Sm (wordDerivative w f) := by
  induction w with
  | nil => exact hf
  | cons p w ih => exact (hk 𝕜 n _ _ ih ih).2.2.2.2 _

theorem Hy.wd (hk : JacquetFunctionals.St_k1) (H : Hy μ F) (w : List (Q n)) : Hy μ fun x => wordDerivative w (F x) :=
  ⟨fun x => smooth_wordDeriv hk (H.sm x) w, fun w' g => by simp only [wd_app]; exact H.ms _ g,
    fun w' C => by simp only [wd_app]; exact H.bd _ C⟩

theorem Hy.int (H : Hy μ F) (w : List (Q n)) (g : GL (Fin n) 𝕜) : Integrable (fun x => wordDerivative w (F x) g) μ := by
  obtain ⟨C, hC⟩ := nb g
  obtain ⟨hy, hC⟩ := hC.self_of_nhds
  rw [unitOf_val₂] at hC
  obtain ⟨b, hb, h⟩ := H.bd w C
  exact hb.mono' (H.ms w g) (Eventually.of_forall fun x => h x g hC)

theorem extendByZero_integral (F : X → GL (Fin n) 𝕜 → ℂ) : (xt fun g => ∫ x, F x g ∂μ) = fun y => ∫ x, xt (F x) y ∂μ := by
  funext y
  by_cases hy : y ∈ U 𝕜 n
  · simp only [extendByZero_of_mem₇ _ y hy]
  · simp [xt, hy]

theorem fd_int (H : Hy μ F) (h : GL (Fin n) 𝕜) : HasFDerivAt (xt fun g => ∫ x, F x g ∂μ)
    (∑ q : Q n, (∫ x, wordDerivative [q] (F x) h ∂μ) • el (vl h) q) (vl h) := by
  obtain ⟨C, hC⟩ := nb h
  choose b hbi hb using fun q : Q n => H.bd [q] C
  rw [extendByZero_integral]
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (F := fun y x => xt (F x) y)
    (F' := fun y x => ∑ q : Q n, xt (wordDerivative [q] (F x)) y • el y q) (x₀ := vl h)
    (s := {y | ∃ hy : y ∈ U 𝕜 n, HasEntriesBoundedBy C (un y hy)}) (bound := fun x => ∑ q : Q n, b q x * (n * C)) hC ?_ ?_ ?_ ?_ ?_ ?_
  · have hE : (∫ x, ∑ q : Q n, xt (wordDerivative [q] (F x)) (vl h) • el (vl h) q ∂μ) =
        ∑ q : Q n, (∫ x, wordDerivative [q] (F x) h ∂μ) • el (vl h) q := by
      simp only [extendByZero_val₂]
      rw [integral_finsetSum _ fun q _ => (H.int [q] h).smul_const _]
      exact Finset.sum_congr rfl fun d _ => integral_smul_const _ _
    rw [hE] at key
    exact key
  · refine hC.mono fun y hy => ?_
    obtain ⟨hy, -⟩ := hy
    simp only [extendByZero_of_mem₇ _ y hy]
    exact H.ms [] (un y hy)
  · simp only [extendByZero_val₂]
    exact H.int [] h
  · simp only [extendByZero_val₂]
    exact Finset.aestronglyMeasurable_fun_sum _ fun q _ => (H.ms [q] h).smul_const _
  · refine Eventually.of_forall fun x y hy => ?_
    obtain ⟨hy, hB⟩ := hy
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [norm_smul, extendByZero_of_mem₇ _ y hy]
    have h1 := hb q x _ hB
    exact mul_le_mul h1 (norm_el_le₂ y q C fun e => by rw [← unitOf_inv_apply y hy]; exact (hB q.1 e).2) (norm_nonneg _)
      ((norm_nonneg _).trans h1)
  · exact integrable_finsetSum _ fun q _ => (hbi q).mul_const _
  · refine Eventually.of_forall fun x y hy => ?_
    obtain ⟨hy, -⟩ := hy
    exact hasFDerivAt_extendByZero (H.sm x) y hy

end GeneralLinearForms.Proofs₂.DifferentiationUnderGLIntegral
