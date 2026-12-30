import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.EntireFunctions.TaylorBound
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.EntireFunctions.PeriodicFourierDecay

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

theorem contDiff_iteratedDeriv_ray {Y : (Fin n → ℂ) → (Fin g → ℂ) → ℂ}
    (an : AnalyticOnNhd ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Y p.1 p.2) Set.univ)
    (v : Fin g → ℂ) (j : ℕ) :
    ContDiff ℂ (⊤ : WithTop ℕ∞)
      (fun p : (Fin n → ℂ) × ℂ => iteratedDeriv j (fun s : ℂ => Y p.1 (s • v)) p.2) := by
  induction j with
  | zero =>
    simp only [iteratedDeriv_zero]
    have h0 : ContDiff ℂ (⊤ : WithTop ℕ∞) (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Y p.1 p.2) :=
      an.contDiff
    exact h0.comp (contDiff_fst.prodMk (contDiff_snd.smul contDiff_const))
  | succ j ih =>
    have e : (fun p : (Fin n → ℂ) × ℂ => iteratedDeriv (j + 1) (fun s : ℂ => Y p.1 (s • v)) p.2)
        = fun p => fderiv ℂ (fun p : (Fin n → ℂ) × ℂ =>
            iteratedDeriv j (fun s : ℂ => Y p.1 (s • v)) p.2) p ((0 : Fin n → ℂ), (1 : ℂ)) := by
      funext p
      rw [iteratedDeriv_succ]
      have hd : DifferentiableAt ℂ (fun p : (Fin n → ℂ) × ℂ =>
          iteratedDeriv j (fun s : ℂ => Y p.1 (s • v)) p.2) (p.1, p.2) :=
        (ih.differentiable (by simp)).differentiableAt
      have := hd.hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
      exact this.deriv
    rw [e]
    exact (ih.fderiv_right (m := (⊤ : WithTop ℕ∞)) le_top).clm_apply contDiff_const

theorem tay_differentiable {Y : (Fin n → ℂ) → (Fin g → ℂ) → ℂ}
    (an : AnalyticOnNhd ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Y p.1 p.2) Set.univ) (v D) :
    Differentiable ℂ (tay Y v D) := by
  have h : ∀ j : ℕ, Differentiable ℂ
      (fun x : Fin n → ℂ => iteratedDeriv j (fun s : ℂ => Y x (s • v)) 0) := fun j =>
    ((contDiff_iteratedDeriv_ray an v j).differentiable (by simp)).comp
      (differentiable_id.prodMk (differentiable_const (0 : ℂ)))
  unfold tay
  exact Differentiable.fun_sum fun j _ => by
    simpa only [div_eq_mul_inv] using (h j).mul_const ((j.factorial : ℂ)⁻¹)

theorem ThetaSystem₂.tay_per (T : ThetaSystem₂ X g ι) (l : Fin n → ℤ) (x) : ∃ c : ℂ, c ≠ 0 ∧
    T.Y T.o (x + zc l) 0 = c * T.Y T.o x 0 ∧
      ∀ v D, tay (T.Y T.o) v D (x + zc l) = c * tay (T.Y T.o) v D x := by
  obtain ⟨ε, hε, h⟩ := T.per_o l
  refine ⟨ε * exp (Real.pi * I * IntMatrixBilinearForm T.E x (zc l)), ?_, h x 0, fun v D => ?_⟩
  · have : ε ≠ 0 := by rintro rfl; simp at hε
    exact mul_ne_zero this (exp_ne_zero _)
  · unfold tay
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (fun s : ℂ => T.Y T.o (x + zc l) (s • v))
        = fun s => (ε * exp (Real.pi * I * IntMatrixBilinearForm T.E x (zc l))) * T.Y T.o x (s • v) :=
      funext fun s => h x _
    rw [e]
    simp only [iteratedDeriv_const_mul_field]
    rw [mul_div_assoc]

def coordinatewiseConj (x : Fin n → ℂ) : Fin n → ℂ := fun i => starRingEnd ℂ (x i)

noncomputable def coordinatewiseConjCLM : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => (conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj i)

theorem coordinatewiseConjCLM_apply (y : Fin n → ℂ) : coordinatewiseConjCLM y = coordinatewiseConj y := by
  funext i; simp [coordinatewiseConjCLM, coordinatewiseConj]

theorem differentiable_conj_comp_coordinatewiseConj {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun x : Fin n → ℂ => starRingEnd ℂ (f (coordinatewiseConj x))) := by
  intro x
  have hL := (hf (coordinatewiseConjCLM x)).hasFDerivAt.restrictScalars ℝ
  have h2 := (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x (hL.comp x coordinatewiseConjCLM.hasFDerivAt)
  let L0 := fderiv ℂ f (coordinatewiseConjCLM x)
  let L1 : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun h => starRingEnd ℂ (L0 (coordinatewiseConjCLM h))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by
        have : coordinatewiseConjCLM (c • a) = (starRingEnd ℂ c) • coordinatewiseConjCLM a := by
          simp only [coordinatewiseConjCLM_apply]; funext i; simp [coordinatewiseConj]
        rw [this, map_smul, smul_eq_mul, map_mul, Complex.conj_conj, RingHom.id_apply,
          smul_eq_mul] }
  have hfun : (fun x : Fin n → ℂ => starRingEnd ℂ (f (coordinatewiseConj x)))
      = (conjCLE : ℂ →L[ℝ] ℂ) ∘ (f ∘ coordinatewiseConjCLM) := by
    funext y; simp [coordinatewiseConjCLM_apply]
  rw [hfun]
  have H : (LinearMap.toContinuousLinearMap L1).restrictScalars ℝ
      = (conjCLE : ℂ →L[ℝ] ℂ).comp (((fderiv ℂ f (coordinatewiseConjCLM x)).restrictScalars ℝ).comp coordinatewiseConjCLM) := by
    refine ContinuousLinearMap.ext fun h => ?_
    simp [L1, L0]
  exact (hasFDerivAt_of_restrictScalars ℝ h2 H).differentiableAt

theorem ThetaSystem₂.four (T : ThetaSystem₂ X g ι) : ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, ∃ C' : ℝ,
    ∀ (D : ℕ) (v : Fin g → ℂ) (κ : ℂ), ‖v‖ ≤ C → ‖κ‖ ≤ C → Four C' c fun x =>
      κ * tay (T.Y T.o) v D (rc x) * (starRingEnd ℂ) (T.Y T.o (rc x) 0) := by
  obtain ⟨c, hc, hF⟩ := four_of_entire n
  refine ⟨c, hc, fun C => ?_⟩
  obtain ⟨C1, hC1⟩ := tay_bound (T.an T.o) C
  have hYc : ContDiff ℂ (⊤ : WithTop ℕ∞) (fun x : Fin n → ℂ => T.Y T.o x 0) :=
    ((T.an T.o).contDiff (n := (⊤ : WithTop ℕ∞))).comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin n → ℂ) 2).exists_bound_of_continuousOn
    hYc.continuous.continuousOn
  refine ⟨C * C1 * M, fun D v κ hv hκ => ?_⟩
  let F : (Fin n → ℂ) → ℂ := fun x =>
    κ * tay (T.Y T.o) v D x * starRingEnd ℂ (T.Y T.o (coordinatewiseConj x) 0)
  have hdF : Differentiable ℂ F :=
    ((differentiable_const κ).mul (tay_differentiable (T.an T.o) v D)).mul
      (differentiable_conj_comp_coordinatewiseConj (hYc.differentiable (by simp)))
  have hper : ∀ x (l : Fin n → ℤ), F (x + zc l) = F x := by
    intro x l
    obtain ⟨ε, hε, h⟩ := T.per_o l
    have hc : coordinatewiseConj (x + zc l) = coordinatewiseConj x + zc l := by
      funext i; simp [coordinatewiseConj, zc]
    have htay : tay (T.Y T.o) v D (x + zc l)
        = ε * exp (Real.pi * I * IntMatrixBilinearForm T.E x (zc l)) * tay (T.Y T.o) v D x := by
      unfold tay
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : (fun s : ℂ => T.Y T.o (x + zc l) (s • v))
          = fun s => (ε * exp (Real.pi * I * IntMatrixBilinearForm T.E x (zc l))) * T.Y T.o x (s • v) :=
        funext fun s => h x _
      rw [e]
      simp only [iteratedDeriv_const_mul_field]
      rw [mul_div_assoc]
    have hEf : starRingEnd ℂ (IntMatrixBilinearForm T.E (coordinatewiseConj x) (zc l)) = IntMatrixBilinearForm T.E x (zc l) := by
      simp [IntMatrixBilinearForm, coordinatewiseConj, zc, map_sum, map_mul]
    have hexp : starRingEnd ℂ (exp (Real.pi * I * IntMatrixBilinearForm T.E (coordinatewiseConj x) (zc l)))
        = exp (-(Real.pi * I * IntMatrixBilinearForm T.E x (zc l))) := by
      rw [← Complex.exp_conj, map_mul, map_mul, hEf, Complex.conj_ofReal, Complex.conj_I]
      ring_nf
    have hεε : ε * starRingEnd ℂ ε = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hε]; simp
    have hee : exp (Real.pi * I * IntMatrixBilinearForm T.E x (zc l)) * exp (-(Real.pi * I * IntMatrixBilinearForm T.E x (zc l))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    simp only [F]
    rw [htay, hc, h (coordinatewiseConj x) 0, map_mul, map_mul, hexp]
    linear_combination (κ * tay (T.Y T.o) v D x * starRingEnd ℂ (T.Y T.o (coordinatewiseConj x) 0) *
      exp (Real.pi * I * IntMatrixBilinearForm T.E x (zc l)) * exp (-(Real.pi * I * IntMatrixBilinearForm T.E x (zc l)))) * hεε +
      (κ * tay (T.Y T.o) v D x * starRingEnd ℂ (T.Y T.o (coordinatewiseConj x) 0)) * hee
  have hbd : ∀ x : Fin n → ℂ, (∀ i, |(x i).im| ≤ 1) → ‖F x‖ ≤ C * C1 * M := by
    intro x hx
    let l : Fin n → ℤ := fun i => -⌊(x i).re⌋
    have hy : ‖x + zc l‖ ≤ 2 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
      have h1 : 0 ≤ (x i).re - ⌊(x i).re⌋ := by
        have := Int.floor_le (x i).re; linarith
      have h2 : (x i).re - ⌊(x i).re⌋ < 1 := by
        have := Int.lt_floor_add_one (x i).re; linarith
      have hre : ((x + zc l) i).re = (x i).re - ⌊(x i).re⌋ := by
        simp [zc, l, sub_eq_add_neg]
      have him : ((x + zc l) i).im = (x i).im := by
        simp [zc, l]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [hre, him, abs_of_nonneg h1]
      linarith [hx i]
    have hy' : ‖coordinatewiseConj (x + zc l)‖ ≤ 2 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
      simp only [coordinatewiseConj, Complex.norm_conj]
      exact (norm_le_pi_norm (x + zc l) i).trans hy
    rw [← hper x l]
    simp only [F]
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have a1 := hC1 D v (x + zc l) hv hy
    have a2 := hM (coordinatewiseConj (x + zc l)) (by simpa using hy')
    have h0 : 0 ≤ C := (norm_nonneg _).trans hκ
    exact mul_le_mul (mul_le_mul hκ a1 (norm_nonneg _) h0) a2 (norm_nonneg _)
      (mul_nonneg h0 ((norm_nonneg _).trans a1))
  have key := hF F (C * C1 * M) hdF hper hbd
  have e : (fun x : Fin n → ℝ =>
      κ * tay (T.Y T.o) v D (rc x) * (starRingEnd ℂ) (T.Y T.o (rc x) 0)) = fun x => F (rc x) := by
    funext x
    have : coordinatewiseConj (rc x) = rc x := by funext i; simp [coordinatewiseConj, rc]
    simp only [F, this]
  rw [e]
  exact key

end MumfordTateTateForms
