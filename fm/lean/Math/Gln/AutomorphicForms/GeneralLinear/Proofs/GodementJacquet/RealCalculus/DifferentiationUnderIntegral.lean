import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealCalculus.OneDerivativeUnderIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.DifferentiationUnderIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives

variable {n : ℕ}

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {F : X → GL (Fin n) ℝ → ℂ}

theorem fd_int' (H : Hy μ F) (y : V n) (hy : y ∈ U n) : HasFDerivAt (xt fun g => ∫ x, F x g ∂μ)
    (∑ c, ∑ d, xt (fun g => ∫ x, ConverseTheoremPreliminaries.wd [(c, d)] (F x) g ∂μ) y • el y c d) y := by
  simp only [extension_apply_of_mem (fun g => ∫ x, ConverseTheoremPreliminaries.wd [(_, _)] (F x) g ∂μ) y hy]
  exact fd_int H (un y hy)

theorem cd (N : ℕ) : ∀ F : X → GL (Fin n) ℝ → ℂ, Hy μ F → ContDiffOn ℝ N (xt fun g => ∫ x, F x g ∂μ) (U n) := by
  induction N with
  | zero =>
    intro F H
    exact contDiffOn_zero.2 fun y hy => (fd_int' H y hy).continuousAt.continuousWithinAt
  | succ N ih =>
    intro F H
    have hN : ((N + 1 : ℕ) : WithTop ℕ∞) = (N : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hN, contDiffOn_succ_iff_fderiv_of_isOpen U_open]
    refine ⟨fun y hy => (fd_int' H y hy).differentiableAt.differentiableWithinAt, fun h => absurd h (by simp),
      contDiffOn_clm_apply.2 fun Y => ?_⟩
    have h1 : ContDiffOn ℝ N (fun y => ∑ c, ∑ d, xt (fun g => ∫ x, ConverseTheoremPreliminaries.wd [(c, d)] (F x) g ∂μ) y * el y c d Y) (U n) :=
      ContDiffOn.sum fun c _ => ContDiffOn.sum fun d _ => (ih _ (H.wd [(c, d)])).mul
        ((contDiffOn_inverseMulEntry c d Y).of_le (by exact_mod_cast le_top))
    refine h1.congr fun y hy => ?_
    rw [(fd_int' H y hy).fderiv]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]

theorem rep_int (H : Hy μ F) : Rep (fun g => ∫ x, F x g ∂μ) (xt fun g => ∫ x, F x g ∂μ) :=
  ⟨contDiffOn_infty.2 fun N => cd N F H, fun h => (extension_apply_entries (fun g => ∫ x, F x g ∂μ) h).symm⟩

theorem smooth_of_rep₂ {f : GL (Fin n) ℝ → ℂ} {Φ : V n → ℂ} (H : Rep f Φ) : IsSmoothOnRealGroup f := by
  refine smooth_of_local_rep fun g => ⟨Φ ∘ mulL g.val 1, H.sm.comp (mulL g.val 1).contDiff.contDiffOn ?_, fun h => ?_⟩
  · intro x hx
    show (Matrix.of (uv (g.val * Matrix.of x * 1))).det ≠ 0
    have : Matrix.of (uv (g.val * Matrix.of x * 1)) = g.val * Matrix.of x := by rw [mul_one]; rfl
    rw [this, Matrix.det_mul]
    exact mul_ne_zero (mem_U g) hx
  · rw [H.eq (g * h)]
    show Φ (uv (g.val * h.val)) = Φ (uv (g.val * h.val * 1))
    rw [mul_one]

theorem el_uv_mul_single_eq_ite (g : GL (Fin n) ℝ) (a b c d : Fin n) :
    el (vl g) c d (uv (g.val * single a b 1)) = if c = a ∧ d = b then 1 else 0 := by
  rw [inverseMulEntry_apply]
  have h1 : ∑ e, iv (vl g) c e * uv (g.val * single a b 1) e d =
      ((g.inv * (g.val * single a b 1) : Matrix (Fin n) (Fin n) ℝ)) c d := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← toUnit_inv_apply (vl g) (mem_U g), toUnit_entries]
  rw [h1, ← Matrix.mul_assoc, g.inv_val, Matrix.one_mul, Matrix.single_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd ⟨h1.1.symm, h1.2.symm⟩ h2
  · exact absurd ⟨h2.1.symm, h2.2.symm⟩ h1
  · simp

theorem dE_integral_eq_integral_wd (H : Hy μ F) (a b : Fin n) (g : GL (Fin n) ℝ) :
    elementaryLieDerivative (MonoidHom.id _) a b (fun g => ∫ x, F x g ∂μ) g = ∫ x, ConverseTheoremPreliminaries.wd [(a, b)] (F x) g ∂μ := by
  rw [(rep_int H).dEq a b g, (fd_int H g).fderiv]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, el_uv_mul_single_eq_ite]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro d _ hd; simp [hd]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem wd_int (H : Hy μ F) (w : List (Fin n × Fin n)) :
    ConverseTheoremPreliminaries.wd w (fun g => ∫ x, F x g ∂μ) = fun g => ∫ x, ConverseTheoremPreliminaries.wd w (F x) g ∂μ := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    show elementaryLieDerivative (MonoidHom.id _) p.1 p.2 (ConverseTheoremPreliminaries.wd w fun g => ∫ x, F x g ∂μ) = _
    rw [ih]
    funext g
    exact dE_integral_eq_integral_wd (H.wd w) p.1 p.2 g

theorem main : ConverseTheoremPreliminaries.St_r1 → DifferentiationUnderIntegralGL := by
  intro _ n X _ μ F h1 h2 h3
  have H : Hy μ F := ⟨h1, h2, h3⟩
  exact ⟨smooth_of_rep₂ (rep_int H), fun w g => congrFun (wd_int H w) g⟩

end GeneralLinearForms.GodementJacquet.DifferentiationUnderIntegral
