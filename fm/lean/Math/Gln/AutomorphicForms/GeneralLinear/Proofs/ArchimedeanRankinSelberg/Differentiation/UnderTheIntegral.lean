import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Differentiation.ExtensionByZero

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.DifferentiationUnderGLIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {F : X → GL (Fin n) 𝕜 → ℂ}

theorem fd_int' (H : Hy μ F) (y : V 𝕜 n) (hy : y ∈ U 𝕜 n) : HasFDerivAt (xt fun g => ∫ x, F x g ∂μ)
    (∑ q : Q n, xt (fun g => ∫ x, wordDerivative [q] (F x) g ∂μ) y • el y q) y := by
  simp only [extendByZero_of_mem₇ (fun g => ∫ x, wordDerivative [_] (F x) g ∂μ) y hy]
  exact fd_int H (un y hy)

theorem cd (hk : JacquetFunctionals.St_k1) (N : ℕ) : ∀ F : X → GL (Fin n) 𝕜 → ℂ, Hy μ F → ContDiffOn ℝ N (xt fun g => ∫ x, F x g ∂μ) (U 𝕜 n) := by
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
    have h1 : ContDiffOn ℝ N (fun y => ∑ q : Q n, xt (fun g => ∫ x, wordDerivative [q] (F x) g ∂μ) y * el y q Y) (U 𝕜 n) :=
      ContDiffOn.sum fun q _ => (ih _ (H.wd hk [q])).mul ((contDiffOn_el_apply q Y).of_le (by exact_mod_cast le_top))
    refine h1.congr fun y hy => ?_
    rw [(fd_int' H y hy).fderiv]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]

theorem rep_int (hk : JacquetFunctionals.St_k1) (H : Hy μ F) : Rep (fun g => ∫ x, F x g ∂μ) (xt fun g => ∫ x, F x g ∂μ) :=
  ⟨contDiffOn_infty.2 fun N => cd hk N F H, fun h => (extendByZero_val₂ (fun g => ∫ x, F x g ∂μ) h).symm⟩

theorem fld_int (hk : JacquetFunctionals.St_k1) (H : Hy μ F) (p : Q n) (g : GL (Fin n) 𝕜) :
    fld p (fun g => ∫ x, F x g ∂μ) g = ∫ x, wordDerivative [p] (F x) g ∂μ := by
  have h0 : fld p (fun g => ∫ x, F x g ∂μ) g = _ := (rep_int hk H).lieDerivative_eq_fderiv_of_rep (RealMatrixBasis p) g
  rw [h0, (fd_int H g).fderiv]
  have h1 : ∀ x, wordDerivative [p] (F x) g = ∑ q : Q n, wordDerivative [q] (F x) g * el (vl g) q (uv (g.val * RealMatrixBasis p)) := by
    intro x
    have h2 : wordDerivative [p] (F x) g = _ := (rep_extendByZero (H.sm x)).lieDerivative_eq_fderiv_of_rep (RealMatrixBasis p) g
    rw [h2, expand (rep_extendByZero (H.sm x)) (vl g) (mem_U g), unitOf_val₂]
    rfl
  simp only [h1, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun q _ => (H.int [q] g).mul_const _]
  exact Finset.sum_congr rfl fun q _ => (integral_mul_const _ _).symm

theorem wd_int (hk : JacquetFunctionals.St_k1) (H : Hy μ F) (w : List (Q n)) :
    wordDerivative w (fun g => ∫ x, F x g ∂μ) = fun g => ∫ x, wordDerivative w (F x) g ∂μ := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    show fld p (wordDerivative w fun g => ∫ x, F x g ∂μ) = _
    rw [ih]
    funext g
    exact fld_int hk (H.wd hk w) p g

theorem main : JacquetFunctionals.St_k1 → JacquetFunctionals.LieDerivativeRules → LieDerivativeUnderIntegral := by
  intro hk _ 𝕜 _ n X _ μ F h1 h2 h3
  have H : Hy μ F := ⟨h1, h2, h3⟩
  exact ⟨smooth_of_rep (rep_int hk H), fun w g => congrFun (wd_int hk H w) g⟩

end GeneralLinearForms.Proofs₂.DifferentiationUnderGLIntegral
