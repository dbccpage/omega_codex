import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Gln.ForMathlib.Compatibility.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
set_option autoImplicit false
open Filter Topology Matrix

namespace ArtinGaloisProofs.ThetaSmoothness

theorem cauchy_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {x0 x : E}
    {ε C : ℝ} (hε : 0 < ε) (hf : DifferentiableOn ℂ f (Metric.ball x0 (2 * ε)))
    (hC : ∀ y ∈ Metric.ball x0 (2 * ε), ‖f y‖ ≤ C) (hx : x ∈ Metric.ball x0 ε) :
    ‖fderiv ℂ f x‖ ≤ C / ε := by
  have hx2 : x ∈ Metric.ball x0 (2 * ε) := Metric.ball_subset_ball (by linarith) hx
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC x hx2)
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hC0 hε.le) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set t := ε / ‖v‖ with ht
  have htp : 0 < t := div_pos hε hvn
  have hmem : ∀ z : ℂ, ‖z‖ ≤ t → x + z • v ∈ Metric.ball x0 (2 * ε) := by
    intro z hz
    rw [Metric.mem_ball] at hx ⊢
    have h1 : ‖z • v‖ ≤ ε := by
      rw [norm_smul]
      calc ‖z‖ * ‖v‖ ≤ t * ‖v‖ := by gcongr
        _ = ε := by rw [ht]; field_simp
    have h2 : dist (x + z • v) x0 ≤ dist x x0 + ‖z • v‖ := by
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖x + z • v - x0‖ = ‖(x - x0) + z • v‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith
  have hg : ∀ z : ℂ, ‖z‖ ≤ t →
      HasDerivAt (fun w : ℂ => f (x + w • v)) (fderiv ℂ f (x + z • v) v) z := by
    intro z hz
    have h1 : HasDerivAt (fun w : ℂ => x + w • v) v z := by
      simpa using ((hasDerivAt_id z).smul_const v).const_add x
    exact ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hmem z hz))).hasFDerivAt).comp_hasDerivAt z h1
  have hd : DiffContOnCl ℂ (fun w : ℂ => f (x + w • v)) (Metric.ball 0 t) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball (0 : ℂ) htp.ne']
    intro z hz
    exact (hg z (by simpa using hz)).differentiableAt.differentiableWithinAt
  have key := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := C) htp hd
    (fun z hz => hC _ (hmem z (by rw [mem_sphere_zero_iff_norm] at hz; exact hz.le)))
  rw [(hg 0 (by simp [htp.le])).deriv] at key
  simp only [zero_smul, add_zero] at key
  calc ‖fderiv ℂ f x v‖ ≤ C / t := key
    _ = C / ε * ‖v‖ := by rw [ht]; field_simp

theorem det_norm_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) {c : ℝ}
    (hc : ∀ i j, ‖A i j‖ ≤ c) : ‖A.det‖ ≤ (Fintype.card n).factorial * c ^ Fintype.card n := by
  calc ‖A.det‖ = ‖∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ := by rw [Matrix.det_apply]
    _ ≤ ∑ σ : Equiv.Perm n, ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm n, c ^ Fintype.card n := Finset.sum_le_sum fun σ _ => by
        have hp : ‖∏ i, A (σ i) i‖ ≤ c ^ Fintype.card n := by
          rw [norm_prod]
          calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : n, c :=
                Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hc _ _)
            _ = c ^ Fintype.card n := by simp
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · rw [h, one_smul]; exact hp
        · rw [h, Units.neg_smul, one_smul, norm_neg]; exact hp
    _ = _ := by simp [Fintype.card_perm]

theorem cramer_rows {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (u : n → ℂ) :
    ∑ j, (A.updateRow j u).det • A j = A.det • u := by
  have h := Matrix.mulVec_cramer Aᵀ u
  rw [Matrix.det_transpose] at h
  rw [← h]; ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.cramer_apply, Matrix.updateCol_transpose, Matrix.det_transpose]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem det_swap_rows {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) {j j0 : n}
    (h : j ≠ j0) (p q : n → ℂ) :
    ((A.updateRow j p).updateRow j0 q).det = -((A.updateRow j q).updateRow j0 p).det := by
  have := Matrix.det_permute (Equiv.swap j j0) ((A.updateRow j q).updateRow j0 p)
  rw [Equiv.Perm.sign_swap h] at this
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at this
  rw [← this]
  congr 1
  ext a b
  by_cases ha : a = j0
  · subst ha; simp [Matrix.updateRow_apply, h]
  by_cases hb : a = j
  · subst hb; simp [Matrix.updateRow_apply, h]
  simp [Matrix.updateRow_apply, ha, hb, Equiv.swap_apply_of_ne_of_ne hb ha]

theorem eval_diff {n m : Type*} [Fintype n] (c : m → ℂ) (p : MvPolynomial (n ⊕ m) ℂ) :
    Differentiable ℂ (fun u : n → ℂ => MvPolynomial.eval (Sum.elim u c) p) := by
  refine MvPolynomial.induction_on
    (motive := fun p => Differentiable ℂ (fun u : n → ℂ => MvPolynomial.eval (Sum.elim u c) p)) p
    (fun a => by simp) (fun p q hp hq => by
      have h : (fun u : n → ℂ => MvPolynomial.eval (Sum.elim u c) (p + q)) =
          (fun u => MvPolynomial.eval (Sum.elim u c) p) + (fun u => MvPolynomial.eval (Sum.elim u c) q) := by
        funext u; simp
      rw [h]; exact hp.add hq) (fun p i hp => ?_)
  simp only [map_mul, MvPolynomial.eval_X]
  refine hp.mul ?_
  cases i with
  | inl i => simpa using differentiable_apply (𝕜 := ℂ) (F' := fun _ : n => ℂ) i
  | inr i => simp

end ArtinGaloisProofs.ThetaSmoothness
