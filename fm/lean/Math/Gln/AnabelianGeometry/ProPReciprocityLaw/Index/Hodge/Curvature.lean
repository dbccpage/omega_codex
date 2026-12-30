import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Analytic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Hodge.MeanValue
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Hodge.Trace
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Hodge.Variation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Hodge
open Matrix Filter Topology Metric
open Complex (I)

variable {n r : Type} [Fintype n] [Fintype r] [DecidableEq r] {M : Matrix n r ℝ}

def projection (M : Matrix n r ℝ) (H : Matrix n n ℝ) : Matrix n n ℝ := M * (Mᵀ * H * M)⁻¹ * Mᵀ * H

theorem gram_pos {H : Matrix n n ℝ} (hH : H.PosDef) (hM : Function.Injective M.mulVec) :
    0 < (Mᵀ * H * M).det := (hH.conjTranspose_mul_mul_same hM).det_pos

theorem projection_selfAdjoint {H : Matrix n n ℝ} (hH : H.PosDef) :
    (projection M H)ᵀ * H = H * projection M H := by
  simp [projection, transpose_nonsing_inv, show Hᵀ = H from hH.1, Matrix.mul_assoc]

theorem projection_mul_self {H : Matrix n n ℝ} (hH : H.PosDef) (hM : Function.Injective M.mulVec) :
    projection M H * projection M H = projection M H := by
  simpa [projection, Matrix.mul_assoc] using
    congr(M * $(nonsing_inv_mul _ (gram_pos hH hM).ne'.isUnit) * (Mᵀ * H * M)⁻¹ * Mᵀ * H)

namespace IsHodgeAt
variable {c k : ℝ} {H J : ℂ → Matrix n n ℝ} {S : ℂ → ℂ → Matrix n n ℝ} {w : ℂ}

theorem hasMatDeriv_gram {r : Type} (h : IsHodgeAt c k H J S w) (M : Matrix n r ℝ) (v : ℂ) :
    HasMatDeriv (fun y => Mᵀ * H y * M) (Mᵀ * H w * S v w * M) w v :=
  (((HasMatDeriv.const Mᵀ).mul (h.metric v)).mul (.const M)).congr_deriv (by simp [Matrix.mul_assoc])

theorem hasDirDeriv_rpow (h : IsHodgeAt c k H J S w) (hM : Function.Injective M.mulVec) (s : ℝ)
    (v : ℂ) : HasDirDeriv (fun y => (Mᵀ * H y * M).det ^ s)
      (s * (Mᵀ * H w * M).det ^ s * (projection M (H w) * S v w).trace) w v := by
  have ne := (gram_pos h.posDef hM).ne'
  refine ((h.hasMatDeriv_gram M v).det.comp (Real.contDiffAt_rpow_const_of_ne (p := s) ne)
    (Real.hasDerivAt_rpow_const (.inl ne))).congr_deriv ?_
  rw [Real.rpow_sub_one ne, ← Matrix.mul_assoc, trace_mul_comm _ M]
  simp only [projection, inv_def, Matrix.mul_smul, Matrix.smul_mul, trace_smul, Matrix.mul_assoc,
    Ring.inverse_eq_inv, smul_eq_mul]
  ring

theorem hasMatDeriv_projection (h : IsHodgeAt c k H J S w) (hM : Function.Injective M.mulVec)
    (v : ℂ) : HasMatDeriv (fun y => projection M (H y))
      (projection M (H w) * S v w - projection M (H w) * S v w * projection M (H w)) w v :=
  ((((HasMatDeriv.const M).mul ((h.hasMatDeriv_gram M v).inv (gram_pos h.posDef hM).ne')).mul
    (.const Mᵀ)).mul (h.metric v)).congr_deriv (by simp [projection, Matrix.mul_assoc, neg_add_eq_sub])

variable [DecidableEq n]

theorem laplacian_nonpos (h : ∀ᶠ y in 𝓝 w, IsHodgeAt c k H J S y) (hc : 0 < c)
    (hM : Function.Injective M.mulVec) (v : ℂ) :
    letI u := fun y => (Mᵀ * H y * M).det ^ (-(2 / c))
    fderiv ℝ (fderiv ℝ u) w v v + fderiv ℝ (fderiv ℝ u) w (I * v) (I * v) ≤ 0 := by
  have hw := h.self_of_nhds
  obtain ⟨T, h₁, h₂⟩ := harmonic h v
  have second {v T} (hT : HasMatDeriv (S v) T w v) :=
    (HasDirDeriv.second (h.mono fun _ hy => hy.hasDirDeriv_rpow hM (-(2 / c)) v) v).eq.symm.trans
      (((HasDirDeriv.const (-(2 / c))).mul (hw.hasDirDeriv_rpow hM (-(2 / c)) v)).mul
        ((hw.hasMatDeriv_projection hM v).mul hT).trace).eq
  rw [second h₁, second h₂]
  set P := projection M (H w)
  have key (v) :
      2 / c * (P * S (I * v) w).trace ^ 2 ≤ ((P * S v w - P * S v w * P) * S v w).trace := by
    have := trace_commutator_sq_le (P := P) hw.posDef (projection_selfAdjoint hw.posDef)
      (projection_mul_self hw.posDef hM) (selfAdjoint h v) hw.skew hw.le_trace
    rw [hw.bracket, Matrix.mul_smul, trace_smul, smul_eq_mul] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]
    linarith
  have pos := gram_pos hw.posDef hM
  have := mul_le_mul_of_nonneg_left (add_le_add (key v) (key (I * v)))
    (by positivity : 0 ≤ 2 / c * (Mᵀ * H w * M).det ^ (-(2 / c)))
  simp only [hw.rotate_rotate, Matrix.mul_neg, trace_neg, trace_add] at this ⊢
  linarith

theorem isAlmostSuperharmonic {z : ℂ} {R : ℝ}
    (h : ∀ w ∈ closedBall z (R / 2), ∀ᶠ y in 𝓝 w, IsHodgeAt c (k / R) H J S y) (hc : 0 < c)
    (hk : 0 ≤ k) (hR : 0 < R) (hM : Function.Injective M.mulVec) :
    IsAlmostSuperharmonic (2 / c * √(Fintype.card n * c) * k) 0
      (fun y => (Mᵀ * H y * M).det ^ (-(2 / c))) z R where
  circleAverage_le := by
    rw [add_zero, one_mul]
    exact circleAverage_le (by positivity)
      (fun w hw => ((h w hw).self_of_nhds.hasDirDeriv_rpow hM _ 0).smooth.of_le (by simp))
      fun w hw => laplacian_nonpos (h w hw) hc hM
  abs_log_sub_le y hy := by
    have log (w) (hw : w ∈ closedBall z (R / 2)) (v) :
        HasDirDeriv (fun y => Real.log ((Mᵀ * H y * M).det ^ (-(2 / c))))
          (-(2 / c * (projection M (H w) * S v w).trace)) w v := by
      have ne := (Real.rpow_pos_of_pos (gram_pos (h w hw).self_of_nhds.posDef hM) (-(2 / c))).ne'
      exact (((h w hw).self_of_nhds.hasDirDeriv_rpow hM _ v).comp (Real.contDiffAt_log.2 ne)
        (Real.hasDerivAt_log ne)).congr_deriv (by field_simp)
    rw [mul_div_right_comm]
    refine (convex_closedBall z (R / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (log w hw 0).hasFDerivAt.differentiableAt)
      (fun w hw => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_)
      (mem_closedBall_self (by positivity)) hy
    have hH := (h w hw).self_of_nhds.posDef
    have := Real.abs_le_sqrt <| (trace_projection_sq_le hH (projection_selfAdjoint hH)
      (projection_mul_self hH hM) (selfAdjoint (h w hw) v)).trans
        (mul_le_mul_of_nonneg_left ((h w hw).self_of_nhds.trace_le v) (Nat.cast_nonneg _))
    rw [← mul_assoc _ c, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at this
    rw [(log w hw v).eq, norm_neg, norm_mul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring)

end IsHodgeAt

end MainClauses.AnabelianReciprocity.ProP.Index.Hodge
