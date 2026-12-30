import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Polynomial Matrix
namespace ArtinAllFieldsProofs.CyclicColumnMatrices

variable {R : Type*} [CommRing R] {N : ℕ}

theorem derivative_det (M : Matrix (Fin N) (Fin N) R[X]) :
    derivative M.det = (M.adjugate * M.map (fun a => derivative a)).trace := by
  have h1 : derivative M.det = ∑ i : Fin N, (M.updateCol i (fun j => derivative (M j i))).det := by
    simp only [det_apply, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, map_zsmul, Polynomial.derivative_prod_finset, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), updateCol_self, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun j hj => (updateCol_ne (Finset.ne_of_mem_erase hj)).symm
  rw [h1]
  simp only [trace, diag_apply, mul_apply, map_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl

theorem newton_step (y : Matrix (Fin N) (Fin N) R) (k : ℕ) :
    ((k : R) + 1) * y.charpolyRev.coeff (k + 1) =
      -∑ i ∈ Finset.range (k + 1), y.charpolyRev.coeff i * (y ^ (k - i + 1)).trace := by
  set M : Matrix (Fin N) (Fin N) R[X] := 1 - (X : R[X]) • y.map C with hM
  set P : R[X] := y.charpolyRev with hP
  let B : ℕ → Matrix (Fin N) (Fin N) R := fun m => M.adjugate.map (fun a => a.coeff m)
  have hcr : P = M.det := rfl
  have hA : M.adjugate - (X : R[X]) • (M.adjugate * y.map C) = P • (1 : Matrix (Fin N) (Fin N) R[X]) := by
    rw [hcr, ← adjugate_mul M]
    conv_rhs => arg 2; rw [hM]
    rw [mul_sub, mul_one, mul_smul_comm]
  have hmul : ∀ m i j, ((M.adjugate * y.map C) i j).coeff m = (B m * y) i j := by
    intro m i j
    simp [B, mul_apply, finsetSum_coeff]
  have h0 : B 0 = P.coeff 0 • (1 : Matrix (Fin N) (Fin N) R) := by
    ext i j
    have h := congrArg (fun a : Matrix (Fin N) (Fin N) R[X] => (a i j).coeff 0) hA
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, coeff_sub, coeff_X_mul_zero,
      sub_zero] at h
    simp only [B, map_apply, Matrix.smul_apply, smul_eq_mul, h]
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  have hs : ∀ m, B (m + 1) = P.coeff (m + 1) • (1 : Matrix (Fin N) (Fin N) R) + B m * y := by
    intro m
    ext i j
    have h := congrArg (fun a : Matrix (Fin N) (Fin N) R[X] => (a i j).coeff (m + 1)) hA
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, coeff_sub, coeff_X_mul,
      hmul] at h
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show B (m + 1) i j = (M.adjugate i j).coeff (m + 1) from rfl, sub_eq_iff_eq_add.mp h]
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  have hB : ∀ m, B m * y = ∑ i ∈ Finset.range (m + 1), P.coeff i • y ^ (m - i + 1) := by
    intro m
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      rw [hs, add_mul, ih, Finset.sum_mul, smul_mul_assoc, one_mul,
        Finset.sum_range_succ _ (m + 1), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [smul_mul_assoc, ← pow_succ]
        have := Finset.mem_range.mp hi
        congr 2
        omega
      · simp
  have hM' : M.map (fun a => derivative a) = -(y.map C) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij <;> simp [hM, *]
  have hd : derivative P = -(M.adjugate * y.map C).trace := by
    rw [hcr, derivative_det, hM', mul_neg, trace_neg]
  have h := congrArg (fun a : R[X] => a.coeff k) hd
  simp only [coeff_derivative, coeff_neg, trace, diag_apply, finsetSum_coeff, hmul] at h
  rw [mul_comm, h]
  have h' := congrArg Matrix.trace (hB k)
  rw [trace_sum] at h'
  simp only [trace_smul, smul_eq_mul] at h'
  rw [← h']
  rfl

end ArtinAllFieldsProofs.CyclicColumnMatrices
