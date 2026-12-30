import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O

open Polynomial

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [CommRing K]

private theorem map_derivative_one_sub_X_smul (M : Matrix n n K) :
    (1 - (X : K[X]) • M.map C).map derivative = -(M.map C) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private theorem adjugate_one_sub_X_smul_eq (M : Matrix n n K) :
    (1 - (X : K[X]) • M.map C).adjugate =
      M.charpolyRev • 1 + (X : K[X]) • ((1 - (X : K[X]) • M.map C).adjugate * M.map C) := by
  have h := Matrix.adjugate_mul (1 - (X : K[X]) • M.map C)
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at h
  rw [Matrix.charpolyRev, ← h]
  abel

private theorem adjugate_one_sub_X_smul_eq_sum_range (M : Matrix n n K) (N : ℕ) :
    (1 - (X : K[X]) • M.map C).adjugate =
      ∑ i ∈ Finset.range N, (M.charpolyRev * X ^ i) • (M.map C) ^ i +
        (X : K[X]) ^ N • ((1 - (X : K[X]) • M.map C).adjugate * (M.map C) ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc]
    conv_lhs => rw [ih]
    congr 1
    conv_lhs => rw [adjugate_one_sub_X_smul_eq M]
    rw [Matrix.add_mul, smul_add, Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.smul_mul,
      smul_smul, Matrix.mul_assoc, ← pow_succ', ← pow_succ, mul_comm ((X : K[X]) ^ N)]


private theorem jac {R : Type*} [CommRing R]
    (A : Matrix n n R[X]) :
    derivative A.det = ∑ j, (A.updateCol j (fun k => derivative (A k j))).det := by
  simp only [Matrix.det_apply, map_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, derivative_prod_finset, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Units.smul_def]
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  simp only [Matrix.updateCol_apply]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [if_neg (Finset.ne_of_mem_erase hi)]

private theorem cramer_sum_det_updateCol_eq_trace_adjugate_mul {R : Type*} [CommRing R]
    (A B : Matrix n n R) :
    ∑ j, (A.updateCol j (fun k => B k j)).det = Matrix.trace (A.adjugate * B) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp [Matrix.mulVec, dotProduct]


private theorem derivative_charpolyRev_eq_neg_trace (M : Matrix n n K) :
    derivative M.charpolyRev =
      -Matrix.trace ((1 - (X : K[X]) • M.map C).adjugate * M.map C) := by
  rw [Matrix.charpolyRev, jac]
  have : ∀ j, (fun k => derivative ((1 - (X : K[X]) • M.map C) k j)) =
      fun k => (-(M.map C)) k j := by
    intro j; funext k; rw [← map_derivative_one_sub_X_smul M]; rfl
  simp only [this]
  rw [cramer_sum_det_updateCol_eq_trace_adjugate_mul, Matrix.mul_neg, Matrix.trace_neg]

private theorem trMapPow (M : Matrix n n K) (k : ℕ) :
    Matrix.trace ((M.map C) ^ k) = C (Matrix.trace (M ^ k)) := by
  rw [AddMonoidHom.map_trace C, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_pow]

private theorem trace_adjugate_mul_eq_sum_range (M : Matrix n n K) (N : ℕ) :
    Matrix.trace ((1 - (X : K[X]) • M.map C).adjugate * M.map C) =
      ∑ i ∈ Finset.range N, M.charpolyRev * X ^ i * C (Matrix.trace (M ^ (i + 1))) +
        (X : K[X]) ^ N * Matrix.trace ((1 - (X : K[X]) • M.map C).adjugate * (M.map C) ^ (N + 1)) := by
  conv_lhs => rw [adjugate_one_sub_X_smul_eq_sum_range M N]
  rw [Matrix.add_mul, Matrix.trace_add, Finset.sum_mul, Matrix.trace_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, ← pow_succ, trMapPow, smul_eq_mul]
  · rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_assoc, ← pow_succ, smul_eq_mul]

private theorem newton_identity_charpolyRev_coeff (M : Matrix n n K) (m : ℕ) (hm : 0 < m) :
    (m : K) * M.charpolyRev.coeff m =
      -∑ i ∈ Finset.Icc 1 m, Matrix.trace (M ^ i) * M.charpolyRev.coeff (m - i) := by
  have h := congrArg (fun p => p.coeff (m - 1)) (derivative_charpolyRev_eq_neg_trace M)
  simp only [trace_adjugate_mul_eq_sum_range M m, coeff_derivative, Nat.sub_add_cancel hm, coeff_neg, coeff_add,
    coeff_X_pow_mul', finsetSum_coeff, coeff_mul_C, coeff_mul_X_pow'] at h
  rw [if_neg (by omega), add_zero] at h
  have hre : ∀ f : ℕ → K, ∑ i ∈ Finset.Icc 1 m, f i = ∑ j ∈ Finset.range m, f (j + 1) := by
    intro f
    refine Finset.sum_bij' (fun i _ => i - 1) (fun j _ => j + 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi; omega
    · intro j hj; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi; congr 1; omega
  have hc : ((m - 1 : ℕ) : K) + 1 = (m : K) := by
    rw [← Nat.cast_succ]; congr 1; omega
  rw [hc] at h
  rw [hre, mul_comm, h]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  rw [if_pos (by omega), mul_comm]
  congr 2
  omega


theorem newtonIdentitiesDet_holds : NewtonIdentitiesDet.{u} := by
  intro K V _ _ _ _ A c h0 hunit hrec
  classical
  let b := Module.finBasis K V
  set M := LinearMap.toMatrix b b A with hM
  have htr : ∀ i, LinearMap.trace K V (A ^ i) = Matrix.trace (M ^ i) := by
    intro i; rw [LinearMap.trace_eq_matrix_trace K b, LinearMap.toMatrix_pow]
  have hdet : LinearMap.det (-A) = M.charpolyRev.coeff (Module.finrank K V) := by
    rw [← LinearMap.det_toMatrix b, map_neg, ← hM, Matrix.det_neg, ← M.reverse_charpoly,
      coeff_reverse, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, revAt_le le_rfl,
      Nat.sub_self, Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, ← mul_assoc, ← pow_add,
      Even.neg_one_pow ⟨_, rfl⟩, one_mul]
  have key : ∀ m, m ≤ Module.finrank K V → c m = M.charpolyRev.coeff m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · rw [h0, coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]
      · have h1 := hrec m hpos hm
        have h2 := newton_identity_charpolyRev_coeff M m hpos
        have h3 : (m : K) * c m = (m : K) * M.charpolyRev.coeff m := by
          rw [h1, h2]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_Icc] at hi
          rw [htr, ih (m - i) (by omega) (by omega)]
        exact mul_left_cancel₀ (hunit m hpos hm) h3
  rw [hdet, key _ le_rfl]

end O
end PadicSections
