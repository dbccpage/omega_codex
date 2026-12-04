import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import MUB.CenterGramBridge

/-!
# Shifted Hermitian Sylvester Criterion, Frobenius/Weyl Perturbation & `CenterGramBridge`

Discharges all analytic `Terms` of `MUB.CenterGramBridge` unconditionally over Mathlib `v4.33.0`:
1. **Part 1**: Shifted Hermitian Sylvester criterion (`posDef_of_leadingPrincipalMinors_pos`,
   `posDef_of_scaled_leadingPrincipalMinors_pos`, `shifted_posDef_of_leadingPrincipalMinors_pos`),
   plus spectral / quadratic-form equivalences (`shifted_posDef_iff_eigenvalues_gt`,
   `shifted_posSemidef_iff_eigenvalues_ge`).
2. **Part 2**: Explicit Frobenius norm `frobNorm` (isolated from `L2Operator` norm scope),
   Hermitianization `hermitianize`, Cauchy-Schwarz quadratic bound, and Weyl eigenvalue perturbation.
3. **Part 3**: `L2Operator` norm vs `frobNorm`, Courant-Fischer conditioning singular-value lower
   bound, Weyl singular-value perturbation, minimum-norm preimage bound on `(ker T)ᗮ`, and
   the unconditional bridge theorem `t1_block_positivity_of_shifted_sylvester_and_bridge`.
-/

namespace MUBFullBridge.HermitianSylvester

open WithLp Matrix
open scoped ComplexOrder Matrix

-- ============================================================================
-- Part 1: Shifted Hermitian Sylvester Criterion & Spectral Equivalences
-- ============================================================================

section Part1

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Leading `k × k` principal submatrix of an `n × n` matrix (`k ≤ n`). -/
def leadingSubmatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) {k : ℕ} (hk : k ≤ n) :
    Matrix (Fin k) (Fin k) 𝕜 :=
  M.submatrix (Fin.castLE hk) (Fin.castLE hk)

lemma leadingSubmatrix_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.IsHermitian)
    {k : ℕ} (hk : k ≤ n) : (leadingSubmatrix M hk).IsHermitian :=
  hM.submatrix (Fin.castLE hk)

omit [RCLike 𝕜] in
lemma leadingSubmatrix_refl {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) :
    leadingSubmatrix M (le_refl n) = M := by
  ext i j
  simp [leadingSubmatrix]

omit [RCLike 𝕜] in
lemma leadingSubmatrix_trans {n m k : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜)
    (hkm : k ≤ m) (hmn : m ≤ n) :
    leadingSubmatrix (leadingSubmatrix M hmn) hkm = leadingSubmatrix M (hkm.trans hmn) := by
  ext i j
  simp [leadingSubmatrix]

lemma leadingSubmatrix_sub_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) (c : 𝕜)
    {k : ℕ} (hk : k ≤ n) :
    leadingSubmatrix (M - c • (1 : Matrix (Fin n) (Fin n) 𝕜)) hk =
      leadingSubmatrix M hk - c • (1 : Matrix (Fin k) (Fin k) 𝕜) := by
  ext i j
  simp [leadingSubmatrix, Matrix.one_apply, Fin.ext_iff]

private lemma isHermitian_im_det_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n 𝕜} (hM : M.IsHermitian) : RCLike.im M.det = 0 := by
  rw [hM.det_eq_prod_eigenvalues]
  induction (Finset.univ : Finset n) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, RCLike.mul_im, RCLike.ofReal_re, RCLike.ofReal_im, ih]
    ring

private lemma isHermitian_diag_im_eq_zero {n : Type*} [Fintype n]
    {M : Matrix n n 𝕜} (hM : M.IsHermitian) (i : n) : RCLike.im (M i i) = 0 := by
  have hconj : star (M i i) = M i i := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM.eq i) i
  exact RCLike.conj_eq_iff_im.mp hconj

private lemma isHermitian_real_smul_one {n : Type*} [Fintype n] [DecidableEq n] (c : ℝ) :
    ((c : 𝕜) • (1 : Matrix n n 𝕜)).IsHermitian :=
  (Matrix.isHermitian_one (n := n) (α := 𝕜)).smul
    (show IsSelfAdjoint (c : 𝕜) from RCLike.conj_ofReal c)

private lemma posDef_fin_one_of_pos {S : Matrix (Fin 1) (Fin 1) 𝕜} (hS : S.IsHermitian)
    (h00 : 0 < S 0 0) : S.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hS fun y hy => ?_
  have hy0 : y 0 ≠ 0 := fun h => hy (funext fun i => by fin_cases i; exact h)
  have hcalc : star y ⬝ᵥ S *ᵥ y = (S 0 0) * (star (y 0) * y 0) := by
    simp only [dotProduct, mulVec, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Pi.star_apply]
    rw [← mul_assoc, mul_comm (star (y 0)) (S 0 0), mul_assoc]
  rw [hcalc]
  have hstar_eq : star (y 0) * y 0 = ((‖y 0‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  have hstar : 0 < star (y 0) * y 0 := by
    rw [hstar_eq, RCLike.ofReal_pos]
    exact sq_pos_of_pos (norm_pos_iff.mpr hy0)
  exact mul_pos h00 hstar

/-- **Hermitian Sylvester Criterion**: an `n × n` Hermitian matrix whose leading principal minors
for `1 ≤ k ≤ n` are strictly positive is strictly positive definite. -/
theorem posDef_of_leadingPrincipalMinors_pos :
    ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) 𝕜}, M.IsHermitian →
      (∀ (k : ℕ), 1 ≤ k → ∀ (hk : k ≤ n), 0 < (leadingSubmatrix M hk).det) →
      M.PosDef
  | 0, M, hM, _ =>
    Matrix.PosDef.of_dotProduct_mulVec_pos hM fun x hx =>
      False.elim (hx (Subsingleton.elim x 0))
  | n + 1, M, hM, hMinors => by
    let A : Matrix (Fin n) (Fin n) 𝕜 := leadingSubmatrix M (Nat.le_succ n)
    have hA_herm : A.IsHermitian := leadingSubmatrix_isHermitian hM (Nat.le_succ n)
    have hA_minors : ∀ (k : ℕ), 1 ≤ k → ∀ (hk : k ≤ n), 0 < (leadingSubmatrix A hk).det := by
      intro k hk1 hk
      simpa [A, leadingSubmatrix_trans] using hMinors k hk1 (hk.trans (Nat.le_succ n))
    have hA : A.PosDef := posDef_of_leadingPrincipalMinors_pos hA_herm hA_minors
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    let M' : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) 𝕜 := M.submatrix e e
    have hM'_herm : M'.IsHermitian := hM.submatrix e
    have h11 : M'.toBlocks₁₁ = A := by
      ext i j
      simp [M', A, leadingSubmatrix, e]
      rfl
    let B : Matrix (Fin n) (Fin 1) 𝕜 := M'.toBlocks₁₂
    let D : Matrix (Fin 1) (Fin 1) 𝕜 := M'.toBlocks₂₂
    have h21 : M'.toBlocks₂₁ = Bᴴ := by
      ext i j
      simp only [Matrix.toBlocks₂₁, Matrix.conjTranspose_apply, B, Matrix.toBlocks₁₂]
      simpa [Matrix.conjTranspose_apply] using
        (congr_fun (congr_fun hM'_herm.eq (Sum.inr i)) (Sum.inl j)).symm
    have hM'_eq : M' = Matrix.fromBlocks A B Bᴴ D := by
      calc M' = Matrix.fromBlocks M'.toBlocks₁₁ M'.toBlocks₁₂ M'.toBlocks₂₁ M'.toBlocks₂₂ :=
            (Matrix.fromBlocks_toBlocks M').symm
        _ = Matrix.fromBlocks A B Bᴴ D := by rw [h11, h21]
    let _ : Invertible A := hA.isUnit.invertible
    let S : Matrix (Fin 1) (Fin 1) 𝕜 := D - Bᴴ * A⁻¹ * B
    have hS_herm : S.IsHermitian := by
      have hfrom : (Matrix.fromBlocks A B Bᴴ D).IsHermitian := hM'_eq ▸ hM'_herm
      exact (Matrix.IsHermitian.fromBlocks₁₁ B D hA_herm).mp hfrom
    have hdet_eq : M.det = A.det * S.det := by
      calc M.det = M'.det := (Matrix.det_submatrix_equiv_self e M).symm
        _ = (Matrix.fromBlocks A B Bᴴ D).det := by rw [hM'_eq]
        _ = A.det * (D - Bᴴ * ⅟A * B).det := Matrix.det_fromBlocks₁₁ A B Bᴴ D
        _ = A.det * S.det := by simp [S, Matrix.invOf_eq_nonsing_inv]
    have hM_det_pos : 0 < M.det := by
      simpa [leadingSubmatrix_refl] using hMinors (n + 1) (Nat.succ_pos n) (le_refl (n + 1))
    have hA_det_pos : 0 < A.det := hA.det_pos
    have hS_det_eq : S.det = S 0 0 := Matrix.det_fin_one S
    have hA_re_pos : 0 < RCLike.re A.det := (RCLike.pos_iff.mp hA_det_pos).1
    have hA_im : RCLike.im A.det = 0 := (RCLike.pos_iff.mp hA_det_pos).2
    have hM_re_pos : 0 < RCLike.re M.det := (RCLike.pos_iff.mp hM_det_pos).1
    have hS_im : RCLike.im (S 0 0) = 0 := isHermitian_diag_im_eq_zero hS_herm 0
    have hre_mul : RCLike.re M.det = RCLike.re A.det * RCLike.re (S 0 0) := by
      rw [hdet_eq, hS_det_eq, RCLike.mul_re, hA_im, hS_im, mul_zero, sub_zero]
    have hS_re_pos : 0 < RCLike.re (S 0 0) := by
      nlinarith [hA_re_pos, hM_re_pos, hre_mul]
    have hS_00_pos : 0 < S 0 0 := RCLike.pos_iff.mpr ⟨hS_re_pos, hS_im⟩
    have hS_posDef : S.PosDef := posDef_fin_one_of_pos hS_herm hS_00_pos
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hM fun z hz => ?_
    let w : Fin n ⊕ Fin 1 → 𝕜 := z ∘ e
    let x : Fin n → 𝕜 := w ∘ Sum.inl
    let y : Fin 1 → 𝕜 := w ∘ Sum.inr
    have hw_eq : w = x ⊕ᵥ y := (Sum.elim_comp_inl_inr w).symm
    have hquad_eq :
        star z ⬝ᵥ M *ᵥ z = (star (x ⊕ᵥ y)) ᵥ* (Matrix.fromBlocks A B Bᴴ D) ⬝ᵥ (x ⊕ᵥ y) := by
      calc star z ⬝ᵥ M *ᵥ z
          = ∑ i, star (z i) * ∑ j, M i j * z j := by simp [dotProduct, mulVec]
        _ = ∑ i, star (z (e i)) * ∑ j, M (e i) (e j) * z (e j) := by
            rw [← e.sum_comp]
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            exact (e.sum_comp _).symm
        _ = star w ⬝ᵥ M' *ᵥ w := by simp [dotProduct, mulVec, M', w]
        _ = (star (x ⊕ᵥ y)) ᵥ* (Matrix.fromBlocks A B Bᴴ D) ⬝ᵥ (x ⊕ᵥ y) := by
            rw [← Matrix.dotProduct_mulVec, hM'_eq, hw_eq]
    rw [hquad_eq, Matrix.schur_complement_eq₁₁ B D x y hA_herm]
    have hfirst_nonneg : 0 ≤ (star (x + (A⁻¹ * B) *ᵥ y)) ᵥ* A ⬝ᵥ (x + (A⁻¹ * B) *ᵥ y) := by
      rw [← Matrix.dotProduct_mulVec]
      exact hA.posSemidef.dotProduct_mulVec_nonneg _
    by_cases hy : y = 0
    · have hx : x ≠ 0 := by
        intro hx0
        apply hz
        ext k
        have hw0 : w (e.symm k) = 0 := by
          rw [hw_eq]
          cases e.symm k with
          | inl i => simp [hx0]
          | inr j => simp [hy]
        simpa [w] using hw0
      have hx_add : x + (A⁻¹ * B) *ᵥ y ≠ 0 := by simpa [hy] using hx
      have hfirst_pos : 0 < (star (x + (A⁻¹ * B) *ᵥ y)) ᵥ* A ⬝ᵥ (x + (A⁻¹ * B) *ᵥ y) := by
        rw [← Matrix.dotProduct_mulVec]
        exact hA.dotProduct_mulVec_pos hx_add
      have hsecond_zero : (star y) ᵥ* S ⬝ᵥ y = 0 := by simp [hy]
      simpa [S, hsecond_zero] using hfirst_pos
    · have hsecond_pos : 0 < (star y) ᵥ* S ⬝ᵥ y := by
        rw [← Matrix.dotProduct_mulVec]
        exact hS_posDef.dotProduct_mulVec_pos hy
      exact add_pos_of_nonneg_of_pos hfirst_nonneg hsecond_pos

/-- Positive-scaled leading principal minors (such as `2^(46 k)` Bareiss pivots) imply `PosDef`. -/
theorem posDef_of_scaled_leadingPrincipalMinors_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) 𝕜}
    (hM : M.IsHermitian)
    (hScaled : ∀ (k : ℕ), 1 ≤ k → ∀ (hk : k ≤ n),
      ∃ s : ℝ, 0 < s ∧ 0 < s * RCLike.re (leadingSubmatrix M hk).det) :
    M.PosDef := by
  refine posDef_of_leadingPrincipalMinors_pos hM fun k hk1 hk => ?_
  obtain ⟨s, hs_pos, hprod⟩ := hScaled k hk1 hk
  have hre : 0 < RCLike.re (leadingSubmatrix M hk).det := by nlinarith
  have him : RCLike.im (leadingSubmatrix M hk).det = 0 :=
    isHermitian_im_det_eq_zero (leadingSubmatrix_isHermitian hM hk)
  exact RCLike.pos_iff.mpr ⟨hre, him⟩

/-- **Shifted Hermitian Sylvester Criterion**: if all leading principal minors of
`M - (c : 𝕜) • 1` are strictly positive, then `M - (c : 𝕜) • 1` is positive definite. -/
theorem shifted_posDef_of_leadingPrincipalMinors_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) 𝕜}
    (hM : M.IsHermitian) (c : ℝ)
    (hMinors : ∀ (k : ℕ), 1 ≤ k → ∀ (hk : k ≤ n),
      0 < (leadingSubmatrix M hk - (c : 𝕜) • (1 : Matrix (Fin k) (Fin k) 𝕜)).det) :
    (M - (c : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)).PosDef := by
  have hShift_herm : (M - (c : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)).IsHermitian :=
    hM.sub (isHermitian_real_smul_one c)
  refine posDef_of_leadingPrincipalMinors_pos hShift_herm fun k hk1 hk => ?_
  rw [leadingSubmatrix_sub_smul]
  exact hMinors k hk1 hk

/-- Scaled version of the shifted Hermitian Sylvester criterion (for Bareiss integer pivots). -/
theorem shifted_posDef_of_scaled_leadingPrincipalMinors_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) 𝕜}
    (hM : M.IsHermitian) (c : ℝ)
    (hScaled : ∀ (k : ℕ), 1 ≤ k → ∀ (hk : k ≤ n),
      ∃ s : ℝ, 0 < s ∧
        0 < s * RCLike.re (leadingSubmatrix M hk - (c : 𝕜) • (1 : Matrix (Fin k) (Fin k) 𝕜)).det) :
    (M - (c : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)).PosDef := by
  have hShift_herm : (M - (c : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)).IsHermitian :=
    hM.sub (isHermitian_real_smul_one c)
  refine posDef_of_scaled_leadingPrincipalMinors_pos hShift_herm fun k hk1 hk => ?_
  rw [leadingSubmatrix_sub_smul]
  exact hScaled k hk1 hk

private lemma spectral_shift_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n 𝕜} (hM : M.IsHermitian) (c : ℝ) :
    M - (c : 𝕜) • (1 : Matrix n n 𝕜) =
      Unitary.conjStarAlgAut 𝕜 _ hM.eigenvectorUnitary
        (Matrix.diagonal fun i => ((hM.eigenvalues i - c : ℝ) : 𝕜)) := by
  conv_lhs => rw [hM.spectral_theorem]
  have h1 : (1 : Matrix n n 𝕜) =
      Unitary.conjStarAlgAut 𝕜 _ hM.eigenvectorUnitary (Matrix.diagonal fun _ => (1 : 𝕜)) := by
    simp [Matrix.diagonal_one]
  rw [h1, ← map_smul, ← map_sub]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_sub]
  · simp [hij]

/-- Spectral equivalence for shifted positive definiteness:
`(M - (c : 𝕜) • 1).PosDef ↔ ∀ i, c < hM.eigenvalues i`. -/
theorem shifted_posDef_iff_eigenvalues_gt {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n 𝕜} (hM : M.IsHermitian) (c : ℝ) :
    (M - (c : 𝕜) • (1 : Matrix n n 𝕜)).PosDef ↔ ∀ i : n, c < hM.eigenvalues i := by
  rw [spectral_shift_eq hM c, Unitary.conjStarAlgAut_apply,
    Unitary.isUnit_coe.posDef_star_right_conjugate_iff, Matrix.posDef_diagonal_iff]
  refine forall_congr' fun i => ?_
  rw [RCLike.ofReal_pos, sub_pos]

/-- Spectral equivalence for shifted positive semidefiniteness:
`(M - (c : 𝕜) • 1).PosSemidef ↔ ∀ i, c ≤ hM.eigenvalues i`. -/
theorem shifted_posSemidef_iff_eigenvalues_ge {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n 𝕜} (hM : M.IsHermitian) (c : ℝ) :
    (M - (c : 𝕜) • (1 : Matrix n n 𝕜)).PosSemidef ↔ ∀ i : n, c ≤ hM.eigenvalues i := by
  rw [spectral_shift_eq hM c, Unitary.conjStarAlgAut_apply,
    Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff, Matrix.posSemidef_diagonal_iff]
  refine forall_congr' fun i => ?_
  rw [RCLike.ofReal_nonneg, sub_nonneg]

lemma re_star_dotProduct_self_eq_norm_sq {n : Type*} [Fintype n] (x : n → 𝕜) :
    RCLike.re (star x ⬝ᵥ x) = ‖WithLp.toLp 2 x‖ ^ 2 := by
  have h1 : star x ⬝ᵥ x = inner 𝕜 (WithLp.toLp 2 x) (WithLp.toLp 2 x) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [h1, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma re_star_dotProduct_shift_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n 𝕜) (c : ℝ) (x : n → 𝕜) :
    RCLike.re (star x ⬝ᵥ (M - (c : 𝕜) • (1 : Matrix n n 𝕜)) *ᵥ x) =
      RCLike.re (star x ⬝ᵥ M *ᵥ x) - c * ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, map_sub, smul_eq_mul, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
    zero_mul, sub_zero, re_star_dotProduct_self_eq_norm_sq]

/-- Quadratic-form equivalence for shifted positive definiteness. -/
theorem shifted_posDef_iff_re_dotProduct_gt {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n 𝕜} (hM : M.IsHermitian) (c : ℝ) :
    (M - (c : 𝕜) • (1 : Matrix n n 𝕜)).PosDef ↔
      ∀ x : n → 𝕜, x ≠ 0 → c * ‖WithLp.toLp 2 x‖ ^ 2 < RCLike.re (star x ⬝ᵥ M *ᵥ x) := by
  have hShift_herm : (M - (c : 𝕜) • (1 : Matrix n n 𝕜)).IsHermitian :=
    hM.sub (isHermitian_real_smul_one c)
  constructor
  · intro hPos x hx
    have hgt := hPos.re_dotProduct_pos hx
    rw [re_star_dotProduct_shift_mulVec] at hgt
    linarith
  · intro hgt
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hShift_herm fun x hx => ?_
    refine RCLike.pos_iff.mpr ⟨?_, hShift_herm.im_star_dotProduct_mulVec_self x⟩
    rw [re_star_dotProduct_shift_mulVec]
    linarith [hgt x hx]

/-- Quadratic-form equivalence for shifted positive semidefiniteness. -/
theorem shifted_posSemidef_iff_re_dotProduct_ge {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n 𝕜} (hM : M.IsHermitian) (c : ℝ) :
    (M - (c : 𝕜) • (1 : Matrix n n 𝕜)).PosSemidef ↔
      ∀ x : n → 𝕜, c * ‖WithLp.toLp 2 x‖ ^ 2 ≤ RCLike.re (star x ⬝ᵥ M *ᵥ x) := by
  have hShift_herm : (M - (c : 𝕜) • (1 : Matrix n n 𝕜)).IsHermitian :=
    hM.sub (isHermitian_real_smul_one c)
  constructor
  · intro hPos x
    have hge := hPos.re_dotProduct_nonneg x
    rw [re_star_dotProduct_shift_mulVec] at hge
    linarith
  · intro hge
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hShift_herm fun x => ?_
    refine RCLike.nonneg_iff.mpr ⟨?_, hShift_herm.im_star_dotProduct_mulVec_self x⟩
    rw [re_star_dotProduct_shift_mulVec]
    linarith [hge x]

/-- Direct corollary of the shifted Hermitian Sylvester criterion: strict Rayleigh lower bound
for all nonzero vectors and strict eigenvalue lower bound. -/
theorem shifted_sylvester_rayleigh_and_eigenvalues {n : ℕ} {M : Matrix (Fin n) (Fin n) 𝕜}
    (hM : M.IsHermitian) (c : ℝ)
    (hMinors : ∀ (k : ℕ), 1 ≤ k → ∀ (hk : k ≤ n),
      0 < (leadingSubmatrix M hk - (c : 𝕜) • (1 : Matrix (Fin k) (Fin k) 𝕜)).det) :
    (∀ x : Fin n → 𝕜, x ≠ 0 → c * ‖WithLp.toLp 2 x‖ ^ 2 < RCLike.re (star x ⬝ᵥ M *ᵥ x)) ∧
    (∀ i : Fin n, c < hM.eigenvalues i) := by
  have hPos := shifted_posDef_of_leadingPrincipalMinors_pos hM c hMinors
  exact ⟨(shifted_posDef_iff_re_dotProduct_gt hM c).mp hPos,
    (shifted_posDef_iff_eigenvalues_gt hM c).mp hPos⟩

end Part1

-- ============================================================================
-- Part 2: Explicit Frobenius Norm, Hermitianization & Weyl Perturbation
-- ============================================================================

section Part2

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]

/-- Explicit Frobenius norm `‖E‖_F = √(∑ i, ∑ j, ‖E i j‖^2)`, defined independently of
scoped `Norm (Matrix ...)` instances so it coexists cleanly with `L2Operator`. -/
noncomputable def frobNorm (E : Matrix m n 𝕜) : ℝ :=
  √(∑ i, ∑ j, ‖E i j‖ ^ 2)

theorem frobNorm_nonneg (E : Matrix m n 𝕜) : 0 ≤ frobNorm E :=
  Real.sqrt_nonneg _

section FrobeniusScope

open scoped Matrix.Norms.Frobenius

private lemma frobNorm_eq_norm (E : Matrix m n 𝕜) : frobNorm E = ‖E‖ := by
  rw [frobNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.rpow_two]

theorem frobNorm_conjTranspose (E : Matrix m n 𝕜) : frobNorm Eᴴ = frobNorm E := by
  simp [frobNorm_eq_norm, Matrix.frobenius_norm_conjTranspose]

theorem frobNorm_add_le (A B : Matrix m n 𝕜) : frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  simpa [frobNorm_eq_norm] using norm_add_le A B

theorem frobNorm_smul (a : 𝕜) (E : Matrix m n 𝕜) : frobNorm (a • E) = ‖a‖ * frobNorm E := by
  simpa [frobNorm_eq_norm] using norm_smul a E

theorem norm_mulVec_le_frobNorm (E : Matrix m n 𝕜) (x : n → 𝕜) :
    ‖WithLp.toLp 2 (E *ᵥ x)‖ ≤ frobNorm E * ‖WithLp.toLp 2 x‖ := by
  have hcol : E * Matrix.replicateCol Unit x = Matrix.replicateCol Unit (E *ᵥ x) := by
    ext i _
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hmul : ‖Matrix.replicateCol Unit (E *ᵥ x)‖ ≤
      ‖E‖ * ‖Matrix.replicateCol Unit x‖ := by
    rw [← hcol]
    exact Matrix.frobenius_norm_mul E (Matrix.replicateCol Unit x)
  rw [Matrix.frobenius_norm_replicateCol, Matrix.frobenius_norm_replicateCol, ← frobNorm_eq_norm] at hmul
  exact hmul

end FrobeniusScope

/-- Quadratic-form Cauchy-Schwarz bound via Frobenius norm. -/
theorem abs_re_star_dotProduct_mulVec_le_frobNorm (E : Matrix n n 𝕜) (x : n → 𝕜) :
    |RCLike.re (star x ⬝ᵥ E *ᵥ x)| ≤ frobNorm E * ‖WithLp.toLp 2 x‖ ^ 2 := by
  have h1 : |RCLike.re (star x ⬝ᵥ E *ᵥ x)| ≤ ‖star x ⬝ᵥ E *ᵥ x‖ := RCLike.abs_re_le_norm _
  have h2 : star x ⬝ᵥ E *ᵥ x = inner 𝕜 (WithLp.toLp 2 x) (WithLp.toLp 2 (E *ᵥ x)) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have h3 : ‖inner 𝕜 (WithLp.toLp 2 x) (WithLp.toLp 2 (E *ᵥ x))‖ ≤
      ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 (E *ᵥ x)‖ := norm_inner_le_norm _ _
  have h4 := norm_mulVec_le_frobNorm E x
  calc |RCLike.re (star x ⬝ᵥ E *ᵥ x)|
      ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 (E *ᵥ x)‖ := h1.trans (h2 ▸ h3)
    _ ≤ ‖WithLp.toLp 2 x‖ * (frobNorm E * ‖WithLp.toLp 2 x‖) :=
        mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    _ = frobNorm E * ‖WithLp.toLp 2 x‖ ^ 2 := by ring

/-- Hermitianization `(1 / 2) • (E + Eᴴ)`. -/
noncomputable def hermitianize (E : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  ((1 / 2 : ℝ) : 𝕜) • (E + Eᴴ)

omit [Fintype n] in
theorem isHermitian_hermitianize (E : Matrix n n 𝕜) : (hermitianize E).IsHermitian := by
  unfold hermitianize
  exact (Matrix.isHermitian_add_transpose_self E).smul (RCLike.conj_ofReal (1 / 2 : ℝ))

theorem frobNorm_hermitianize_le (E : Matrix n n 𝕜) : frobNorm (hermitianize E) ≤ frobNorm E := by
  unfold hermitianize
  rw [frobNorm_smul]
  have hnorm_half : ‖((1 / 2 : ℝ) : 𝕜)‖ = (1 / 2 : ℝ) := by
    rw [RCLike.norm_ofReal]
    norm_num
  rw [hnorm_half]
  have hadd := frobNorm_add_le E Eᴴ
  rw [frobNorm_conjTranspose] at hadd
  linarith

theorem re_star_dotProduct_hermitianize_mulVec (E : Matrix n n 𝕜) (x : n → 𝕜) :
    RCLike.re (star x ⬝ᵥ hermitianize E *ᵥ x) = RCLike.re (star x ⬝ᵥ E *ᵥ x) := by
  have hconj : star x ⬝ᵥ Eᴴ *ᵥ x = star (star x ⬝ᵥ E *ᵥ x) := by
    calc star x ⬝ᵥ Eᴴ *ᵥ x
        = ∑ i, star (x i) * ∑ j, star (E j i) * x j := by
          simp [dotProduct, mulVec, Matrix.conjTranspose_apply]
      _ = ∑ i, ∑ j, star (x i) * (star (E j i) * x j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ j, ∑ i, star (x i) * (star (E j i) * x j) := Finset.sum_comm
      _ = ∑ j, star (star (x j)) * ∑ i, star (E j i) * star (x i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [star_star]
          ring
      _ = star (∑ j, star (x j) * ∑ i, E j i * x i) := by
          simp only [star_sum, star_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = star (star x ⬝ᵥ E *ᵥ x) := by simp [dotProduct, mulVec]
  have hre_conj : RCLike.re (star x ⬝ᵥ Eᴴ *ᵥ x) = RCLike.re (star x ⬝ᵥ E *ᵥ x) := by
    rw [hconj, RCLike.star_def, RCLike.conj_re]
  unfold hermitianize
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    smul_eq_mul, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero,
    map_add, hre_conj]
  ring

theorem abs_re_star_dotProduct_hermitianize_mulVec_le_frobNorm (E : Matrix n n 𝕜) (x : n → 𝕜) :
    |RCLike.re (star x ⬝ᵥ hermitianize E *ᵥ x)| ≤ frobNorm E * ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [re_star_dotProduct_hermitianize_mulVec]
  exact abs_re_star_dotProduct_mulVec_le_frobNorm E x

/-- **Weyl eigenvalue lower perturbation** (general Hermitian perturbation `Δ` with quadratic
bound `|xᴴ Δ x| ≤ ε ‖x‖²`): preserves `c - ε ≤ λ_min(A + Δ)`. -/
theorem weyl_shifted_posSemidef [DecidableEq n] {A Δ : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hΔ : Δ.IsHermitian) {c ε : ℝ}
    (hAc : (A - (c : 𝕜) • (1 : Matrix n n 𝕜)).PosSemidef)
    (hΔ_bound : ∀ x : n → 𝕜, |RCLike.re (star x ⬝ᵥ Δ *ᵥ x)| ≤ ε * ‖WithLp.toLp 2 x‖ ^ 2) :
    ((A + Δ) - ((c - ε : ℝ) : 𝕜) • (1 : Matrix n n 𝕜)).PosSemidef ∧
    (∀ i : n, c - ε ≤ (hA.add hΔ).eigenvalues i) := by
  have hSum_herm : (A + Δ).IsHermitian := hA.add hΔ
  have hge : ∀ x : n → 𝕜,
      (c - ε) * ‖WithLp.toLp 2 x‖ ^ 2 ≤ RCLike.re (star x ⬝ᵥ (A + Δ) *ᵥ x) := by
    intro x
    have hAx := (shifted_posSemidef_iff_re_dotProduct_ge hA c).mp hAc x
    have hΔx := (abs_le.mp (hΔ_bound x)).1
    rw [Matrix.add_mulVec, dotProduct_add, map_add]
    linarith
  have hPos := (shifted_posSemidef_iff_re_dotProduct_ge hSum_herm (c - ε)).mpr hge
  exact ⟨hPos, (shifted_posSemidef_iff_eigenvalues_ge hSum_herm (c - ε)).mp hPos⟩

/-- Strict **Weyl eigenvalue lower perturbation** for Hermitian `Δ` with `|xᴴ Δ x| ≤ ε ‖x‖²`. -/
theorem weyl_shifted_posDef [DecidableEq n] {A Δ : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hΔ : Δ.IsHermitian) {c ε : ℝ}
    (hAc : (A - (c : 𝕜) • (1 : Matrix n n 𝕜)).PosDef)
    (hΔ_bound : ∀ x : n → 𝕜, |RCLike.re (star x ⬝ᵥ Δ *ᵥ x)| ≤ ε * ‖WithLp.toLp 2 x‖ ^ 2) :
    ((A + Δ) - ((c - ε : ℝ) : 𝕜) • (1 : Matrix n n 𝕜)).PosDef ∧
    (∀ x : n → 𝕜, x ≠ 0 →
      (c - ε) * ‖WithLp.toLp 2 x‖ ^ 2 < RCLike.re (star x ⬝ᵥ (A + Δ) *ᵥ x)) ∧
    (∀ i : n, c - ε < (hA.add hΔ).eigenvalues i) := by
  have hSum_herm : (A + Δ).IsHermitian := hA.add hΔ
  have hgt : ∀ x : n → 𝕜, x ≠ 0 →
      (c - ε) * ‖WithLp.toLp 2 x‖ ^ 2 < RCLike.re (star x ⬝ᵥ (A + Δ) *ᵥ x) := by
    intro x hx
    have hAx := (shifted_posDef_iff_re_dotProduct_gt hA c).mp hAc x hx
    have hΔx := (abs_le.mp (hΔ_bound x)).1
    rw [Matrix.add_mulVec, dotProduct_add, map_add]
    linarith
  have hPos := (shifted_posDef_iff_re_dotProduct_gt hSum_herm (c - ε)).mpr hgt
  exact ⟨hPos, hgt, (shifted_posDef_iff_eigenvalues_gt hSum_herm (c - ε)).mp hPos⟩

/-- Strict **Weyl perturbation** under Frobenius norm bound `frobNorm E ≤ ε` and Hermitianization. -/
theorem weyl_shifted_posDef_of_frobNorm [DecidableEq n] {A E : Matrix n n 𝕜}
    (hA : A.IsHermitian) {c ε : ℝ}
    (hAc : (A - (c : 𝕜) • (1 : Matrix n n 𝕜)).PosDef)
    (hE : frobNorm E ≤ ε) :
    ((A + hermitianize E) - ((c - ε : ℝ) : 𝕜) • (1 : Matrix n n 𝕜)).PosDef ∧
    (∀ x : n → 𝕜, x ≠ 0 →
      (c - ε) * ‖WithLp.toLp 2 x‖ ^ 2 < RCLike.re (star x ⬝ᵥ (A + hermitianize E) *ᵥ x)) ∧
    (∀ i : n, c - ε < (hA.add (isHermitian_hermitianize E)).eigenvalues i) := by
  refine weyl_shifted_posDef hA (isHermitian_hermitianize E) hAc fun x => ?_
  calc |RCLike.re (star x ⬝ᵥ hermitianize E *ᵥ x)|
      ≤ frobNorm E * ‖WithLp.toLp 2 x‖ ^ 2 :=
        abs_re_star_dotProduct_hermitianize_mulVec_le_frobNorm E x
    _ ≤ ε * ‖WithLp.toLp 2 x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hE (sq_nonneg _)

/-- Non-strict **Weyl perturbation** (`λ_min(A + hermitianize E) ≥ c - ε`). -/
theorem weyl_shifted_posSemidef_of_frobNorm [DecidableEq n] {A E : Matrix n n 𝕜}
    (hA : A.IsHermitian) {c ε : ℝ}
    (hAc : (A - (c : 𝕜) • (1 : Matrix n n 𝕜)).PosSemidef)
    (hE : frobNorm E ≤ ε) :
    ((A + hermitianize E) - ((c - ε : ℝ) : 𝕜) • (1 : Matrix n n 𝕜)).PosSemidef ∧
    (∀ i : n, c - ε ≤ (hA.add (isHermitian_hermitianize E)).eigenvalues i) := by
  refine weyl_shifted_posSemidef hA (isHermitian_hermitianize E) hAc fun x => ?_
  calc |RCLike.re (star x ⬝ᵥ hermitianize E *ᵥ x)|
      ≤ frobNorm E * ‖WithLp.toLp 2 x‖ ^ 2 :=
        abs_re_star_dotProduct_hermitianize_mulVec_le_frobNorm E x
    _ ≤ ε * ‖WithLp.toLp 2 x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hE (sq_nonneg _)

end Part2

-- ============================================================================
-- Part 3: L2Operator Conditioning, Singular Values, Weyl SV & CenterGramBridge
-- ============================================================================

section Part3

section L2OperatorScope

open scoped Matrix.Norms.L2Operator

variable {m n r 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype r]
  [DecidableEq m] [DecidableEq n] [DecidableEq r] [RCLike 𝕜]

/-- Rectangular matrix-to-CLM map on Euclidean space, matching `Matrix.Norms.L2Operator`. -/
noncomputable def toEuclidCLM (A : Matrix m n 𝕜) :
    EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m :=
  ((Matrix.toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap) A

omit [DecidableEq m] in
lemma toEuclidCLM_apply (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    toEuclidCLM A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

omit [DecidableEq m] in
lemma norm_toEuclidCLM (A : Matrix m n 𝕜) : ‖toEuclidCLM A‖ = ‖A‖ := rfl

lemma toEuclidCLM_mul {l : Type*} [Fintype l] [DecidableEq l]
    (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    toEuclidCLM (A * B) x = toEuclidCLM A (toEuclidCLM B x) := by
  ext i
  simp [toEuclidCLM_apply, Matrix.mulVec_mulVec]

omit [DecidableEq m] in
/-- L2 operator norm is bounded above by the Frobenius norm. -/
theorem l2OpNorm_le_frobNorm (E : Matrix m n 𝕜) : ‖E‖ ≤ frobNorm E := by
  rw [← norm_toEuclidCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg E) fun x => ?_
  simpa [toEuclidCLM_apply] using norm_mulVec_le_frobNorm E x.ofLp

/-- Norm of `T v` squared via Rayleigh quotient of `T.adjoint ∘ₗ T` in its eigenbasis. -/
private lemma norm_sq_eq_sum_singularValues_sq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {d : ℕ} (hd : Module.finrank 𝕜 E = d) (v : E) :
    let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hd
    ‖T v‖ ^ 2 = ∑ i : Fin d, T.singularValues i ^ 2 * ‖b.repr v i‖ ^ 2 := by
  intro b
  have h1 : (‖T v‖ ^ 2 : ℝ) = RCLike.re (inner 𝕜 v ((T.adjoint ∘ₗ T) v)) := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [h1]
  have h2 : inner 𝕜 v ((T.adjoint ∘ₗ T) v) =
      inner 𝕜 (b.repr v) (b.repr ((T.adjoint ∘ₗ T) v)) :=
    (b.repr.inner_map_map v ((T.adjoint ∘ₗ T) v)).symm
  rw [h2, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heig : b.repr ((T.adjoint ∘ₗ T) v) i =
      (T.isSymmetric_adjoint_comp_self.eigenvalues hd i : 𝕜) * b.repr v i :=
    T.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply hd v i
  rw [RCLike.inner_apply', heig, ← mul_assoc, mul_comm (starRingEnd 𝕜 (b.repr v i)),
    mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re,
    T.sq_singularValues_fin hd i]

private lemma norm_sq_eq_sum_repr_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) 𝕜 E) (v : E) :
    ‖v‖ ^ 2 = ∑ i : Fin d, ‖b.repr v i‖ ^ 2 := by
  rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]

/-- Courant-Fischer upper bound: on the orthogonal complement of the top `k` right singular
vectors of `T`, `‖T v‖ ≤ T.singularValues k * ‖v‖`. -/
private lemma norm_le_singularValues_on_orth
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {d : ℕ} (hd : Module.finrank 𝕜 E = d) (k : ℕ) (hk : k < d) :
    let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hd
    let S : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range fun i : {i : Fin d // i.val < k} => b i.1)
    Module.finrank 𝕜 Sᗮ ≥ d - k ∧
      ∀ v ∈ Sᗮ, ‖T v‖ ≤ T.singularValues k * ‖v‖ := by
  intro b S
  have hfinS : Module.finrank 𝕜 S ≤ k := by
    have hcard : Fintype.card {i : Fin d // i.val < k} ≤ k := by
      have hle := Fintype.card_le_of_injective
        (fun i : {i : Fin d // i.val < k} => (⟨i.1.1, i.2⟩ : Fin k))
        fun a b hab => Subtype.ext (Fin.ext (by simpa using congr_arg Fin.val hab))
      simpa using hle
    have : DecidableEq E := Classical.decEq E
    have h1 : Module.finrank 𝕜 S ≤
        (Set.range fun i : {i : Fin d // i.val < k} => b i.1).toFinset.card :=
      finrank_span_le_card _
    rw [Set.toFinset_card] at h1
    exact (h1.trans (Fintype.card_range_le _)).trans hcard
  have hsum : Module.finrank 𝕜 S + Module.finrank 𝕜 Sᗮ = d := by
    rw [Submodule.finrank_add_finrank_orthogonal S, hd]
  refine ⟨by omega, fun v hv => ?_⟩
  have hzero : ∀ i : Fin d, i.val < k → b.repr v i = 0 := by
    intro i hi
    have hmem : b i ∈ S := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    rw [b.repr_apply_apply]
    exact hv (b i) hmem
  have hsq : ‖T v‖ ^ 2 ≤ (T.singularValues k * ‖v‖) ^ 2 := by
    rw [norm_sq_eq_sum_singularValues_sq T hd v, mul_pow, norm_sq_eq_sum_repr_sq b v,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i.val < k
    · rw [hzero i hi, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    · have hki : k ≤ i.val := Nat.le_of_not_lt hi
      have hant : T.singularValues i ≤ T.singularValues k := T.singularValues_antitone hki
      have hsq_le : T.singularValues i ^ 2 ≤ T.singularValues k ^ 2 :=
        sq_le_sq' (by linarith [T.singularValues_nonneg i, T.singularValues_nonneg k]) hant
      exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg (T.singularValues_nonneg k) (norm_nonneg v))

/-- Courant-Fischer lower bound: on the span of the top `k + 1` right singular vectors
of `T`, `T.singularValues k * ‖v‖ ≤ ‖T v‖`. -/
private lemma singularValues_le_norm_on_top_span
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {d : ℕ} (hd : Module.finrank 𝕜 E = d) (k : ℕ) (hk : k < d) :
    let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hd
    let U : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range fun i : {i : Fin d // i.val ≤ k} => b i.1)
    Module.finrank 𝕜 U = k + 1 ∧
      ∀ v ∈ U, T.singularValues k * ‖v‖ ≤ ‖T v‖ := by
  intro b U
  have hcard : Fintype.card {i : Fin d // i.val ≤ k} = k + 1 := by
    let e : {i : Fin d // i.val ≤ k} ≃ Fin (k + 1) :=
      { toFun := fun i => ⟨i.1.1, Nat.lt_succ_of_le i.2⟩
        invFun := fun j => ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩, Nat.le_of_lt_succ j.2⟩
        left_inv := fun i => Subtype.ext (Fin.ext rfl)
        right_inv := fun j => Fin.ext rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hli : LinearIndependent 𝕜 (fun i : {i : Fin d // i.val ≤ k} => b i.1) :=
    b.toBasis.linearIndependent.comp (fun i : {i : Fin d // i.val ≤ k} => i.1) Subtype.val_injective
  have hfinU : Module.finrank 𝕜 U = k + 1 := by
    rw [finrank_span_eq_card hli, hcard]
  refine ⟨hfinU, fun v hv => ?_⟩
  have hzero : ∀ i : Fin d, k < i.val → b.repr v i = 0 := by
    intro i hi
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, hc⟩ := hv
    rw [← hc, map_sum]
    simp_rw [map_smul]
    change (∑ j : {i : Fin d // i.val ≤ k}, c j • b.repr (b j.1)).ofLp i = 0
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hjne : j.1 ≠ i := fun h => by subst h; omega
    simp [b.repr_self, hjne.symm]
  have hsq : (T.singularValues k * ‖v‖) ^ 2 ≤ ‖T v‖ ^ 2 := by
    rw [norm_sq_eq_sum_singularValues_sq T hd v, mul_pow, norm_sq_eq_sum_repr_sq b v,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : k < i.val
    · rw [hzero i hi, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    · have hik : i.val ≤ k := Nat.le_of_not_lt hi
      have hant : T.singularValues k ≤ T.singularValues i := T.singularValues_antitone hik
      have hsq_le : T.singularValues k ^ 2 ≤ T.singularValues i ^ 2 :=
        sq_le_sq' (by linarith [T.singularValues_nonneg i, T.singularValues_nonneg k]) hant
      exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  exact le_of_sq_le_sq hsq (norm_nonneg (T v))

/-- **Courant-Fischer conditioning lower bound**: if `‖W * A₀ * R - 1‖ ≤ condErr < 1`
with `W : Matrix r m 𝕜`, `A₀ : Matrix m n 𝕜`, `R : Matrix n r 𝕜`, and `0 < Fintype.card r`,
then `1 - condErr ≤ ‖W‖ * ‖R‖ * (toEuclidCLM A₀).toLinearMap.singularValues (Fintype.card r - 1)`. -/
theorem singularValue_lower_of_precondition
    {W : Matrix r m 𝕜} {A₀ : Matrix m n 𝕜} {R : Matrix n r 𝕜} {condErr : ℝ}
    (hr : 0 < Fintype.card r)
    (hCond : ‖W * A₀ * R - 1‖ ≤ condErr) (hErr : condErr < 1) :
    1 - condErr ≤
      ‖W‖ * ‖R‖ * (toEuclidCLM A₀).toLinearMap.singularValues (Fintype.card r - 1) := by
  let TW := toEuclidCLM W
  let T₀ := toEuclidCLM A₀
  let TR := toEuclidCLM R
  have hcomp : ∀ y : EuclideanSpace 𝕜 r, (1 - condErr) * ‖y‖ ≤ ‖W‖ * ‖T₀ (TR y)‖ := by
    intro y
    have hdiff : toEuclidCLM (W * A₀ * R - 1) y = TW (T₀ (TR y)) - y := by
      ext i
      simp [TW, T₀, TR, toEuclidCLM_apply, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hle1 : ‖TW (T₀ (TR y)) - y‖ ≤ condErr * ‖y‖ := by
      rw [← hdiff]
      exact (ContinuousLinearMap.le_opNorm (toEuclidCLM (W * A₀ * R - 1)) y).trans
        (mul_le_mul_of_nonneg_right (by simpa [norm_toEuclidCLM] using hCond) (norm_nonneg y))
    have hle2 : ‖y‖ - ‖TW (T₀ (TR y))‖ ≤ ‖TW (T₀ (TR y)) - y‖ := by
      have := norm_sub_norm_le y (TW (T₀ (TR y)))
      rwa [norm_sub_rev] at this
    have hle3 : ‖TW (T₀ (TR y))‖ ≤ ‖W‖ * ‖T₀ (TR y)‖ := by
      simpa [TW, norm_toEuclidCLM] using TW.le_opNorm (T₀ (TR y))
    linarith
  have hTR_inj : Function.Injective TR := by
    intro y₁ y₂ hy
    rw [← sub_eq_zero]
    have hsub := hcomp (y₁ - y₂)
    have hzero : T₀ (TR (y₁ - y₂)) = 0 := by simp [map_sub, hy]
    rw [hzero, norm_zero, mul_zero] at hsub
    have hpos : 0 < 1 - condErr := sub_pos.mpr hErr
    have hyn : ‖y₁ - y₂‖ ≤ 0 := by nlinarith
    exact norm_le_zero_iff.mp hyn
  have hTR_lin_inj : Function.Injective TR.toLinearMap := hTR_inj
  have hr_le_n : Fintype.card r ≤ Fintype.card n := by
    have := LinearMap.finrank_le_finrank_of_injective hTR_lin_inj
    simpa [finrank_euclideanSpace] using this
  have hfin_range : Module.finrank 𝕜 (LinearMap.range TR.toLinearMap) = Fintype.card r := by
    rw [LinearMap.finrank_range_of_inj hTR_lin_inj, finrank_euclideanSpace]
  let k : ℕ := Fintype.card r - 1
  have hk_lt_n : k < Fintype.card n := by omega
  obtain ⟨hfinS_orth, hS_orth⟩ :=
    norm_le_singularValues_on_orth T₀.toLinearMap (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n)) k hk_lt_n
  set b₀ := T₀.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis
    (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n))
  set S₀ : Submodule 𝕜 (EuclideanSpace 𝕜 n) :=
    Submodule.span 𝕜 (Set.range fun i : {i : Fin (Fintype.card n) // i.val < k} => b₀ i.1)
  have hfin_inter : 0 < Module.finrank 𝕜 ↥(LinearMap.range TR.toLinearMap ⊓ S₀ᗮ) := by
    have hsup_le : Module.finrank 𝕜 ↥(LinearMap.range TR.toLinearMap ⊔ S₀ᗮ) ≤ Fintype.card n := by
      simpa [finrank_euclideanSpace] using
        Submodule.finrank_le (LinearMap.range TR.toLinearMap ⊔ S₀ᗮ)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range TR.toLinearMap) S₀ᗮ
    omega
  have hne : LinearMap.range TR.toLinearMap ⊓ S₀ᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfin_inter
    exact Nat.not_lt_zero 0 hfin_inter
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rcases hv_mem with ⟨⟨y, rfl⟩, hv_orth⟩
  have hy_ne : y ≠ 0 := fun hy0 => hv_ne (by simp [hy0])
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hlow : (1 - condErr) * ‖y‖ ≤ ‖W‖ * ‖T₀ (TR y)‖ := hcomp y
  have hup1 : ‖T₀ (TR y)‖ ≤ T₀.toLinearMap.singularValues k * ‖TR y‖ := hS_orth (TR y) hv_orth
  have hup2 : ‖TR y‖ ≤ ‖R‖ * ‖y‖ := by simpa [TR, norm_toEuclidCLM] using TR.le_opNorm y
  have hcomb : (1 - condErr) * ‖y‖ ≤ (‖W‖ * ‖R‖ * T₀.toLinearMap.singularValues k) * ‖y‖ := by
    calc (1 - condErr) * ‖y‖
        ≤ ‖W‖ * ‖T₀ (TR y)‖ := hlow
      _ ≤ ‖W‖ * (T₀.toLinearMap.singularValues k * ‖TR y‖) :=
          mul_le_mul_of_nonneg_left hup1 (norm_nonneg W)
      _ ≤ ‖W‖ * (T₀.toLinearMap.singularValues k * (‖R‖ * ‖y‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hup2 (T₀.toLinearMap.singularValues_nonneg k))
            (norm_nonneg W)
      _ = (‖W‖ * ‖R‖ * T₀.toLinearMap.singularValues k) * ‖y‖ := by ring
  exact le_of_mul_le_mul_right hcomb hy_pos

omit [DecidableEq m] in
/-- **Weyl singular-value perturbation**: for any `A A₀ : Matrix m n 𝕜` and `k : ℕ`,
`σ_k(A₀) - ‖A - A₀‖ ≤ σ_k(A)`. -/
theorem weyl_singularValues_sub_le (A A₀ : Matrix m n 𝕜) (k : ℕ) :
    (toEuclidCLM A₀).toLinearMap.singularValues k - ‖A - A₀‖ ≤
      (toEuclidCLM A).toLinearMap.singularValues k := by
  let T := toEuclidCLM A
  let T₀ := toEuclidCLM A₀
  by_cases hk : k < Fintype.card n
  · obtain ⟨hfinS, hS_orth⟩ :=
      norm_le_singularValues_on_orth T.toLinearMap (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n)) k hk
    obtain ⟨hfinU, hU_span⟩ :=
      singularValues_le_norm_on_top_span T₀.toLinearMap (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n)) k hk
    set b := T.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis
      (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n))
    set S : Submodule 𝕜 (EuclideanSpace 𝕜 n) :=
      Submodule.span 𝕜 (Set.range fun i : {i : Fin (Fintype.card n) // i.val < k} => b i.1)
    set b₀ := T₀.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis
      (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n))
    set U₀ : Submodule 𝕜 (EuclideanSpace 𝕜 n) :=
      Submodule.span 𝕜 (Set.range fun i : {i : Fin (Fintype.card n) // i.val ≤ k} => b₀ i.1)
    have hfin_inter : 0 < Module.finrank 𝕜 ↥(U₀ ⊓ Sᗮ) := by
      have hsup_le : Module.finrank 𝕜 ↥(U₀ ⊔ Sᗮ) ≤ Fintype.card n := by
        simpa [finrank_euclideanSpace] using Submodule.finrank_le (U₀ ⊔ Sᗮ)
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq U₀ Sᗮ
      omega
    have hne : U₀ ⊓ Sᗮ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hfin_inter
      exact Nat.not_lt_zero 0 hfin_inter
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rcases hv_mem with ⟨hvU, hvS⟩
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hlow : T₀.toLinearMap.singularValues k * ‖v‖ ≤ ‖T₀ v‖ := hU_span v hvU
    have hup : ‖T v‖ ≤ T.toLinearMap.singularValues k * ‖v‖ := hS_orth v hvS
    have hdiff : ‖T₀ v‖ - ‖T v‖ ≤ ‖A - A₀‖ * ‖v‖ := by
      have hsub : T v - T₀ v = toEuclidCLM (A - A₀) v := by
        ext i
        simp [T, T₀, toEuclidCLM_apply, Matrix.sub_mulVec]
      have h1 : ‖T₀ v‖ - ‖T v‖ ≤ ‖T v - T₀ v‖ := by
        have := norm_sub_norm_le (T₀ v) (T v)
        rwa [norm_sub_rev] at this
      have h2 : ‖toEuclidCLM (A - A₀) v‖ ≤ ‖A - A₀‖ * ‖v‖ := by
        simpa [norm_toEuclidCLM] using (toEuclidCLM (A - A₀)).le_opNorm v
      linarith [h1, hsub ▸ h2]
    have hcomb : T₀.toLinearMap.singularValues k * ‖v‖ ≤
        (T.toLinearMap.singularValues k + ‖A - A₀‖) * ‖v‖ := by
      linarith
    have hle := le_of_mul_le_mul_right hcomb hv_pos
    linarith
  · have hzero : T₀.toLinearMap.singularValues k = 0 := by
      apply LinearMap.singularValues_of_finrank_le
      simpa [finrank_euclideanSpace] using Nat.le_of_not_lt hk
    rw [hzero]
    linarith [T.toLinearMap.singularValues_nonneg k, norm_nonneg (A - A₀)]

omit [DecidableEq m] in
/-- Weyl singular-value perturbation using Frobenius norm `frobNorm (A - A₀)`. -/
theorem weyl_singularValues_sub_frobNorm_le (A A₀ : Matrix m n 𝕜) (k : ℕ) :
    (toEuclidCLM A₀).toLinearMap.singularValues k - frobNorm (A - A₀) ≤
      (toEuclidCLM A).toLinearMap.singularValues k := by
  linarith [weyl_singularValues_sub_le A A₀ k, l2OpNorm_le_frobNorm (A - A₀)]

omit [DecidableEq m] [DecidableEq r] in
/-- **Preimage norm bound** on `(ker T)ᗮ`: if `finrank (range T) ≤ Fintype.card r` and
`0 < Fintype.card r`, then `σ_{r-1}(A) * ‖v‖ ≤ ‖T v‖` for all `v ∈ (ker T)ᗮ`. -/
theorem preimage_norm_le_of_mem_orthogonal_ker
    (A : Matrix m n 𝕜) (_hr : 0 < Fintype.card r)
    (hrank : Module.finrank 𝕜 (LinearMap.range (toEuclidCLM A).toLinearMap) ≤ Fintype.card r)
    {v : EuclideanSpace 𝕜 n} (hv : v ∈ (LinearMap.ker (toEuclidCLM A).toLinearMap)ᗮ) :
    (toEuclidCLM A).toLinearMap.singularValues (Fintype.card r - 1) * ‖v‖ ≤
      ‖toEuclidCLM A v‖ := by
  let T := (toEuclidCLM A).toLinearMap
  let hd := finrank_euclideanSpace (𝕜 := 𝕜) (ι := n)
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hd
  have hzero : ∀ i : Fin (Fintype.card n), Fintype.card r ≤ i.val → b.repr v i = 0 := by
    intro i hi
    have hge : Module.finrank 𝕜 T.range ≤ i.val := hrank.trans hi
    have hsv0 : T.singularValues i.val = 0 :=
      (LinearMap.singularValues_eq_zero_iff_le_finrank_range T).mpr hge
    have hnorm0 : ‖T (b i)‖ ^ 2 = 0 := by
      rw [norm_sq_eq_sum_singularValues_sq T hd (b i)]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp [hsv0]
      · have hrepr : b.repr (b i) j = 0 := by
          simp [b.repr_self, hji]
        rw [hrepr, norm_zero, zero_pow two_ne_zero, mul_zero]
    have hker : b i ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker]
      have hsq : ‖T (b i)‖ ≤ 0 := by nlinarith [norm_nonneg (T (b i)), hnorm0]
      exact norm_le_zero_iff.mp hsq
    rw [b.repr_apply_apply]
    exact hv (b i) hker
  have hsq : (T.singularValues (Fintype.card r - 1) * ‖v‖) ^ 2 ≤ ‖T v‖ ^ 2 := by
    rw [norm_sq_eq_sum_singularValues_sq T hd v, mul_pow, norm_sq_eq_sum_repr_sq b v,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : Fintype.card r ≤ i.val
    · rw [hzero i hi, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    · have hik : i.val ≤ Fintype.card r - 1 := by omega
      have hant : T.singularValues (Fintype.card r - 1) ≤ T.singularValues i :=
        T.singularValues_antitone hik
      have hsq_le : T.singularValues (Fintype.card r - 1) ^ 2 ≤ T.singularValues i ^ 2 :=
        sq_le_sq' (by linarith [T.singularValues_nonneg i, T.singularValues_nonneg (Fintype.card r - 1)]) hant
      exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  exact le_of_sq_le_sq hsq (norm_nonneg (T v))

omit [DecidableEq m] [DecidableEq r] in
/-- Existence of a minimum-norm preimage in `(ker T)ᗮ` for any `y ∈ range T`. -/
theorem exists_preimage_with_singularValue_bound
    (A : Matrix m n 𝕜) (hr : 0 < Fintype.card r)
    (hrank : Module.finrank 𝕜 (LinearMap.range (toEuclidCLM A).toLinearMap) ≤ Fintype.card r)
    {y : EuclideanSpace 𝕜 m} (hy : y ∈ LinearMap.range (toEuclidCLM A).toLinearMap) :
    ∃ Δ : n → 𝕜, A *ᵥ Δ = y.ofLp ∧
      (toEuclidCLM A).toLinearMap.singularValues (Fintype.card r - 1) * ‖WithLp.toLp 2 Δ‖ ≤ ‖y‖ := by
  let T := (toEuclidCLM A).toLinearMap
  obtain ⟨x, hx⟩ := hy
  have hdec : LinearMap.ker T ⊔ (LinearMap.ker T)ᗮ = ⊤ :=
    Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hmem : x ∈ LinearMap.ker T ⊔ (LinearMap.ker T)ᗮ := hdec ▸ Submodule.mem_top
  obtain ⟨xk, hxk, xo, hxo, hsum⟩ := Submodule.mem_sup.mp hmem
  have hTxo : toEuclidCLM A xo = y := by
    have : T x = T xk + T xo := by rw [← map_add, hsum]
    rw [LinearMap.mem_ker.mp hxk, zero_add] at this
    change T xo = y
    rw [← this]
    exact hx
  refine ⟨xo.ofLp, ?_, ?_⟩
  · simpa [toEuclidCLM_apply] using congr_arg WithLp.ofLp hTxo
  · have hbound := preimage_norm_le_of_mem_orthogonal_ker A hr hrank hxo
    simpa [hTxo] using hbound

-- ============================================================================
-- Final Unconditional Bridge Theorem Discharging `MUB.CenterGramBridge`
-- ============================================================================

/-- **Unconditional `T_1` Center-Gram Block Positivity Bridge**:
Discharges all analytic `Terms` of `MUB.CenterGramBridge.center_gram_bridge_positivity`:
given a Hermitian block `G₀ : Matrix (Fin d) (Fin d) ℂ` whose `(1/512)`-shifted leading
principal minors (optionally scaled by positive Bareiss denominators `s > 0`) are strictly
positive, conditioning matrices `W, A₀, A, R` satisfying rational norm/error bounds
(`normW ≤ 2`, `normR ≤ 4`, `condErr < 1/2`, `mapErr < 1/32`), a preimage `Δ ∈ (ker A)ᗮ`
with residual `‖A *ᵥ Δ‖₂ ≤ total` (`32 * total < 1/1000`), and error matrix `E` with
`‖E‖_F ≤ ‖Δ‖₂`, the exact perturbed Hermitian matrix `G₀ + hermitianize E` satisfies:
1. `(61/64000) * ‖x‖₂² < Re (xᴴ (G₀ + hermitianize E) x)` for all `x ≠ 0`,
2. `((G₀ + hermitianize E) - (61/64000 : ℂ) • 1).PosDef`,
3. `∀ i, (61/64000 : ℝ) < λ_i(G₀ + hermitianize E)`. -/
theorem t1_block_positivity_of_shifted_sylvester_and_bridge
    {d : ℕ}
    (G₀ : Matrix (Fin d) (Fin d) ℂ) (hG₀ : G₀.IsHermitian)
    (hMinors : ∀ (k : ℕ), 1 ≤ k → ∀ (hk : k ≤ d),
      ∃ s : ℝ, 0 < s ∧
        0 < s * RCLike.re
          (leadingSubmatrix G₀ hk - ((1 / 512 : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)).det)
    (W : Matrix r m ℂ) (A₀ A : Matrix m n ℂ) (R : Matrix n r ℂ)
    (hr : 0 < Fintype.card r)
    (hrank : Module.finrank ℂ (LinearMap.range (toEuclidCLM A).toLinearMap) ≤ Fintype.card r)
    (normW normR condErr mapErr total : ℚ)
    (hW0 : 0 ≤ normW) (hW2 : normW ≤ 2) (hW_norm : ‖W‖ ≤ (normW : ℝ))
    (hR0 : 0 ≤ normR) (hR4 : normR ≤ 4) (hR_norm : ‖R‖ ≤ (normR : ℝ))
    (hCond : ‖W * A₀ * R - 1‖ ≤ (condErr : ℝ)) (hErr : condErr < 1 / 2)
    (hMap : frobNorm (A - A₀) ≤ (mapErr : ℝ)) (hMap_lt : mapErr < 1 / 32)
    (Δ : EuclideanSpace ℂ n) (hΔ_ker : Δ ∈ (LinearMap.ker (toEuclidCLM A).toLinearMap)ᗮ)
    (hTot_norm : ‖toEuclidCLM A Δ‖ ≤ (total : ℝ))
    (hTot0 : 0 ≤ total) (hTot_lt : 32 * total < 1 / 1000)
    (E : Matrix (Fin d) (Fin d) ℂ) (hE_le : frobNorm E ≤ ‖Δ‖) :
    (∀ x : Fin d → ℂ, x ≠ 0 →
      (61 / 64000 : ℝ) * ‖WithLp.toLp 2 x‖ ^ 2 <
        RCLike.re (star x ⬝ᵥ (G₀ + hermitianize E) *ᵥ x)) ∧
    ((G₀ + hermitianize E) - ((61 / 64000 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef ∧
    (∀ i : Fin d,
      (61 / 64000 : ℝ) < (hG₀.add (isHermitian_hermitianize E)).eigenvalues i) := by
  have hG₀_pos : (G₀ - ((1 / 512 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
    shifted_posDef_of_scaled_leadingPrincipalMinors_pos hG₀ (1 / 512 : ℝ) hMinors
  have hG_herm : (G₀ + hermitianize E).IsHermitian := hG₀.add (isHermitian_hermitianize E)
  -- Step 1: Conditioning singular value lower bound on `A₀`
  have hErr_half : (condErr : ℝ) < 1 / 2 := by
    have : (condErr : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hErr
    norm_num at this
    exact this
  have hErr_real : (condErr : ℝ) < 1 := by linarith
  have hSub_real : 1 - (condErr : ℝ) ≤
      (normW : ℝ) * (normR : ℝ) * (toEuclidCLM A₀).toLinearMap.singularValues (Fintype.card r - 1) := by
    have hcf := singularValue_lower_of_precondition hr hCond hErr_real
    have hmul : ‖W‖ * ‖R‖ * (toEuclidCLM A₀).toLinearMap.singularValues (Fintype.card r - 1) ≤
        (normW : ℝ) * (normR : ℝ) * (toEuclidCLM A₀).toLinearMap.singularValues (Fintype.card r - 1) := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul hW_norm hR_norm (norm_nonneg R) (by exact_mod_cast hW0))
        ((toEuclidCLM A₀).toLinearMap.singularValues_nonneg _)
    exact hcf.trans hmul
  have hWR_pos : 0 < normW * normR := by
    by_contra hle
    have hle' : (normW : ℝ) * (normR : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hle
    have hnonneg : 0 ≤ (normW : ℝ) * (normR : ℝ) :=
      mul_nonneg (by exact_mod_cast hW0) (by exact_mod_cast hR0)
    have hzero : (normW : ℝ) * (normR : ℝ) = 0 := le_antisymm hle' hnonneg
    rw [hzero, zero_mul] at hSub_real
    linarith
  let sigma0_q : ℚ := (1 - condErr) / (normW * normR)
  have hsigma0_real : (sigma0_q : ℝ) ≤
      (toEuclidCLM A₀).toLinearMap.singularValues (Fintype.card r - 1) := by
    have hpos_r : (0 : ℝ) < (normW : ℝ) * (normR : ℝ) := by exact_mod_cast hWR_pos
    rw [show (sigma0_q : ℝ) = (1 - (condErr : ℝ)) / ((normW : ℝ) * (normR : ℝ)) by
      push_cast [sigma0_q]; ring]
    exact (div_le_iff₀ hpos_r).mpr (by linarith)
  have hSub_q : 1 - condErr ≤ normW * normR * sigma0_q := by
    have hne : normW * normR ≠ 0 := ne_of_gt hWR_pos
    simp [sigma0_q, mul_div_cancel₀ _ hne]
  have hS0_q : 0 ≤ sigma0_q :=
    div_nonneg (by linarith) (le_of_lt hWR_pos)
  -- Step 2: Weyl singular-value perturbation on `A`
  let sigmaExact_q : ℚ := sigma0_q - mapErr
  have hsigmaExact_real : (sigmaExact_q : ℝ) ≤
      (toEuclidCLM A).toLinearMap.singularValues (Fintype.card r - 1) := by
    have hw := weyl_singularValues_sub_frobNorm_le A A₀ (Fintype.card r - 1)
    push_cast [sigmaExact_q]
    linarith
  have hsigmaExact_q_gt : (1 / 32 : ℚ) < sigmaExact_q :=
    MUB.CenterGramBridge.sigma916_exact_of_map_perturbation sigma0_q mapErr sigmaExact_q
      (MUB.CenterGramBridge.sigma916_lower_of_precondition normW normR condErr sigma0_q
        hW0 hW2 hR0 hR4 hS0_q hSub_q hErr)
      hMap_lt (le_refl _)
  have hsigmaExact_q_pos : 0 < sigmaExact_q := lt_trans (by norm_num) hsigmaExact_q_gt
  -- Step 3: Preimage norm bound on `Δ` and Frobenius error `E`
  let deltaNorm_q : ℚ := total / sigmaExact_q
  have hInv_q : sigmaExact_q * deltaNorm_q ≤ total := by
    simp [deltaNorm_q, mul_div_cancel₀ _ (ne_of_gt hsigmaExact_q_pos)]
  have hDel0_q : 0 ≤ deltaNorm_q := div_nonneg hTot0 (le_of_lt hsigmaExact_q_pos)
  have hPre_real : (toEuclidCLM A).toLinearMap.singularValues (Fintype.card r - 1) * ‖Δ‖ ≤
      ‖toEuclidCLM A Δ‖ :=
    preimage_norm_le_of_mem_orthogonal_ker A hr hrank hΔ_ker
  have hΔ_le_q : ‖Δ‖ ≤ (deltaNorm_q : ℝ) := by
    have hsigma_pos_r : (0 : ℝ) < (sigmaExact_q : ℝ) := by exact_mod_cast hsigmaExact_q_pos
    have h1 : (sigmaExact_q : ℝ) * ‖Δ‖ ≤ (total : ℝ) := by
      have h2 : (sigmaExact_q : ℝ) * ‖Δ‖ ≤
          (toEuclidCLM A).toLinearMap.singularValues (Fintype.card r - 1) * ‖Δ‖ :=
        mul_le_mul_of_nonneg_right hsigmaExact_real (norm_nonneg Δ)
      exact h2.trans (hPre_real.trans hTot_norm)
    rw [show (deltaNorm_q : ℝ) = (total : ℝ) / (sigmaExact_q : ℝ) by
      push_cast [deltaNorm_q]; ring]
    exact (le_div_iff₀ hsigma_pos_r).mpr (by linarith)
  have hE_le_q : frobNorm E ≤ (deltaNorm_q : ℝ) := hE_le.trans hΔ_le_q
  -- Step 4: Invoke `MUB.CenterGramBridge.center_gram_bridge_positivity` via a rational witness for `λ_min(G₀)`
  rcases isEmpty_or_nonempty (Fin d) with hd_empty | _
  · refine ⟨fun x hx => False.elim (hx (Subsingleton.elim x 0)), ?_, fun i => hd_empty.elim i⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (hG_herm.sub (isHermitian_real_smul_one (61 / 64000 : ℝ)))
      fun x hx => False.elim (hx (Subsingleton.elim x 0))
  · have hEig_gt : ∀ i : Fin d, (1 / 512 : ℝ) < hG₀.eigenvalues i :=
      (shifted_posDef_iff_eigenvalues_gt hG₀ (1 / 512 : ℝ)).mp hG₀_pos
    obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ hG₀.eigenvalues Finset.univ_nonempty
    have hmin_gt : (1 / 512 : ℝ) < hG₀.eigenvalues i_min := hEig_gt i_min
    obtain ⟨lambdaMin_q, hlambdaMin_lo, hlambdaMin_hi⟩ := exists_rat_btwn hmin_gt
    have hlambdaMin_lo_q : (1 / 512 : ℚ) < lambdaMin_q := by
      have h1 : ((1 / 512 : ℚ) : ℝ) < (lambdaMin_q : ℝ) := by
        simpa using hlambdaMin_lo
      exact_mod_cast h1
    let hermNorm_q : ℚ := deltaNorm_q
    let lambdaPert_q : ℚ := lambdaMin_q - hermNorm_q
    have hBridge := MUB.CenterGramBridge.center_gram_bridge_positivity
      normW normR condErr sigma0_q mapErr sigmaExact_q total deltaNorm_q hermNorm_q
      lambdaMin_q lambdaPert_q
      hW0 hW2 hR0 hR4 hS0_q hSub_q hErr hMap_lt (le_refl _) hDel0_q hInv_q hTot_lt
      (le_refl _) hlambdaMin_lo_q (le_refl _)
    have hPert_gt_real : (61 / 64000 : ℝ) < (lambdaMin_q : ℝ) - (deltaNorm_q : ℝ) := by
      have : ((61 / 64000 : ℚ) : ℝ) < (lambdaPert_q : ℝ) := by exact_mod_cast hBridge.1
      simpa [lambdaPert_q, hermNorm_q] using this
    have hG₀_shift_lam : (G₀ - ((lambdaMin_q : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
      (shifted_posDef_iff_eigenvalues_gt hG₀ (lambdaMin_q : ℝ)).mpr fun i =>
        lt_of_lt_of_le hlambdaMin_hi (hi_min i (Finset.mem_univ i))
    have hWeyl := weyl_shifted_posDef_of_frobNorm hG₀ hG₀_shift_lam hE_le_q
    have hRay : ∀ x : Fin d → ℂ, x ≠ 0 →
        (61 / 64000 : ℝ) * ‖WithLp.toLp 2 x‖ ^ 2 <
          RCLike.re (star x ⬝ᵥ (G₀ + hermitianize E) *ᵥ x) := by
      intro x hx
      have hnorm_pos : 0 < ‖WithLp.toLp 2 x‖ ^ 2 := by
        have hne : WithLp.toLp 2 x ≠ 0 := fun h => hx (congr_arg WithLp.ofLp h)
        exact sq_pos_of_pos (norm_pos_iff.mpr hne)
      have h1 : ((lambdaMin_q : ℝ) - (deltaNorm_q : ℝ)) * ‖WithLp.toLp 2 x‖ ^ 2 <
          RCLike.re (star x ⬝ᵥ (G₀ + hermitianize E) *ᵥ x) := hWeyl.2.1 x hx
      have h2 : (61 / 64000 : ℝ) * ‖WithLp.toLp 2 x‖ ^ 2 <
          ((lambdaMin_q : ℝ) - (deltaNorm_q : ℝ)) * ‖WithLp.toLp 2 x‖ ^ 2 :=
        mul_lt_mul_of_pos_right hPert_gt_real hnorm_pos
      exact h2.trans h1
    have hPos : ((G₀ + hermitianize E) - ((61 / 64000 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
      (shifted_posDef_iff_re_dotProduct_gt hG_herm (61 / 64000 : ℝ)).mpr hRay
    exact ⟨hRay, hPos, (shifted_posDef_iff_eigenvalues_gt hG_herm (61 / 64000 : ℝ)).mp hPos⟩

end L2OperatorScope

end Part3

-- ============================================================================
-- Axiom Census for Every Public Theorem in `MUBFullBridge.HermitianSylvester`
-- ============================================================================

#print axioms leadingSubmatrix_isHermitian
#print axioms leadingSubmatrix_refl
#print axioms leadingSubmatrix_trans
#print axioms leadingSubmatrix_sub_smul
#print axioms posDef_of_leadingPrincipalMinors_pos
#print axioms posDef_of_scaled_leadingPrincipalMinors_pos
#print axioms shifted_posDef_of_leadingPrincipalMinors_pos
#print axioms shifted_posDef_of_scaled_leadingPrincipalMinors_pos
#print axioms shifted_posDef_iff_eigenvalues_gt
#print axioms shifted_posSemidef_iff_eigenvalues_ge
#print axioms re_star_dotProduct_self_eq_norm_sq
#print axioms shifted_posDef_iff_re_dotProduct_gt
#print axioms shifted_posSemidef_iff_re_dotProduct_ge
#print axioms shifted_sylvester_rayleigh_and_eigenvalues
#print axioms frobNorm_nonneg
#print axioms frobNorm_conjTranspose
#print axioms frobNorm_add_le
#print axioms frobNorm_smul
#print axioms norm_mulVec_le_frobNorm
#print axioms abs_re_star_dotProduct_mulVec_le_frobNorm
#print axioms isHermitian_hermitianize
#print axioms frobNorm_hermitianize_le
#print axioms re_star_dotProduct_hermitianize_mulVec
#print axioms abs_re_star_dotProduct_hermitianize_mulVec_le_frobNorm
#print axioms weyl_shifted_posSemidef
#print axioms weyl_shifted_posDef
#print axioms weyl_shifted_posDef_of_frobNorm
#print axioms weyl_shifted_posSemidef_of_frobNorm
#print axioms toEuclidCLM_apply
#print axioms norm_toEuclidCLM
#print axioms toEuclidCLM_mul
#print axioms l2OpNorm_le_frobNorm
#print axioms singularValue_lower_of_precondition
#print axioms weyl_singularValues_sub_le
#print axioms weyl_singularValues_sub_frobNorm_le
#print axioms preimage_norm_le_of_mem_orthogonal_ker
#print axioms exists_preimage_with_singularValue_bound
#print axioms t1_block_positivity_of_shifted_sylvester_and_bridge

end MUBFullBridge.HermitianSylvester
