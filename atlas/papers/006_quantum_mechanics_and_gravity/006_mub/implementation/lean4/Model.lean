import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# MUBN6Full.Model

Formal model of mutually unbiased bases in `ℂ⁶`, matrix equivalence, constructive `Attainable 3`,
and dephased flat-vector reduction (`[0, 1]^5` phases).

All theorems are proved directly from Mathlib `v4.36.0` without `sorryAx`, `native_decide`,
or custom axioms.
-/

namespace MUBN6Full

open scoped BigOperators ComplexConjugate

noncomputable section

abbrev Coord := Fin 6
abbrev CMatrix := Matrix Coord Coord ℂ
abbrev Space := EuclideanSpace ℂ Coord
abbrev Basis := OrthonormalBasis Coord ℂ Space

/-- A family of `n` orthonormal bases of `ℂ⁶` is mutually unbiased iff every cross overlap
has squared modulus `1/6`. -/
def IsMUBFamily {n : ℕ} (B : Fin n → Basis) : Prop :=
  ∀ r s, r ≠ s → ∀ i j,
    Complex.normSq (inner ℂ (B r i) (B s j)) = (1 : ℝ) / 6

/-- Existence of an `n`-member MUB family in `ℂ⁶`. -/
def Attainable (n : ℕ) : Prop :=
  ∃ B : Fin n → Basis, IsMUBFamily B

/-- Matrix formulation of an `n`-member pairwise MUB family of unitary `6 × 6` matrices. -/
def MatrixMUBFamily {n : ℕ} (B : Fin n → CMatrix) : Prop :=
  (∀ a, (B a).conjTranspose * B a = 1) ∧
    ∀ a b, a ≠ b → ∀ i j, Complex.normSq (((B a).conjTranspose * B b) i j) = (1 : ℝ) / 6

/-- Column `j` of a `6 × 6` complex matrix as a vector in `EuclideanSpace ℂ (Fin 6)`. -/
def colVec (M : CMatrix) (j : Coord) : Space :=
  WithLp.toLp 2 (fun i => M i j)

/-- The `6 × 6` matrix whose column `j` is `b j`. -/
def mat (b : Coord → Space) : CMatrix :=
  fun i j => b j i

theorem inner_colVec (M N : CMatrix) (i j : Coord) :
    inner ℂ (colVec M i) (colVec N j) = (M.conjTranspose * N) i j := by
  simp [colVec, PiLp.inner_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]

theorem colVec_mat (b : Coord → Space) (j : Coord) : colVec (mat b) j = b j := by
  ext i
  simp [colVec, mat]

theorem inner_eq_mat (b b' : Coord → Space) (i j : Coord) :
    inner ℂ (b i) (b' j) = ((mat b).conjTranspose * mat b') i j := by
  rw [← inner_colVec, colVec_mat, colVec_mat]

theorem colVec_orthonormal {M : CMatrix} (hM : M.conjTranspose * M = 1) :
    Orthonormal ℂ (colVec M) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_colVec, hM]
  simp [Matrix.one_apply]

/-- Orthonormal basis formed by the columns of a unitary `6 × 6` matrix. -/
def basisOfUnitary (M : CMatrix) (h : M.conjTranspose * M = 1) : Basis :=
  OrthonormalBasis.mk (colVec_orthonormal h)
    (((colVec_orthonormal h).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp [Space, Coord])).ge)

@[simp]
theorem basisOfUnitary_apply (M : CMatrix) (h : M.conjTranspose * M = 1) (j : Coord) :
    basisOfUnitary M h j = colVec M j := by
  simp [basisOfUnitary]

/-- The column matrix of any orthonormal basis is unitary. -/
theorem mat_unitary (b : Basis) :
    (mat (fun j => b j)).conjTranspose * mat (fun j => b j) = 1 := by
  ext i j
  rw [← inner_eq_mat, b.inner_eq_ite]
  simp [Matrix.one_apply]

/-- Equivalence between `Attainable n` and `MatrixMUBFamily` on `CMatrix`. -/
theorem attainable_iff (n : ℕ) :
    Attainable n ↔ ∃ B : Fin n → CMatrix, MatrixMUBFamily B := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨fun a => mat (fun j => B a j), fun a => mat_unitary (B a), ?_⟩
    intro a b hab i j
    rw [← inner_eq_mat]
    exact hB a b hab i j
  · rintro ⟨B, hU, hMU⟩
    refine ⟨fun a => basisOfUnitary (B a) (hU a), ?_⟩
    intro a b hab i j
    rw [basisOfUnitary_apply, basisOfUnitary_apply, inner_colVec]
    exact hMU a b hab i j

/-- Standard computational basis of `ℂ⁶`. -/
def stdBasis : Basis :=
  basisOfUnitary (1 : CMatrix) (by simp)

@[simp]
theorem stdBasis_apply (j : Coord) : stdBasis j = colVec 1 j := by
  simp [stdBasis]

theorem inner_stdBasis (j : Coord) (w : Space) :
    inner ℂ (stdBasis j) w = w j := by
  rw [stdBasis_apply, colVec, PiLp.inner_apply]
  simp [Matrix.one_apply]

/-! ## Raw Hadamard form and scaling by `1 / √6` -/

/-- Unnormalized complex Hadamard matrix of order 6: unit-modulus entries and `H^* H = 6 I`. -/
def IsRawHadamard (H : CMatrix) : Prop :=
  (∀ i j, Complex.normSq (H i j) = 1) ∧
    H.conjTranspose * H = (6 : ℂ) • (1 : CMatrix)

/-- Two unnormalized matrices are raw mutually unbiased iff `|(H^* U)_{ij}|^2 = 6`. -/
def RawMU (H U : CMatrix) : Prop :=
  ∀ i j, Complex.normSq ((H.conjTranspose * U) i j) = 6

/-- Normalization `H ↦ H / √6`. -/
def scale (H : CMatrix) : CMatrix :=
  (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) • H

private theorem sqrt6_sq : (((Real.sqrt 6 : ℝ) : ℂ)) ^ 2 = 6 := by
  have h : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  exact_mod_cast h

private theorem star_inv_sqrt6_mul :
    star (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = (1 / 6 : ℂ) := by
  have hne : (((Real.sqrt 6 : ℝ) : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast this.ne'
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← sq, sqrt6_sq]
  simp

theorem scale_gram (H K : CMatrix) :
    (scale H).conjTranspose * scale K = (1 / 6 : ℂ) • (H.conjTranspose * K) := by
  ext i j
  simp only [scale, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    ∑ k, star (((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * H k i) * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * K k j)
        = ∑ k, (star (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹)) *
            (star (H k i) * K k j) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [star_mul']
          ring
    _ = (1 / 6 : ℂ) * ∑ k, star (H k i) * K k j := by
          rw [star_inv_sqrt6_mul, Finset.mul_sum]
    _ = _ := rfl

theorem rawMU_iff_pairMU (H U : CMatrix) :
    RawMU H U ↔
      ∀ i j, Complex.normSq (((scale H).conjTranspose * scale U) i j) = (1 : ℝ) / 6 := by
  have h16 : Complex.normSq (1 / 6 : ℂ) = (1 : ℝ) / 36 := by
    rw [show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by push_cast; ring, Complex.normSq_ofReal]
    norm_num
  constructor
  · intro h i j
    rw [scale_gram, Matrix.smul_apply, smul_eq_mul, map_mul, h16, h i j]
    norm_num
  · intro h i j
    have h' := h i j
    rw [scale_gram, Matrix.smul_apply, smul_eq_mul, map_mul, h16] at h'
    linarith

theorem scale_unitary {H : CMatrix} (hH : IsRawHadamard H) :
    (scale H).conjTranspose * scale H = 1 := by
  rw [scale_gram, hH.2]
  ext i j
  simp [Matrix.one_apply]

theorem scale_one_overlap {H : CMatrix} (hH : IsRawHadamard H) (i j : Coord) :
    Complex.normSq (((1 : CMatrix).conjTranspose * scale H) i j) = (1 : ℝ) / 6 := by
  have h1 := hH.1 i j
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, scale, Matrix.smul_apply, smul_eq_mul,
    map_mul]
  have hs : Complex.normSq (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = (1 : ℝ) / 6 := by
    rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hs, h1]
  norm_num

/-! ## Constructive `Attainable 3` via qubit × qutrit tensor MUBs -/

def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem omega_isPrimitiveRoot : IsPrimitiveRoot omega 3 := by
  simpa [omega] using Complex.isPrimitiveRoot_exp 3 (by decide)

theorem omega_cube : omega ^ 3 = 1 := omega_isPrimitiveRoot.pow_eq_one

theorem omega_norm : ‖omega‖ = 1 :=
  omega_isPrimitiveRoot.norm'_eq_one (by decide)

theorem omega_normSq : Complex.normSq omega = 1 := by
  rw [Complex.normSq_eq_norm_sq, omega_norm]
  norm_num

theorem omega_sum : 1 + omega + omega ^ 2 = 0 := by
  simpa [Finset.sum_range_succ] using
    omega_isPrimitiveRoot.geom_sum_eq_zero (by decide : 1 < 3)

theorem omega_conj : conj omega = omega ^ 2 := by
  have homega : omega ≠ 0 := by
    intro hzero
    simpa [hzero] using omega_normSq
  apply mul_left_cancel₀ homega
  calc
    omega * conj omega = 1 := by simp [Complex.mul_conj, omega_normSq]
    _ = omega * omega ^ 2 := by rw [← pow_succ', omega_cube]

theorem omega_four : omega ^ 4 = omega := by
  calc
    omega ^ 4 = omega ^ 3 * omega := by ring
    _ = omega := by rw [omega_cube]; simp

theorem omega_five : omega ^ 5 = omega ^ 2 := by
  calc
    omega ^ 5 = omega ^ 3 * omega ^ 2 := by ring
    _ = omega ^ 2 := by rw [omega_cube]; simp

theorem omega_six : omega ^ 6 = 1 := by
  calc
    omega ^ 6 = (omega ^ 3) ^ 2 := by ring
    _ = 1 := by rw [omega_cube]; norm_num

namespace ThreeTensor

abbrev MatrixTwo := Matrix (Fin 2) (Fin 2) ℂ
abbrev MatrixThree := Matrix (Fin 3) (Fin 3) ℂ

def coordEquiv : Fin 2 × Fin 3 ≃ Coord := finProdFinEquiv

def tensorMatrix (A : MatrixTwo) (B : MatrixThree) : CMatrix :=
  fun i j => A (coordEquiv.symm i).1 (coordEquiv.symm j).1 *
    B (coordEquiv.symm i).2 (coordEquiv.symm j).2

lemma tensor_cross (A C : MatrixTwo) (B D : MatrixThree) (i j : Coord) :
    ((tensorMatrix A B).conjTranspose * tensorMatrix C D) i j =
      (A.conjTranspose * C) (coordEquiv.symm i).1 (coordEquiv.symm j).1 *
      (B.conjTranspose * D) (coordEquiv.symm i).2 (coordEquiv.symm j).2 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← coordEquiv.sum_comp]
  simp only [tensorMatrix, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [star_mul]
  ring

lemma tensor_gram (A : MatrixTwo) (B : MatrixThree)
    (hA : A.conjTranspose * A = 1) (hB : B.conjTranspose * B = 1) :
    (tensorMatrix A B).conjTranspose * tensorMatrix A B = 1 := by
  ext i j
  rw [tensor_cross, hA, hB]
  by_cases hij : i = j
  · subst j
    simp
  · have hp : coordEquiv.symm i ≠ coordEquiv.symm j :=
      fun h => hij (coordEquiv.symm.injective h)
    by_cases h₁ : (coordEquiv.symm i).1 = (coordEquiv.symm j).1
    · have h₂ : (coordEquiv.symm i).2 ≠ (coordEquiv.symm j).2 :=
        fun h => hp (Prod.ext h₁ h)
      simp [Matrix.one_apply, hij, h₁, h₂]
    · simp [Matrix.one_apply, hij, h₁]

theorem attainable_three_of_small_matrices
    (A : Fin 3 → MatrixTwo) (B : Fin 3 → MatrixThree)
    (hA : ∀ r, (A r).conjTranspose * A r = 1)
    (hB : ∀ r, (B r).conjTranspose * B r = 1)
    (hAcross : ∀ r s, r ≠ s → ∀ i j,
      Complex.normSq (((A r).conjTranspose * A s) i j) = (1 : ℝ) / 2)
    (hBcross : ∀ r s, r ≠ s → ∀ i j,
      Complex.normSq (((B r).conjTranspose * B s) i j) = (1 : ℝ) / 3) :
    Attainable 3 := by
  refine ⟨fun r => basisOfUnitary (tensorMatrix (A r) (B r))
    (tensor_gram (A r) (B r) (hA r) (hB r)), ?_⟩
  intro r s hrs i j
  simp only [basisOfUnitary_apply, inner_colVec, tensor_cross, Complex.normSq_mul]
  rw [hAcross r s hrs, hBcross r s hrs]
  norm_num

end ThreeTensor

namespace ThreeSmall

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def H2 : Sq 2 := !![1, 1; 1, -1]
def G2 : Sq 2 := !![1, 1; Complex.I, -Complex.I]
def H3 : Sq 3 := !![1, 1, 1; 1, omega, omega ^ 2; 1, omega ^ 2, omega]
def G3 : Sq 3 := fun i j => (![1, omega, omega] : Fin 3 → ℂ) i * H3 i j

def normalize {n : ℕ} (H : Sq n) : Sq n :=
  fun i j => (Real.sqrt (n : ℝ) : ℂ)⁻¹ * H i j

def A : Fin 3 → Sq 2 := ![1, normalize H2, normalize G2]
def B : Fin 3 → Sq 3 := ![1, normalize H3, normalize G3]

lemma normalizer_normSq (n : ℕ) :
    Complex.normSq ((Real.sqrt (n : ℝ) : ℂ)⁻¹) = (1 : ℝ) / n := by
  rw [Complex.normSq_inv, Complex.normSq_ofReal, ← sq,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  simp [one_div]

lemma normalized_cross_entry {n : ℕ} (H G : Sq n) (i j : Fin n) :
    ((normalize H).conjTranspose * normalize G) i j =
      (conj ((Real.sqrt (n : ℝ) : ℂ)⁻¹) * (Real.sqrt (n : ℝ) : ℂ)⁻¹) *
        (H.conjTranspose * G) i j := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, normalize]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [← starRingEnd_apply, map_mul]
  ring

lemma normalized_gram {n : ℕ} (hn : 0 < n) (H : Sq n)
    (hH : H.conjTranspose * H = (n : ℂ) • (1 : Sq n)) :
    (normalize H).conjTranspose * normalize H = 1 := by
  ext i j
  rw [normalized_cross_entry, hH, ← Complex.normSq_eq_conj_mul_self,
    normalizer_normSq]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  by_cases hij : i = j
  · subst j
    simp [Matrix.smul_apply, smul_eq_mul, hnC]
  · simp [Matrix.smul_apply, smul_eq_mul, hij]

lemma normalized_entry_normSq {n : ℕ} (H : Sq n) (i j : Fin n) :
    Complex.normSq (normalize H i j) = ((1 : ℝ) / n) * Complex.normSq (H i j) := by
  simp only [normalize, Complex.normSq_mul, normalizer_normSq]

lemma normalized_cross_normSq {n : ℕ} (H G : Sq n) (i j : Fin n) :
    Complex.normSq (((normalize H).conjTranspose * normalize G) i j) =
      (((1 : ℝ) / n) * ((1 : ℝ) / n)) *
        Complex.normSq ((H.conjTranspose * G) i j) := by
  simp only [normalized_cross_entry, Complex.normSq_mul, Complex.normSq_conj,
    normalizer_normSq]

lemma cross_normSq_swap {n : ℕ} (H G : Sq n) (i j : Fin n) :
    Complex.normSq ((H.conjTranspose * G) i j) =
      Complex.normSq ((G.conjTranspose * H) j i) := by
  have he : conj ((H.conjTranspose * G) i j) =
      (G.conjTranspose * H) j i := by
    change ((H.conjTranspose * G).conjTranspose) j i = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← he, Complex.normSq_conj]

lemma H2_gram : H2.conjTranspose * H2 = (2 : ℂ) • (1 : Sq 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [H2, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_succ]

lemma G2_gram : G2.conjTranspose * G2 = (2 : ℂ) • (1 : Sq 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [G2, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_succ, Complex.I_sq]

lemma H3_gram : H3.conjTranspose * H3 = (3 : ℂ) • (1 : Sq 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H3, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_succ, omega_conj] <;>
    ring_nf <;> norm_num [omega_cube, omega_four, omega_five, omega_six] <;>
    linear_combination omega_sum

lemma G3_gram : G3.conjTranspose * G3 = (3 : ℂ) • (1 : Sq 3) := by
  rw [← H3_gram]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro k _
  have hphase : conj ((![1, omega, omega] : Fin 3 → ℂ) k) *
      ((![1, omega, omega] : Fin 3 → ℂ) k) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self]
    fin_cases k <;> simp [omega_normSq]
  change conj (((![1, omega, omega] : Fin 3 → ℂ) k) * H3 k i) *
    (((![1, omega, omega] : Fin 3 → ℂ) k) * H3 k j) = _
  rw [map_mul]
  calc
    _ = (conj ((![1, omega, omega] : Fin 3 → ℂ) k) *
        ((![1, omega, omega] : Fin 3 → ℂ) k)) * (conj (H3 k i) * H3 k j) := by ring
    _ = _ := by rw [hphase, one_mul]; simp only [starRingEnd_apply]

lemma H2_unit (i j : Fin 2) : Complex.normSq (H2 i j) = 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [H2]
lemma G2_unit (i j : Fin 2) : Complex.normSq (G2 i j) = 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [G2]
lemma H3_unit (i j : Fin 3) : Complex.normSq (H3 i j) = 1 := by
  fin_cases i <;> fin_cases j <;> simp [H3, map_pow, omega_normSq]
lemma G3_unit (i j : Fin 3) : Complex.normSq (G3 i j) = 1 := by
  simp only [G3, Complex.normSq_mul, H3_unit, mul_one]
  fin_cases i <;> simp [omega_normSq]

lemma H2_G2_cross (i j : Fin 2) :
    Complex.normSq ((H2.conjTranspose * G2) i j) = 2 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [H2, G2, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, Complex.normSq_apply]

private lemma omega_sq_reduce : omega ^ 2 = -1 - omega := by
  linear_combination omega_sum
private lemma omega_seven : omega ^ 7 = omega := by
  calc
    omega ^ 7 = omega ^ 6 * omega := by ring
    _ = omega := by rw [omega_six]; ring
private lemma omega_eight : omega ^ 8 = omega ^ 2 := by
  calc
    omega ^ 8 = omega ^ 6 * omega ^ 2 := by ring
    _ = omega ^ 2 := by rw [omega_six]; ring

private lemma omega_pow_mod3 (n : ℕ) : omega ^ n = omega ^ (n % 3) := by
  exact pow_eq_pow_mod n omega_cube

lemma H3_G3_cross (i j : Fin 3) :
    Complex.normSq ((H3.conjTranspose * G3) i j) = 3 := by
  apply Complex.ofReal_injective
  change (Complex.normSq ((H3.conjTranspose * G3) i j) : ℂ) = 3
  rw [← Complex.mul_conj]
  fin_cases i <;> fin_cases j <;>
    simp [H3, G3, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, omega_conj] <;>
    ring_nf <;> norm_num [omega_cube, omega_four, omega_five, omega_six,
      omega_seven, omega_eight,
      omega_pow_mod3 9, omega_pow_mod3 10, omega_pow_mod3 11, omega_pow_mod3 12,
      omega_pow_mod3 13, omega_pow_mod3 14, omega_pow_mod3 15, omega_pow_mod3 16,
      omega_pow_mod3 17, omega_pow_mod3 18, omega_pow_mod3 19, omega_pow_mod3 20,
      omega_pow_mod3 21] <;>
    simp only [omega_sq_reduce] <;> ring

theorem A_gram (r : Fin 3) : (A r).conjTranspose * A r = 1 := by
  fin_cases r
  · simp [A]
  · simpa [A] using normalized_gram (by decide : 0 < 2) H2 H2_gram
  · simpa [A] using normalized_gram (by decide : 0 < 2) G2 G2_gram

theorem B_gram (r : Fin 3) : (B r).conjTranspose * B r = 1 := by
  fin_cases r
  · simp [B]
  · simpa [B] using normalized_gram (by decide : 0 < 3) H3 H3_gram
  · simpa [B] using normalized_gram (by decide : 0 < 3) G3 G3_gram

lemma A01 (i j : Fin 2) : Complex.normSq (((A 0).conjTranspose * A 1) i j) = (1 : ℝ) / 2 := by
  simp [A, normalized_entry_normSq, H2_unit]
lemma A02 (i j : Fin 2) : Complex.normSq (((A 0).conjTranspose * A 2) i j) = (1 : ℝ) / 2 := by
  simp [A, normalized_entry_normSq, G2_unit]
lemma A12 (i j : Fin 2) : Complex.normSq (((A 1).conjTranspose * A 2) i j) = (1 : ℝ) / 2 := by
  change Complex.normSq (((normalize H2).conjTranspose * normalize G2) i j) = (1 : ℝ) / 2
  rw [normalized_cross_normSq, H2_G2_cross]
  norm_num

lemma B01 (i j : Fin 3) : Complex.normSq (((B 0).conjTranspose * B 1) i j) = (1 : ℝ) / 3 := by
  simp [B, normalized_entry_normSq, H3_unit]
lemma B02 (i j : Fin 3) : Complex.normSq (((B 0).conjTranspose * B 2) i j) = (1 : ℝ) / 3 := by
  simp [B, normalized_entry_normSq, G3_unit]
lemma B12 (i j : Fin 3) : Complex.normSq (((B 1).conjTranspose * B 2) i j) = (1 : ℝ) / 3 := by
  change Complex.normSq (((normalize H3).conjTranspose * normalize G3) i j) = (1 : ℝ) / 3
  rw [normalized_cross_normSq, H3_G3_cross]
  norm_num

theorem A_cross_normSq (r s : Fin 3) (hrs : r ≠ s) (i j : Fin 2) :
    Complex.normSq (((A r).conjTranspose * A s) i j) = (1 : ℝ) / 2 := by
  fin_cases r <;> fin_cases s
  · exact (hrs rfl).elim
  · exact A01 i j
  · exact A02 i j
  · exact (cross_normSq_swap _ _ _ _).trans (A01 j i)
  · exact (hrs rfl).elim
  · exact A12 i j
  · exact (cross_normSq_swap _ _ _ _).trans (A02 j i)
  · exact (cross_normSq_swap _ _ _ _).trans (A12 j i)
  · exact (hrs rfl).elim

theorem B_cross_normSq (r s : Fin 3) (hrs : r ≠ s) (i j : Fin 3) :
    Complex.normSq (((B r).conjTranspose * B s) i j) = (1 : ℝ) / 3 := by
  fin_cases r <;> fin_cases s
  · exact (hrs rfl).elim
  · exact B01 i j
  · exact B02 i j
  · exact (cross_normSq_swap _ _ _ _).trans (B01 j i)
  · exact (hrs rfl).elim
  · exact B12 i j
  · exact (cross_normSq_swap _ _ _ _).trans (B02 j i)
  · exact (cross_normSq_swap _ _ _ _).trans (B12 j i)
  · exact (hrs rfl).elim

end ThreeSmall

/-- Constructive proof that at least three mutually unbiased bases exist in `ℂ⁶`. -/
theorem attainable_three : Attainable 3 :=
  ThreeTensor.attainable_three_of_small_matrices
    ThreeSmall.A ThreeSmall.B
    ThreeSmall.A_gram ThreeSmall.B_gram
    ThreeSmall.A_cross_normSq ThreeSmall.B_cross_normSq

/-! ## Flat vectors and dephased `[0, 1]^5` representation -/

/-- A vector in `ℂ⁶` whose entries all have squared modulus `1`. -/
def IsFlatVec (v : Coord → ℂ) : Prop :=
  ∀ k : Coord, Complex.normSq (v k) = 1

/-- A flat vector normalized so its zeroth coordinate is `1`. -/
def IsDephasedFlatVec (v : Coord → ℂ) : Prop :=
  IsFlatVec v ∧ v 0 = 1

/-- Every unit-modulus complex number equals `exp(2πi θ)` for some `θ ∈ [0, 1]`. -/
theorem exists_phase_Icc_of_normSq_eq_one (z : ℂ) (hz : Complex.normSq z = 1) :
    ∃ θ : ℝ, θ ∈ Set.Icc (0 : ℝ) 1 ∧ z = Complex.exp (2 * Real.pi * θ * Complex.I) := by
  have hnorm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, hz]
    nlinarith [norm_nonneg z]
  have hrep : Complex.exp (z.arg * Complex.I) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    simpa [hnorm] using this
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  by_cases harg : 0 ≤ z.arg
  · refine ⟨z.arg / (2 * Real.pi), ⟨div_nonneg harg h2pi_pos.le, ?_⟩, ?_⟩
    · rw [div_le_one h2pi_pos]
      linarith [Complex.arg_le_pi z, Real.pi_pos]
    · have hm : 2 * Real.pi * (z.arg / (2 * Real.pi)) = z.arg := by field_simp
      rw [show (2 * (Real.pi : ℂ) * ((z.arg / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
          (((2 * Real.pi * (z.arg / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        hm, hrep]
  · push Not at harg
    refine ⟨(z.arg + 2 * Real.pi) / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
    · apply div_nonneg _ h2pi_pos.le
      linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
    · rw [div_le_one h2pi_pos]
      linarith
    · have hm : 2 * Real.pi * ((z.arg + 2 * Real.pi) / (2 * Real.pi)) = z.arg + 2 * Real.pi := by
        field_simp
      rw [show (2 * (Real.pi : ℂ) * (((z.arg + 2 * Real.pi) / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
          (((2 * Real.pi * ((z.arg + 2 * Real.pi) / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) by
          push_cast; ring,
        hm]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hrep]

/-- Any `IsDephasedFlatVec` is realized by 5 phase parameters `φ ∈ [0, 1]^5`. -/
theorem exists_phases_of_dephased_flat {v : Coord → ℂ} (hv : IsDephasedFlatVec v) :
    ∃ φ : Fin 5 → ℝ,
      (∀ i : Fin 5, φ i ∈ Set.Icc (0 : ℝ) 1) ∧
      v 0 = 1 ∧
      (∀ i : Fin 5, v i.succ = Complex.exp (2 * Real.pi * φ i * Complex.I)) := by
  have h1 : ∀ i : Fin 5, ∃ θ : ℝ, θ ∈ Set.Icc (0 : ℝ) 1 ∧
      v i.succ = Complex.exp (2 * Real.pi * θ * Complex.I) :=
    fun i => exists_phase_Icc_of_normSq_eq_one (v i.succ) (hv.1 i.succ)
  choose φ hφ using h1
  exact ⟨φ, fun i => (hφ i).1, hv.2, fun i => (hφ i).2⟩

/-- Dephasing lemma: any vector `w ∈ ℂ⁶` unbiased to the standard basis `stdBasis`
is a unit scalar multiple of `(√6)⁻¹ • v` for an `IsDephasedFlatVec v`, preserving
both `H/√6`-unbiasedness and pairwise overlaps. -/
theorem dephased_flat_of_unbiased_std (w : Space)
    (hw : ∀ k : Coord, Complex.normSq (inner ℂ (stdBasis k) w) = (1 : ℝ) / 6) :
    ∃ (u : ℂ) (v : Coord → ℂ),
      Complex.normSq u = 1 ∧
      IsDephasedFlatVec v ∧
      w = (u * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹)) • WithLp.toLp 2 v := by
  have hwk : ∀ k : Coord, Complex.normSq (w k) = (1 : ℝ) / 6 := by
    intro k
    have h := hw k
    rwa [inner_stdBasis] at h
  let s6 : ℂ := ((Real.sqrt 6 : ℝ) : ℂ)
  have hs6_normSq : Complex.normSq s6 = 6 := by
    simp [s6, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  have hs6_ne : s6 ≠ 0 := by
    intro h
    simp [h] at hs6_normSq
  let u : ℂ := s6 * w 0
  have hu : Complex.normSq u = 1 := by
    simp [u, Complex.normSq_mul, hs6_normSq, hwk 0]
  have hu_ne : u ≠ 0 := by
    intro h
    simp [h] at hu
  let v : Coord → ℂ := fun k => (s6 * u⁻¹) * w k
  have hv_flat : IsFlatVec v := by
    intro k
    simp [v, Complex.normSq_mul, hs6_normSq, hu, hwk k]
  have hv0 : v 0 = 1 := by
    simp only [v]
    calc
      s6 * u⁻¹ * w 0 = (s6 * w 0) * u⁻¹ := by ring
      _ = u * u⁻¹ := rfl
      _ = 1 := mul_inv_cancel₀ hu_ne
  refine ⟨u, v, hu, ⟨hv_flat, hv0⟩, ?_⟩
  ext k
  change w k = (u * s6⁻¹) * v k
  simp only [v]
  calc
    w k = (u * s6⁻¹) * (s6 * u⁻¹ * w k) := by
          have : (u * s6⁻¹) * (s6 * u⁻¹) = (1 : ℂ) := by
            calc
              (u * s6⁻¹) * (s6 * u⁻¹) = (u * u⁻¹) * (s6⁻¹ * s6) := by ring
              _ = 1 * 1 := by rw [mul_inv_cancel₀ hu_ne, inv_mul_cancel₀ hs6_ne]
              _ = 1 := one_mul 1
          calc
            w k = 1 * w k := (one_mul _).symm
            _ = ((u * s6⁻¹) * (s6 * u⁻¹)) * w k := by rw [this]
            _ = (u * s6⁻¹) * (s6 * u⁻¹ * w k) := by ring

/-- Overlap conversion between normalized vectors `w = u * (√6)⁻¹ • v` and unnormalized
matrix columns `H_c` / flat vectors `v`. -/
theorem overlap_unnorm_of_dephased {u₁ u₂ : ℂ} (hu₁ : Complex.normSq u₁ = 1)
    (hu₂ : Complex.normSq u₂ = 1) (v₁ v₂ : Coord → ℂ) :
    Complex.normSq (inner ℂ
        ((u₁ * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹)) • WithLp.toLp 2 v₁)
        ((u₂ * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹)) • WithLp.toLp 2 v₂)) =
      ((1 : ℝ) / 36) * Complex.normSq (∑ r : Coord, star (v₁ r) * v₂ r) := by
  have hs6 : Complex.normSq (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = (1 : ℝ) / 6 := by
    rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hinner :
      inner ℂ
        ((u₁ * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹)) • WithLp.toLp 2 v₁)
        ((u₂ * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹)) • WithLp.toLp 2 v₂) =
      (star (u₁ * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹)) * (u₂ * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹))) *
        (∑ r : Coord, star (v₁ r) * v₂ r) := by
    simp only [PiLp.inner_apply, inner_smul_left, inner_smul_right, RCLike.inner_apply',
      starRingEnd_apply]
    ring
  rw [hinner, Complex.normSq_mul, Complex.normSq_mul]
  have hstar : Complex.normSq (star (u₁ * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹))) =
      Complex.normSq (u₁ * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹)) := by
    simp [Complex.normSq_conj]
  rw [hstar, Complex.normSq_mul, Complex.normSq_mul, hu₁, hu₂, hs6]
  ring

theorem overlap_col_unnorm_of_dephased (H : CMatrix) (c : Coord) {u : ℂ}
    (hu : Complex.normSq u = 1) (v : Coord → ℂ) :
    Complex.normSq (inner ℂ (colVec (scale H) c)
        ((u * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹)) • WithLp.toLp 2 v)) =
      ((1 : ℝ) / 36) * Complex.normSq (∑ r : Coord, star (H r c) * v r) := by
  have hcol : colVec (scale H) c =
      ((1 : ℂ) * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹)) • WithLp.toLp 2 (fun r => H r c) := by
    ext r
    simp [colVec, scale]
  rw [hcol]
  exact overlap_unnorm_of_dephased (by simp) hu (fun r => H r c) v

end

end MUBN6Full

#print axioms MUBN6Full.attainable_three
#print axioms MUBN6Full.attainable_iff
#print axioms MUBN6Full.rawMU_iff_pairMU
#print axioms MUBN6Full.exists_phase_Icc_of_normSq_eq_one
#print axioms MUBN6Full.dephased_flat_of_unbiased_std
#print axioms MUBN6Full.overlap_unnorm_of_dephased
#print axioms MUBN6Full.overlap_col_unnorm_of_dephased
