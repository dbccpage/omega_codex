import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open Polynomial Matrix Filter Topology
open ArtinGalois.HankelTransformContinuation (pmul hankelDet SubExp)
noncomputable section
namespace ArtinGaloisProofs.HadamardHankelDeterminants

def mat (n : ℕ) (F : ℕ → ℂ) (j : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => F (j + a + b)
def col (n : ℕ) (F : ℕ → ℂ) (j : ℕ) : Fin n → ℂ := fun a => F (j + a + n)
def sol (n : ℕ) (F : ℕ → ℂ) (j : ℕ) : Fin n → ℂ := -((mat n F j)⁻¹ *ᵥ col n F j)

theorem det_mat (n : ℕ) (F : ℕ → ℂ) (j : ℕ) : (mat n F j).det = hankelDet n F j := rfl

theorem sol_spec {n : ℕ} {F : ℕ → ℂ} {j : ℕ} (h : hankelDet n F j ≠ 0) :
    mat n F j *ᵥ sol n F j + col n F j = 0 := by
  have hu : IsUnit (mat n F j).det := by rw [det_mat]; exact isUnit_iff_ne_zero.2 h
  rw [sol, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, neg_add_cancel]

theorem det_smul_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    adjugate A *ᵥ (A *ᵥ x) = A.det • x := by
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]

theorem rot (n : ℕ) (F : ℕ → ℂ) (j : ℕ) :
    (adjugate (mat (n + 1) F j) *ᵥ col (n + 1) F j) 0 = (-1) ^ n * hankelDet (n + 1) F (j + 1) := by
  rw [← cramer_eq_adjugate_mulVec, cramer_apply]
  have : (mat (n + 1) F j).updateCol 0 (col (n + 1) F j) =
      (mat (n + 1) F (j + 1)).submatrix id (finRotate (n + 1)).symm := by
    ext a b
    cases b using Fin.cases with
    | zero =>
      have e : (finRotate (n + 1)).symm 0 = Fin.last n := by rw [Equiv.symm_apply_eq]; simp
      simp [mat, col, e]; ring_nf
    | succ k =>
      have e : (finRotate (n + 1)).symm k.succ = k.castSucc := by
        rw [Equiv.symm_apply_eq]; simp
      simp [mat, e, Fin.succ_ne_zero]; ring_nf
  rw [this, det_permute', det_mat]
  simp [sign_finRotate]

theorem next_det (n : ℕ) (F : ℕ → ℂ) (j : ℕ) (h : hankelDet (n + 1) F j ≠ 0) :
    hankelDet (n + 1) F j * sol (n + 1) F j 0 = -((-1) ^ n * hankelDet (n + 1) F (j + 1)) := by
  have e := congrArg (fun v => (adjugate (mat (n + 1) F j) *ᵥ v) 0) (sol_spec h)
  simp only [mulVec_add, mulVec_zero, Pi.add_apply, Pi.zero_apply, det_smul_eq, rot, Pi.smul_apply, smul_eq_mul] at e
  rw [det_mat] at e
  exact eq_neg_of_add_eq_zero_left e

theorem big (n : ℕ) (F : ℕ → ℂ) (j : ℕ) (c : Fin (n + 1) → ℂ) (g : ℂ) (r : Fin (n + 2))
    (h : ∀ a : Fin (n + 2), (∑ k : Fin (n + 1), F (j + a + k) * c k) + F (j + a + (n + 1)) = if a = r then g else 0) :
    hankelDet (n + 2) F j = adjugate (mat (n + 2) F j) (Fin.last (n + 1)) r * g := by
  have e : mat (n + 2) F j *ᵥ Fin.snoc c (1 : ℂ) = Pi.single r g := by
    ext a
    rw [Pi.single_apply, ← h a, mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp [mat]
  have e2 := congrArg (fun v => (adjugate (mat (n + 2) F j) *ᵥ v) (Fin.last (n + 1))) e
  simp only [det_smul_eq, Pi.smul_apply, Fin.snoc_last, smul_eq_mul, mul_one] at e2
  rw [det_mat] at e2
  rw [e2]; simp [mulVec_single]

theorem adj_top (n : ℕ) (F : ℕ → ℂ) (j : ℕ) :
    adjugate (mat (n + 2) F j) (Fin.last (n + 1)) 0 = (-1) ^ (n + 1) * hankelDet (n + 1) F (j + 1) := by
  rw [adjugate_fin_succ_eq_det_submatrix, ← det_mat]
  congr 2
  · simp
  · ext a b; simp [mat]; ring_nf

theorem adj_corner (n : ℕ) (F : ℕ → ℂ) (j : ℕ) :
    adjugate (mat (n + 2) F j) (Fin.last (n + 1)) (Fin.last (n + 1)) = hankelDet (n + 1) F j := by
  rw [adjugate_fin_succ_eq_det_submatrix, ← det_mat]
  have : ((-1 : ℂ)) ^ ((Fin.last (n + 1) : ℕ) + (Fin.last (n + 1) : ℕ)) = 1 := Even.neg_one_pow ⟨_, rfl⟩
  rw [this, one_mul]
  congr 1
  ext a b; simp [mat]

theorem adj_first (n : ℕ) (F : ℕ → ℂ) (j : ℕ) :
    adjugate (mat (n + 1) F j) 0 0 = hankelDet n F (j + 2) := by
  rw [adjugate_fin_succ_eq_det_submatrix, ← det_mat]
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul]
  congr 1
  ext a b; simp [mat]; ring_nf

theorem jacobi (n : ℕ) (F : ℕ → ℂ) (j : ℕ) (h : hankelDet (n + 1) F (j + 1) ≠ 0) :
    hankelDet (n + 1) F j * hankelDet (n + 1) F (j + 2) - hankelDet (n + 1) F (j + 1) ^ 2
      = hankelDet (n + 2) F j * hankelDet n F (j + 2) := by
  set c := sol (n + 1) F (j + 1) with hc
  set g := (∑ k : Fin (n + 1), F (j + k) * c k) + F (j + (n + 1)) with hg
  have row : ∀ a : Fin (n + 1), (∑ k : Fin (n + 1), F (j + 1 + a + k) * c k) + F (j + 1 + a + (n + 1)) = 0 :=
    fun a => congrFun (sol_spec h) a
  have rows : ∀ a : Fin (n + 2), (∑ k : Fin (n + 1), F (j + a + k) * c k) + F (j + a + (n + 1)) = if a = 0 then g else 0 := by
    intro a
    cases a using Fin.cases with
    | zero => simp [hg]
    | succ k =>
      simp only [Fin.succ_ne_zero, if_false, Fin.val_succ]
      rw [← row k]; simp only [show j + ((k : ℕ) + 1) = j + 1 + k by omega]
  have h1 := big n F j c g 0 rows
  rw [adj_top] at h1
  have e : mat (n + 1) F j *ᵥ c + col (n + 1) F j = Pi.single 0 g := by
    ext a
    have := rows a.castSucc
    simpa [mulVec, dotProduct, mat, col, Pi.single_apply, Fin.castSucc_eq_zero_iff] using this
  have e2 := congrArg (fun v => (adjugate (mat (n + 1) F j) *ᵥ v) 0) e
  simp only [mulVec_add, Pi.add_apply, det_smul_eq, rot, Pi.smul_apply, smul_eq_mul, mulVec_single] at e2
  simp [adj_first, det_mat] at e2
  have h3 := next_det n F (j + 1) h
  have s : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, Even.neg_one_pow]; simp
  rw [h1, pow_succ (-1 : ℂ) n]
  linear_combination (-((-1 : ℂ) ^ n) * hankelDet (n + 1) F (j + 1)) * e2
    + ((-1 : ℂ) ^ n * hankelDet (n + 1) F j) * h3
    - (hankelDet (n + 1) F j * hankelDet (n + 1) F (j + 2) - hankelDet (n + 1) F (j + 1) ^ 2) * s

theorem sol_diff (n : ℕ) (F : ℕ → ℂ) (j : ℕ) (h : hankelDet (n + 1) F j ≠ 0) (h' : hankelDet (n + 1) F (j + 1) ≠ 0)
    (k : Fin (n + 1)) :
    hankelDet (n + 1) F j * hankelDet (n + 1) F (j + 1) * (sol (n + 1) F j k - sol (n + 1) F (j + 1) k)
      = hankelDet (n + 2) F j * adjugate (mat (n + 1) F (j + 1)) k (Fin.last n) := by
  set c := sol (n + 1) F j with hc
  set g := (∑ k : Fin (n + 1), F (j + (n + 1) + k) * c k) + F (j + (n + 1) + (n + 1)) with hg
  have rows : ∀ a : Fin (n + 2), (∑ k : Fin (n + 1), F (j + a + k) * c k) + F (j + a + (n + 1))
      = if a = Fin.last (n + 1) then g else 0 := by
    intro a
    cases a using Fin.lastCases with
    | last => simp [hg]
    | cast m =>
      rw [if_neg (Fin.castSucc_lt_last m).ne]
      exact congrFun (sol_spec h) m
  have h1 := big n F j c g _ rows
  rw [adj_corner] at h1
  have e : mat (n + 1) F (j + 1) *ᵥ (c - sol (n + 1) F (j + 1)) = Pi.single (Fin.last n) g := by
    rw [mulVec_sub, eq_neg_of_add_eq_zero_left (sol_spec h'), sub_neg_eq_add]
    ext a
    have := rows a.succ
    simp only [Fin.val_succ, ← Fin.succ_last, Fin.succ_inj, show j + ((a : ℕ) + 1) = j + 1 + a by omega] at this
    simpa [mulVec, dotProduct, mat, col, Pi.single_apply] using this
  have e2 := congrArg (fun v => (adjugate (mat (n + 1) F (j + 1)) *ᵥ v) k) e
  simp only [det_smul_eq, det_mat, Pi.smul_apply, smul_eq_mul, mulVec_single] at e2
  simp at e2
  rw [h1]
  linear_combination hankelDet (n + 1) F j * e2

end ArtinGaloisProofs.HadamardHankelDeterminants
