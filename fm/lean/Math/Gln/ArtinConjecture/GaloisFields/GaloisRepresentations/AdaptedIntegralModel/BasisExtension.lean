import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.CommonEigenvector
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section tri
variable {k : Type} [Field k]

def bl {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) : Matrix (Fin n) (Fin n) k := fun i j => M i.succ j.succ
def ext1 {n : ℕ} (M : Matrix (Fin n) (Fin n) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k := fun i j =>
  Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => M i' j') j) i

@[simp] theorem ext1_00 {n : ℕ} (M : Matrix (Fin n) (Fin n) k) : ext1 M 0 0 = 1 := rfl
@[simp] theorem ext1_0s {n : ℕ} (M : Matrix (Fin n) (Fin n) k) (j : Fin n) : ext1 M 0 j.succ = 0 := rfl
@[simp] theorem ext1_s0 {n : ℕ} (M : Matrix (Fin n) (Fin n) k) (i : Fin n) : ext1 M i.succ 0 = 0 := rfl
@[simp] theorem ext1_succ_succ {n : ℕ} (M : Matrix (Fin n) (Fin n) k) (i j : Fin n) : ext1 M i.succ j.succ = M i j := rfl

theorem ext1_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) k) : ext1 M * ext1 N = ext1 (M * N) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem ext1_one {n : ℕ} : ext1 (1 : Matrix (Fin n) (Fin n) k) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem lowerBlock_mul {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (hA : ∀ i : Fin n, A i.succ 0 = 0) :
    bl (A * B) = bl A * bl B := by
  ext i j
  simp [bl, Matrix.mul_apply, Fin.sum_univ_succ, hA]

theorem lowerBlock_one {n : ℕ} : bl (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) = 1 := by
  ext i j; simp [bl, Matrix.one_apply]

theorem conj_s0 {n : ℕ} (A B : Matrix (Fin n) (Fin n) k) {y : Matrix (Fin (n + 1)) (Fin (n + 1)) k}
    (hy : ∀ i : Fin n, y i.succ 0 = 0) (i : Fin n) : (ext1 A * y * ext1 B) i.succ 0 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, hy]

theorem conj_00 {n : ℕ} (A B : Matrix (Fin n) (Fin n) k) (y : Matrix (Fin (n + 1)) (Fin (n + 1)) k) :
    (ext1 A * y * ext1 B) 0 0 = y 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem ext1_mul_mul_ext1_succ_succ {n : ℕ} (A B : Matrix (Fin n) (Fin n) k) {y : Matrix (Fin (n + 1)) (Fin (n + 1)) k}
    (hy : ∀ i : Fin n, y i.succ 0 = 0) (i j : Fin n) : (ext1 A * y * ext1 B) i.succ j.succ = (A * bl y * B) i j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, hy, bl, Finset.sum_mul]

theorem exists_first {n : ℕ} (v : Fin (n + 1) → k) (hv : v ≠ 0) :
    ∃ Q : GL (Fin (n + 1)) k, ∀ i, Q.val i 0 = v i := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by by_contra! h; exact hv (funext h)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) k := fun i j =>
    Fin.cases (v i) (fun j' => if i = i₀.succAbove j' then 1 else 0) j
  have hli : LinearIndependent k M.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have e : ∀ i, g 0 * v i + ∑ j' : Fin n, (if i = i₀.succAbove j' then g j'.succ else 0) = 0 := fun i => by
      have := congrFun hg i
      simp only [Fin.sum_univ_succ, Matrix.col, Matrix.transpose_apply, Finset.sum_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simpa [M] using this
    have g0 : g 0 = 0 := by
      have := e i₀
      have hz : ∀ j' : Fin n, (if i₀ = i₀.succAbove j' then g j'.succ else 0) = 0 := fun j' =>
        if_neg (Fin.succAbove_ne i₀ j').symm
      simp only [hz, Finset.sum_const_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right hi₀
    intro j
    refine Fin.cases g0 (fun j' => ?_) j
    have := e (i₀.succAbove j')
    rw [g0, zero_mul, zero_add, Finset.sum_eq_single j'] at this
    · simpa using this
    · intro b _ hb
      rw [if_neg (fun h => hb (Fin.succAbove_right_injective h).symm)]
    · simp
  have hu : IsUnit M := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]; exact hli
  exact ⟨hu.unit, fun i => rfl⟩
end tri
end ArtinGaloisProofs.SchurConjugationElimination
