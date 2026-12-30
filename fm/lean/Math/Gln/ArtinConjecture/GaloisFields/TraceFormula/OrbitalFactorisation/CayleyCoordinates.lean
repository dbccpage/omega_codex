import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.Block
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Finset
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
variable {R : Type*} [CommRing R] {N : ℕ}

def UnitriangularOfEntries₂ (E : ∀ i j : Fin N, i < j → R) : Matrix (Fin N) (Fin N) R :=
  of fun i j => if i = j then 1 else if h : i < j then E i j h else 0

def SU (E : ∀ i j : Fin N, i < j → R) : Matrix (Fin N) (Fin N) R :=
  of fun i j => if h : i < j then E i j h else 0

theorem unitriangularOfEntries_eq_one_add_strictUpper (E : ∀ i j : Fin N, i < j → R) : UnitriangularOfEntries₂ E = 1 + SU E := by
  ext i j
  rw [Matrix.add_apply, Matrix.one_apply]
  simp only [UnitriangularOfEntries₂, SU, of_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg h, zero_add]

theorem SU_pow_apply_eq_zero (E : ∀ i j : Fin N, i < j → R) (m : ℕ) :
    ∀ i j : Fin N, j.val < i.val + m → (SU E ^ m) i j = 0 := by
  induction m with
  | zero =>
    intro i j h
    rw [pow_zero, one_apply_ne]
    intro e; subst e; omega
  | succ m ih =>
    intro i j h
    rw [pow_succ, mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l.val < i.val + m
    · rw [ih i l hl, zero_mul]
    · have : ¬ l < j := by intro h'; have : l.val < j.val := h'; omega
      simp only [SU, of_apply, dif_neg this, mul_zero]

theorem SU_pow_dim_eq_zero (E : ∀ i j : Fin N, i < j → R) : SU E ^ N = 0 := by
  ext i j
  rw [SU_pow_apply_eq_zero E N i j (by have := j.2; omega)]; rfl

theorem neg_strictUpper (E : ∀ i j : Fin N, i < j → R) : -SU E = SU (fun i j h => -E i j h) := by
  ext i j; rw [Matrix.neg_apply]; simp only [SU, of_apply]; split_ifs <;> simp

def NeumannSeriesInverse (E : ∀ i j : Fin N, i < j → R) : Matrix (Fin N) (Fin N) R :=
  ∑ m ∈ range N, SU (fun i j h => -E i j h) ^ m

theorem UT_mul_NS_eq_one (E : ∀ i j : Fin N, i < j → R) : UnitriangularOfEntries₂ E * NeumannSeriesInverse E = 1 := by
  have h := mul_neg_geom_sum (-SU E) N
  rw [sub_neg_eq_add, neg_pow, SU_pow_dim_eq_zero, mul_zero, sub_zero] at h
  rw [unitriangularOfEntries_eq_one_add_strictUpper, NeumannSeriesInverse, ← neg_strictUpper]; exact h

theorem inv_unitriangularOfEntries_eq_neumannSeriesInverse (E : ∀ i j : Fin N, i < j → R) : (UnitriangularOfEntries₂ E)⁻¹ = NeumannSeriesInverse E :=
  Matrix.inv_eq_right_inv (UT_mul_NS_eq_one E)

theorem NS_apply_of_gt (E : ∀ i j : Fin N, i < j → R) (i j : Fin N) (h : j.val < i.val) : NeumannSeriesInverse E i j = 0 := by
  rw [NeumannSeriesInverse, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun m _ => SU_pow_apply_eq_zero _ m i j (by omega)

theorem NS_apply_diag (E : ∀ i j : Fin N, i < j → R) (i : Fin N) : NeumannSeriesInverse E i i = 1 := by
  rw [NeumannSeriesInverse, Matrix.sum_apply, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    exact SU_pow_apply_eq_zero _ m i i (by omega)
  · intro h; exfalso; exact h (Finset.mem_range.mpr (by have := i.2; omega))

theorem NS_apply_superdiagonal (E : ∀ i j : Fin N, i < j → R) (i j : Fin N) (h : j.val = i.val + 1) :
    NeumannSeriesInverse E i j = -E i j (by rw [Fin.lt_def]; omega) := by
  rw [NeumannSeriesInverse, Matrix.sum_apply, Finset.sum_eq_single 1]
  · rw [pow_one]; simp only [SU, of_apply]; rw [dif_pos (by rw [Fin.lt_def]; omega)]
  · intro m _ hm
    by_cases h0 : m = 0
    · subst h0; rw [pow_zero, one_apply_ne]; intro e; subst e; omega
    · exact SU_pow_apply_eq_zero _ m i j (by omega)
  · intro h1; exfalso; exact h1 (Finset.mem_range.mpr (by have := j.2; omega))

def IsUpperUnitriangular (M : Matrix (Fin N) (Fin N) R) : Prop := (∀ i j : Fin N, j < i → M i j = 0) ∧ ∀ i, M i i = 1

theorem isUpperUnitriangular_UT (E : ∀ i j : Fin N, i < j → R) : IsUpperUnitriangular (UnitriangularOfEntries₂ E) := by
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · simp only [UnitriangularOfEntries₂, of_apply]
    rw [if_neg (fun e => by subst e; exact lt_irrefl _ h), dif_neg (fun h' => lt_asymm h h')]
  · simp [UnitriangularOfEntries₂]

theorem isUpperUnitriangular_NS (E : ∀ i j : Fin N, i < j → R) : IsUpperUnitriangular (NeumannSeriesInverse E) :=
  ⟨fun i j h => NS_apply_of_gt E i j h, NS_apply_diag E⟩

theorem mul_isUpperUnitriangular {A B : Matrix (Fin N) (Fin N) R} (hA : IsUpperUnitriangular A) (hB : IsUpperUnitriangular B) : IsUpperUnitriangular (A * B) := by
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · rw [mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l < i
    · rw [hA.1 i l hl, zero_mul]
    · rw [hB.1 l j (lt_of_lt_of_le h (not_lt.mp hl)), mul_zero]
  · rw [mul_apply, Finset.sum_eq_single i]
    · rw [hA.2, hB.2, one_mul]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [hA.1 i l h, zero_mul]
      · rw [hB.1 l i h, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem UT_entries_of_isUpperUnitriangular {M : Matrix (Fin N) (Fin N) R} (hM : IsUpperUnitriangular M) : UnitriangularOfEntries₂ (fun i j _ => M i j) = M := by
  ext i j
  simp only [UnitriangularOfEntries₂, of_apply]
  by_cases h : i = j
  · subst h; rw [if_pos rfl, hM.2]
  · rw [if_neg h]
    by_cases h' : i < j
    · rw [dif_pos h']
    · rw [dif_neg h', hM.1 i j (lt_of_le_of_ne (not_lt.mp h') (Ne.symm h))]

theorem mul_super {A B : Matrix (Fin N) (Fin N) R} (hA : IsUpperUnitriangular A) (hB : IsUpperUnitriangular B) (i j : Fin N) (h : j.val = i.val + 1) :
    (A * B) i j = A i j + B i j := by
  have hij : i ≠ j := by intro e; subst e; omega
  rw [mul_apply, Fintype.sum_eq_add i j hij]
  · rw [hA.2, hB.2, one_mul, mul_one, add_comm]
  · rintro l ⟨hi, hj⟩
    rcases lt_or_gt_of_ne hi with h1 | h1
    · rw [hA.1 i l h1, zero_mul]
    · have : j < l := by
        rw [Fin.lt_def]; have : i.val < l.val := h1; have : l.val ≠ j.val := fun e => hj (Fin.ext e); omega
      rw [hB.1 l j this, mul_zero]

theorem det_unitriangularOfEntries (E : ∀ i j : Fin N, i < j → R) : (UnitriangularOfEntries₂ E).det = 1 := by
  have h := congrArg Matrix.det (UT_mul_NS_eq_one E)
  rw [det_mul, det_one] at h
  have hu : (UnitriangularOfEntries₂ E).det = ∏ i, UnitriangularOfEntries₂ E i i := Matrix.det_of_isUpperTriangular (fun i j h => (isUpperUnitriangular_UT E).1 i j h)
  rw [hu]; exact Finset.prod_eq_one fun i _ => (isUpperUnitriangular_UT E).2 i

end ArtinGaloisProofs.LocalOrbitalIntegrals
