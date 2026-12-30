import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.ClassFunctionDegree.MonomialMatrix
set_option autoImplicit false
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ClassFunctionDegree
open ArtinGalois.AW ArtinGalois.BalanceStatements

def enc (n : ℕ) : Option (Bool × Fin n) → Fin (2 * n + 1)
  | none => 0
  | some (false, i) => ⟨i.val + 1, by omega⟩
  | some (true, i) => ⟨2 * n - i.val, by omega⟩

def dec (n : ℕ) (a : Fin (2 * n + 1)) : Option (Bool × Fin n) :=
  if h : a.val = 0 then none
  else if h' : a.val ≤ n then some (false, ⟨a.val - 1, by omega⟩)
  else some (true, ⟨2 * n - a.val, by omega⟩)

def signedIndexEquiv (n : ℕ) : Option (Bool × Fin n) ≃ Fin (2 * n + 1) where
  toFun := enc n
  invFun := dec n
  left_inv u := by
    rcases u with _ | ⟨_ | _, i⟩
    · simp [enc, dec]
    · have h1 : i.val + 1 ≠ 0 := by omega
      have h2 : i.val + 1 ≤ n := by omega
      simp [enc, dec, h2]
    · have h1 : 2 * n - i.val ≠ 0 := by omega
      have h2 : ¬ (2 * n - i.val ≤ n) := by omega
      simp [enc, dec, h2]
      have := i.isLt
      refine ⟨h1, Fin.ext ?_⟩
      show 2 * n - (2 * n - i.val) = i.val
      omega
  right_inv a := by
    unfold dec
    split_ifs with h h'
    · ext; simp [enc, h]
    · ext; simp [enc]; omega
    · ext; simp [enc]; omega

@[simp] theorem signedIndexEquiv_apply (n : ℕ) (u : Option (Bool × Fin n)) : signedIndexEquiv n u = enc n u := rfl

def ReindexedSymplecticForm {n : ℕ} : Option (Bool × Fin n) → Option (Bool × Fin n) → ℂ
  | some (false, i), some (true, j) => if i = j then 1 else 0
  | some (true, i), some (false, j) => if i = j then -1 else 0
  | _, _ => 0

theorem formMatrix_signedIndex_apply (n : ℕ) (u v : Option (Bool × Fin n)) : DegenerateAlternatingMatrix n (enc n u) (enc n v) = ReindexedSymplecticForm u v := by
  rcases u with _ | ⟨_ | _, i⟩ <;> rcases v with _ | ⟨_ | _, j⟩ <;>
    simp only [DegenerateAlternatingMatrix, Matrix.of_apply, enc, ReindexedSymplecticForm, Fin.lt_def, Fin.val_zero, Fin.ext_iff] <;>
    split_ifs <;> first | rfl | (exfalso; omega) | (intro h; exfalso; omega) | (norm_num; omega) | norm_num

theorem transpose_monomialMatrix_mul_mul_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (s : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ)
    (a b : Fin N) : ((MonomialMatrix σ s).transpose * M * MonomialMatrix σ s) (σ a) (σ b) = s a * M a b * s b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [MonomialMatrix]
    · intro k _ hk; simp [MonomialMatrix, Matrix.transpose_apply, hk]
    · simp
  · intro l _ hl; simp [MonomialMatrix, hl]
  · simp

open Matrix in
theorem monomialMatrix_mulVec {N : ℕ} (σ : Equiv.Perm (Fin N)) (s v : Fin N → ℂ) (a : Fin N) :
    (MonomialMatrix σ s *ᵥ v) a = s a * v (σ a) := by
  simp only [Matrix.mulVec, dotProduct, MonomialMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ a)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

open Matrix in
theorem mem_grp_false (n : ℕ) (g : OddUnitaryGroup n) : g ∈ grp n False ↔
    (g.val.transpose * DegenerateAlternatingMatrix n * g.val = DegenerateAlternatingMatrix n ∧ g.val *ᵥ Pi.single 0 1 = Pi.single 0 1) := by
  rw [← Subgroup.mem_carrier]
  simp only [grp]
  rw [Set.mem_ofPred_eq, if_neg not_false]

section
variable (n : ℕ) (g : grp n False) (hg : g.val.val.IsDiag)
include hg

theorem symplectic_apply_zero_zero : g.val.val 0 0 = 1 := by
  have h := congrFun ((mem_grp_false n g.val).mp g.2).2 0
  rw [← hg.diagonal_diag, Matrix.mulVec_diagonal] at h
  simpa using h

theorem symplectic_diag_pair_mul (i : Fin n) :
    g.val.val (enc n (some (false, i))) (enc n (some (false, i))) *
      g.val.val (enc n (some (true, i))) (enc n (some (true, i))) = 1 := by
  have h := congrFun (congrFun ((mem_grp_false n g.val).mp g.2).1 (enc n (some (false, i))))
    (enc n (some (true, i)))
  rw [← hg.diagonal_diag, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    formMatrix_signedIndex_apply] at h
  simpa [ReindexedSymplecticForm] using h
end

end ArtinGaloisProofs.ClassFunctionDegree
