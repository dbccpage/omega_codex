import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AuxiliaryOperators.BlockDeterminant
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MonoidActionMultiplicative₂
open ArtinGaloisProofs.AuxiliaryPlaceOperator

section blk2
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {N : ℕ} (k0 : ℕ)

def bL (g : Matrix (Fin N) (Fin N) L) : Matrix {i : Fin N // k0 ≤ i.val} {l : Fin N // ¬ k0 ≤ l.val} L :=
  fun i l => g i l

def bU (g : Matrix (Fin N) (Fin N) L) : Matrix {l : Fin N // ¬ k0 ≤ l.val} {i : Fin N // k0 ≤ i.val} L :=
  fun l j => g l j

def bT (g : Matrix (Fin N) (Fin N) L) : Matrix {l : Fin N // ¬ k0 ≤ l.val} {l : Fin N // ¬ k0 ≤ l.val} L :=
  fun l l' => g l l'

theorem bS_mul_eq_add_bL_mul_bU (g h : Matrix (Fin N) (Fin N) L) : bS k0 (g * h) = bS k0 g * bS k0 h + bL k0 g * bU k0 h := by
  ext i j
  rw [bS_mul_apply_eq_add_sum, Matrix.add_apply]
  rfl

theorem bL_mul_eq_add_bL_mul_bT (g h : Matrix (Fin N) (Fin N) L) : bL k0 (g * h) = bS k0 g * bL k0 h + bL k0 g * bT k0 h := by
  ext i j
  simp only [bL, bS, bT, Matrix.mul_apply, Matrix.add_apply]
  exact (Fintype.sum_subtype_add_sum_subtype (fun l : Fin N => k0 ≤ l.val) (fun l => g i l * h l j)).symm

theorem bS_mul_diagonal (g : Matrix (Fin N) (Fin N) L) (d : Fin N → L) :
    bS k0 (g * Matrix.diagonal d) = bS k0 g * Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => d i) := by
  ext i j; simp only [bS, Matrix.mul_diagonal]

theorem bL_mul_diagonal (g : Matrix (Fin N) (Fin N) L) (d : Fin N → L) :
    bL k0 (g * Matrix.diagonal d) = bL k0 g * Matrix.diagonal (fun l : {l : Fin N // ¬ k0 ≤ l.val} => d l) := by
  ext i j; simp only [bL, Matrix.mul_diagonal]

theorem valuation_integral_mul_small_lt_one {α β γ : Type} [Fintype β] (A : Matrix α β L) (A' : Matrix β γ L) (hA : ∀ i j, v (A i j) ≤ 1)
    (hA' : ∀ i j, v (A' i j) < 1) (i : α) (j : γ) : v ((A * A') i j) < 1 := by
  rw [Matrix.mul_apply]
  exact Valuation.map_sum_lt _ one_ne_zero fun l _ => v_mul_lt' v (hA _ _) (hA' _ _)

theorem valuation_small_mul_integral_lt_one {α β γ : Type} [Fintype β] (A : Matrix α β L) (A' : Matrix β γ L) (hA : ∀ i j, v (A i j) < 1)
    (hA' : ∀ i j, v (A' i j) ≤ 1) (i : α) (j : γ) : v ((A * A') i j) < 1 := by
  rw [Matrix.mul_apply]
  exact Valuation.map_sum_lt _ one_ne_zero fun l _ => v_mul_lt v (hA _ _) (hA' _ _)

theorem rmul_int {α β γ : Type} [Fintype β] (A : Matrix α β L) (A' : Matrix β γ L) (hA : ∀ i j, v (A i j) ≤ 1)
    (hA' : ∀ i j, v (A' i j) ≤ 1) (i : α) (j : γ) : v ((A * A') i j) ≤ 1 := by
  rw [Matrix.mul_apply]
  exact Valuation.map_sum_le _ fun l _ => v_mul_le1 v (hA _ _) (hA' _ _)

def dd (ϖ : L) (k : ℕ) (l : Fin N) : L := if l.val < k then ϖ else 1

theorem diagonal_pattern_entry_ne_zero (ϖ : L) (hϖ0 : ϖ ≠ 0) (k : ℕ) (l : Fin N) : dd ϖ k l ≠ 0 := by
  unfold dd; split_ifs; exacts [hϖ0, one_ne_zero]

theorem valuation_diagonal_pattern_entry_le_one (ϖ : L) (hϖ : v ϖ ≤ 1) (k : ℕ) (l : Fin N) : v (dd ϖ k l) ≤ 1 := by
  unfold dd; split_ifs; exacts [hϖ, by simp]

theorem ratio (ϖ : L) (hϖ : v ϖ ≤ 1) (hϖ0 : ϖ ≠ 0) (k : ℕ) (i l : Fin N) (hi : k0 ≤ i.val) (hl : ¬ k0 ≤ l.val) :
    v ((dd ϖ k i)⁻¹ * dd ϖ k l) ≤ 1 := by
  unfold dd
  by_cases hik : i.val < k
  · rw [if_pos hik, if_pos (by omega), inv_mul_cancel₀ hϖ0, map_one]
  · rw [if_neg hik, inv_one, one_mul]; split_ifs; exacts [hϖ, by simp]

theorem valuation_conj_lower_left_block_lt_one (ϖ : L) (hϖ : v ϖ ≤ 1) (hϖ0 : ϖ ≠ 0) (k : ℕ)
    (X : Matrix {i : Fin N // k0 ≤ i.val} {l : Fin N // ¬ k0 ≤ l.val} L) (hX : ∀ i l, v (X i l) < 1) (i l) :
    v ((Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => (dd ϖ k i.1)⁻¹) * X *
      Matrix.diagonal (fun l : {l : Fin N // ¬ k0 ≤ l.val} => dd ϖ k l.1)) i l) < 1 := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have e : (dd ϖ k i.1)⁻¹ * X i l * dd ϖ k l.1 = X i l * ((dd ϖ k i.1)⁻¹ * dd ϖ k l.1) := by ring
  rw [e]
  exact v_mul_lt v (hX i l) (ratio v k0 ϖ hϖ hϖ0 k i.1 l.1 i.2 l.2)

theorem diag_inv {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → L) (hf : ∀ i, f i ≠ 0) :
    Matrix.diagonal f * Matrix.diagonal (fun i => (f i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; exact mul_inv_cancel₀ (hf i)

end blk2
end ArtinGaloisProofs.MonoidActionMultiplicative₂
