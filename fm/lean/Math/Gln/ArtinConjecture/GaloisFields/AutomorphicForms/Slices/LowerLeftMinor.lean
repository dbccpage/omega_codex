import Mathlib.LinearAlgebra.Matrix.Block
set_option autoImplicit false
open Matrix
namespace ArtinGaloisProofs.SliceMinorEstimates
variable {R : Type*} [CommRing R] {N : ℕ}

theorem low_rows (r : ℕ) (X S X' s : Matrix (Fin N) (Fin N) R)
    (hX : ∀ i j : Fin N, N - r ≤ i.val → X i j = if i = j then 1 else 0)
    (hS : ∀ i j : Fin N, N - r ≤ i.val → S i j = if i.val = j.val + (N - r) then 1 else 0)
    (h : X * s = S * X') (i j : Fin N) (hi : N - r ≤ i.val) :
    s i j = X' ⟨i.val - (N - r), by omega⟩ j := by
  have e := congrFun (congrFun h i) j
  simp only [mul_apply, hX i _ hi, hS i _ hi, ite_mul, one_mul, zero_mul] at e
  rw [Finset.sum_ite_eq Finset.univ i (fun l => s l j), if_pos (Finset.mem_univ _)] at e
  rw [e, Finset.sum_eq_single (⟨i.val - (N - r), by omega⟩ : Fin N)]
  · rw [if_pos (by simp only; omega)]
  · intro b _ hb
    rw [if_neg]
    intro hb'
    apply hb
    ext
    simp only
    omega
  · simp

theorem low_rows' (r : ℕ) (X S X' s : Matrix (Fin N) (Fin N) R)
    (hX : ∀ i j : Fin N, N - r ≤ i.val → X i j = if i = j then 1 else 0)
    (hS : ∀ i j : Fin N, N - r ≤ i.val → S i j = if i.val = j.val + (N - r) then 1 else 0)
    (h : X * s = S * X') (i : ℕ) (hi : i < r) (hN : r ≤ N) (j : Fin N) :
    s ⟨N - r + i, by omega⟩ j = X' ⟨i, by omega⟩ j := by
  rw [low_rows r X S X' s hX hS h _ j (by simp only; omega)]
  congr 1
  ext
  simp only
  omega

theorem first_block (r : ℕ) (A U : Matrix (Fin N) (Fin N) R) (m j : Fin N) (hj : j.val < r)
    (hA : ∀ l : Fin N, r ≤ l.val → A m l = 0)
    (hU : ∀ l : Fin N, l.val < r → U l j = if l = j then 1 else 0) : (A * U) m j = A m j := by
  rw [mul_apply, Finset.sum_eq_single j]
  · rw [hU j hj, if_pos rfl, mul_one]
  · intro l _ hl
    by_cases h : l.val < r
    · rw [hU l h, if_neg hl, mul_zero]
    · rw [hA l (by omega), zero_mul]
  · simp

def sg (N r : ℕ) (i : ℕ) : ℕ := if i < r then i + (N - r) else if N - r ≤ i then i - (N - r) else i

theorem blockSwapIndex_val_lt {r : ℕ} (h : 2 * r ≤ N) (i : Fin N) : sg N r i.val < N := by
  unfold sg; split_ifs <;> omega

theorem blockSwapIndex_blockSwapIndex_val {r : ℕ} (h : 2 * r ≤ N) (i : Fin N) : sg N r (sg N r i.val) = i.val := by
  have := i.isLt
  unfold sg; split_ifs <;> omega

theorem perm_sq {r : ℕ} (h : 2 * r ≤ N) (M : Matrix (Fin N) (Fin N) R)
    (hM : ∀ i j : Fin N, M i j = if j.val = sg N r i.val then 1 else 0) : M * M = 1 := by
  ext i j
  rw [mul_apply, Finset.sum_eq_single (⟨sg N r i.val, blockSwapIndex_val_lt h i⟩ : Fin N)]
  · rw [hM, hM, if_pos rfl, one_mul, one_apply]
    simp only [blockSwapIndex_blockSwapIndex_val h i]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (fun e => hij (Fin.ext e.symm)), if_neg hij]
  · intro b _ hb
    rw [hM i b, if_neg (fun e => hb (Fin.ext e)), zero_mul]
  · simp

theorem isUnit_of_sq {M : Matrix (Fin N) (Fin N) R} (h : M * M = 1) : IsUnit M :=
  ⟨⟨M, M, h, h⟩, rfl⟩

theorem isUnit_unitri (U : Matrix (Fin N) (Fin N) R) (hd : ∀ i, U i i = 1) (hl : ∀ i j : Fin N, j < i → U i j = 0) :
    IsUnit U := by
  rw [isUnit_iff_isUnit_det, det_of_upperTriangular (fun i j hij => hl i j hij)]
  simp [hd]

def blk {r : ℕ} (a : Matrix (Fin r) (Fin r) R) : Matrix (Fin N) (Fin N) R :=
  of fun i j => if h : i.val < r ∧ j.val < r then a ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0

theorem sum_low {r : ℕ} (hr : r ≤ N) (f : Fin N → R) (hf : ∀ l : Fin N, r ≤ l.val → f l = 0) :
    ∑ l, f l = ∑ l : Fin r, f (Fin.castLE hr l) := by
  have e : ∑ l : Fin r, f (Fin.castLE hr l) = ∑ l ∈ Finset.univ.map (Fin.castLEEmb hr), f l := by
    rw [Finset.sum_map]; rfl
  rw [e]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro l _ hl
  apply hf
  by_contra hc
  apply hl
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨⟨l.val, by omega⟩, Fin.ext rfl⟩

theorem blk_mul {r : ℕ} (hr : r ≤ N) (a b : Matrix (Fin r) (Fin r) R) :
    (blk a : Matrix (Fin N) (Fin N) R) * blk b = blk (a * b) := by
  ext i j
  by_cases hi : i.val < r
  · by_cases hj : j.val < r
    · rw [mul_apply, sum_low hr]
      · simp only [blk, of_apply, mul_apply, dif_pos (And.intro hi hj)]
        apply Finset.sum_congr rfl
        intro l _
        simp only [Fin.val_castLE, dif_pos (And.intro hi l.isLt), dif_pos (And.intro l.isLt hj)]
      · intro l hl
        simp [blk, of_apply, show ¬ l.val < r by omega, hi]
        intro e; subst e; omega
    · simp only [mul_apply, blk, of_apply]
      rw [dif_neg (by omega : ¬ (i.val < r ∧ j.val < r)), if_neg (fun (e : i = j) => hj (e ▸ hi))]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : l.val < r
      · have h1 : ¬ (l.val < r ∧ j.val < r) := by omega
        have h2 : l ≠ j := fun e => hj (e ▸ hl)
        simp [h1, h2]
      · have h1 : ¬ (i.val < r ∧ l.val < r) := by omega
        have h2 : i ≠ l := fun e => hl (e ▸ hi)
        simp [h1, h2]
  · rw [mul_apply, Finset.sum_eq_single i]
    · simp only [blk, of_apply, dif_neg (show ¬ (i.val < r ∧ i.val < r) by omega),
        dif_neg (show ¬ (i.val < r ∧ j.val < r) by omega)]
      simp
    · intro l _ hl
      simp only [blk, of_apply, dif_neg (show ¬ (i.val < r ∧ l.val < r) by omega), if_neg (Ne.symm hl), zero_mul]
    · simp

theorem blk_one {r : ℕ} : (blk (1 : Matrix (Fin r) (Fin r) R) : Matrix (Fin N) (Fin N) R) = 1 := by
  ext i j
  simp only [blk, of_apply, one_apply]
  by_cases h : i.val < r ∧ j.val < r
  · rw [dif_pos h]
    by_cases e : i = j
    · subst e; simp
    · rw [if_neg e, if_neg (fun e' => e (Fin.ext (by simpa using congrArg Fin.val e')))]
  · rw [dif_neg h]

theorem isUnit_blk {r : ℕ} (hr : r ≤ N) (a : Matrix (Fin r) (Fin r) R) (ha : IsUnit a) :
    IsUnit (blk a : Matrix (Fin N) (Fin N) R) := by
  obtain ⟨u, rfl⟩ := ha
  refine ⟨⟨blk u.val, blk u.inv, ?_, ?_⟩, rfl⟩
  · rw [blk_mul hr, u.val_inv, blk_one]
  · rw [blk_mul hr, u.inv_val, blk_one]

end ArtinGaloisProofs.SliceMinorEstimates
