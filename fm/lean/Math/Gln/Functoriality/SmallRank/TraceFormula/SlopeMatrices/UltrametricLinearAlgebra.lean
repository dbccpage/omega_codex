import Mathlib
section
open Polynomial Matrix
noncomputable section
namespace UnitarySimilitudeShimura.UltrametricSlopeMatrices
section val
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

theorem no_eig {n : ℕ} (d : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (c : F)
    (hd : ∀ i j, i ≠ 0 → j ≠ 0 → v (d i j) < v c) (x : Fin (n + 1) → F) (h0 : x 0 = 0)
    (hx : ∀ i, i ≠ 0 → (d *ᵥ x) i = c * x i) : x = 0 := by
  by_contra hne
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => v (x j)) ⟨0, Finset.mem_univ _⟩
  have hxi : x i ≠ 0 := by
    intro h; apply hne; funext j
    have := hi j (Finset.mem_univ _)
    rw [h, map_zero] at this
    exact (map_eq_zero v).1 (le_antisymm this zero_le)
  have hi0 : i ≠ 0 := by rintro rfl; exact hxi h0
  have hvi : v (x i) ≠ 0 := (map_ne_zero v).2 hxi
  have hc : v c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (hd i i hi0 hi0))
  have key : v ((d *ᵥ x) i) < v c * v (x i) := by
    rw [mulVec, dotProduct]
    refine Valuation.map_sum_lt v (mul_ne_zero hc hvi) fun j _ => ?_
    by_cases hj : j = 0
    · subst hj; rw [h0, mul_zero, map_zero]; exact lt_of_le_of_ne zero_le (mul_ne_zero hc hvi).symm
    · rw [map_mul]
      calc v (d i j) * v (x j) ≤ v (d i j) * v (x i) := mul_le_mul' le_rfl (hi j (Finset.mem_univ _))
        _ < v c * v (x i) := mul_lt_mul_of_pos_right (hd i j hi0 hj) (lt_of_le_of_ne zero_le hvi.symm)
  rw [hx i hi0, map_mul] at key
  exact lt_irrefl _ key

theorem no_eig' {n : ℕ} (d : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (c : F)
    (hd : ∀ i j, i ≠ 0 → j ≠ 0 → v (d i j) < v c) (x : Fin (n + 1) → F) (h0 : x 0 = 0)
    (hx : ∀ j, j ≠ 0 → (x ᵥ* d) j = c * x j) : x = 0 :=
  no_eig v dᵀ c (fun i j hi hj => hd j i hj hi) x h0 fun i hi => by rw [← vecMul_transpose, transpose_transpose]; exact hx i hi

theorem det_ne {n : ℕ} (d : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (c : F)
    (hd : ∀ i j, i ≠ 0 → j ≠ 0 → v (d i j) < v c) :
    (scalar (Fin n) c - d.submatrix Fin.succ Fin.succ).det ≠ 0 := by
  intro h
  obtain ⟨y, hy0, hy⟩ := (exists_mulVec_eq_zero_iff).2 h
  have hx := no_eig v d c hd (Fin.cons 0 y) rfl fun i hi => by
    obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 hi
    have e := congrFun hy i'
    simp only [sub_mulVec, Pi.sub_apply, Pi.zero_apply, scalar_apply, sub_eq_zero] at e
    have e2 : (d.submatrix Fin.succ Fin.succ *ᵥ y) i' = c * y i' := by rw [← e]; simp [mulVec_diagonal]
    rw [mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ]
    simpa [mulVec, dotProduct] using e2
  apply hy0; funext j
  have := congrFun hx j.succ
  simpa using this
end val

section blk
variable {R : Type} [CommRing R]

theorem charmatrix_sub {n : ℕ} (d : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (charmatrix d).submatrix Fin.succ Fin.succ = charmatrix (d.submatrix Fin.succ Fin.succ) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [charmatrix_apply_eq]
  · rw [submatrix_apply, charmatrix_apply_ne _ _ _ (fun e => h (Fin.succ_injective _ e)),
      charmatrix_apply_ne _ _ _ h]; rfl

theorem charpoly_blk {n : ℕ} (d : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (h : ∀ i, i ≠ 0 → d i 0 = 0) :
    d.charpoly = (X - C (d 0 0)) * (d.submatrix Fin.succ Fin.succ).charpoly := by
  rw [charpoly, det_succ_column_zero, Fin.sum_univ_succ]
  have : ∀ i : Fin n, (-1 : R[X]) ^ (i.succ : ℕ) * charmatrix d i.succ 0 *
      ((charmatrix d).submatrix i.succ.succAbove Fin.succ).det = 0 := fun i => by
    rw [charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero i), h _ (Fin.succ_ne_zero i)]; simp
  rw [Finset.sum_eq_zero fun i _ => this i, add_zero, charmatrix_apply_eq, Fin.succAbove_zero,
    charmatrix_sub, charpoly]
  simp
end blk

section simple
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
theorem simple {n : ℕ} (d : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (h : ∀ i, i ≠ 0 → d i 0 = 0)
    (hd : ∀ i j, i ≠ 0 → j ≠ 0 → v (d i j) < v (d 0 0)) : ¬ (X - C (d 0 0)) ^ 2 ∣ d.charpoly := by
  rw [charpoly_blk d h, pow_two]
  intro hdv
  have h2 := (mul_dvd_mul_iff_left (X_sub_C_ne_zero (d 0 0))).1 hdv
  rw [dvd_iff_isRoot, IsRoot, eval_charpoly] at h2
  exact det_ne v d (d 0 0) hd h2
end simple
end UnitarySimilitudeShimura.UltrametricSlopeMatrices
end
end
section
open Polynomial Matrix
noncomputable section
namespace UnitarySimilitudeShimura.UltrametricSlopeMatrices
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)

def mI : Ideal v.integer where
  carrier := {x | v (x : L) < 1}
  add_mem' {a b} ha hb := lt_of_le_of_lt (v.map_add _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show v ((c : L) * x) < 1
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' c.2) hx

theorem coeff_lt {n : ℕ} (D : Matrix (Fin n) (Fin n) L) (hD : ∀ i j, v (D i j) < 1) (i : ℕ) (hi : i < n) :
    v (D.charpoly.coeff i) < 1 := by
  let D' : Matrix (Fin n) (Fin n) v.integer := fun a b => ⟨D a b, (hD a b).le⟩
  have hD' : D'.map v.integer.subtype = D := by ext a b; rfl
  have h1 := coeff_charpoly_mem_ideal_pow (I := mI v) (M := D') (fun a b => hD a b) i
  rw [Fintype.card_fin] at h1
  have h2 : D'.charpoly.coeff i ∈ mI v := Ideal.pow_le_self (by omega) h1
  rw [← hD', charpoly_map, coeff_map]
  exact h2

theorem coeffs {n : ℕ} (d : Matrix (Fin (n + 1)) (Fin (n + 1)) L) (h0 : ∀ i, i ≠ 0 → d i 0 = 0)
    (h1 : v (d 0 0) = 1) (hs : ∀ i j, i ≠ 0 → j ≠ 0 → v (d i j) < 1) :
    v (d.charpoly.coeff n) = 1 ∧ ∀ i < n, v (d.charpoly.coeff i) < 1 := by
  rw [charpoly_blk d h0]
  set g := (d.submatrix Fin.succ Fin.succ).charpoly with hgdef
  have hg : ∀ i < n, v (g.coeff i) < 1 :=
    coeff_lt v _ (fun a b => hs _ _ (Fin.succ_ne_zero a) (Fin.succ_ne_zero b))
  have hgm : g.Monic := charpoly_monic _
  have hgd : g.natDegree = n := by rw [hgdef, charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hc : ∀ i, (( X - C (d 0 0)) * g).coeff (i + 1) = g.coeff i - d 0 0 * g.coeff (i + 1) := by
    intro i; rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
  have hc0 : ((X - C (d 0 0)) * g).coeff 0 = - (d 0 0 * g.coeff 0) := by
    rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub]
  refine ⟨?_, fun i hi => ?_⟩
  · rcases n with _ | m
    · rw [hc0, Valuation.map_neg, map_mul, h1, one_mul]
      have : g.coeff 0 = 1 := by rw [← hgd]; exact hgm.coeff_natDegree
      rw [this, map_one]
    · rw [hc m, show g.coeff (m + 1) = 1 by rw [← hgd]; exact hgm.coeff_natDegree, mul_one,
        Valuation.map_sub_eq_of_lt_right _ (by rw [h1]; exact hg m (by omega)), h1]
  · rcases i with _ | j
    · rw [hc0, Valuation.map_neg, map_mul, h1, one_mul]; exact hg 0 hi
    · rw [hc j]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hg j (by omega)) ?_)
      rw [map_mul, h1, one_mul]; exact hg _ hi
end UnitarySimilitudeShimura.UltrametricSlopeMatrices
end
end
