import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.InertLocalField
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLocalConstancy
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

theorem sum_castLE {M : Type} [AddCommMonoid M] {r n : ℕ} (h : r ≤ n) (f : Fin n → M)
    (hf : ∀ k : Fin n, r ≤ k.val → f k = 0) : ∑ k, f k = ∑ k : Fin r, f (Fin.castLE h k) := by
  have e : ∑ k : Fin r, f (Fin.castLE h k) =
      ∑ k ∈ Finset.univ.map ⟨Fin.castLE h, Fin.castLE_injective h⟩, f k := by
    rw [Finset.sum_map]; rfl
  rw [e]
  refine (Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => hf k ?_)).symm
  by_contra hlt
  exact hk (Finset.mem_map.2 ⟨⟨k.val, not_le.1 hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

theorem inv_row {K : Type} [Field K] {n : ℕ} (M N : Matrix (Fin n) (Fin n) K) (h : M * N = 1) (i : Fin n)
    (hi : ∀ j, M i j = if i = j then 1 else 0) (j : Fin n) : N i j = if i = j then 1 else 0 := by
  have e := congrFun (congrFun h i) j
  rw [Matrix.mul_apply] at e
  simp only [hi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at e
  rw [e, Matrix.one_apply]

theorem mul_eq_of_rows {K : Type} [Field K] {n r : ℕ} (N A A' : Matrix (Fin n) (Fin n) K)
    (hN : ∀ i k : Fin n, r ≤ k.val → N i k = 0) (hA : ∀ k j : Fin n, k.val < r → A k j = A' k j) :
    N * A = N * A' := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  by_cases hk : k.val < r
  · rw [hA k j hk]
  · rw [hN i k (by omega), zero_mul, zero_mul]

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

theorem cornerBlock_apply_of_lt {n r : ℕ} (a : Matrix (Fin r) (Fin r) Q.x.K) (i j : Fin n) (hi : i.val < r) (hj : j.val < r) :
    Q.ul n a i j = a ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp only [ul, Matrix.of_apply]; rw [dif_pos (And.intro hi hj)]

theorem cornerBlock_apply_of_not_lt {n r : ℕ} (a : Matrix (Fin r) (Fin r) Q.x.K) (i j : Fin n) (h : ¬ (i.val < r ∧ j.val < r)) :
    Q.ul n a i j = if i = j then 1 else 0 := by
  simp only [ul, Matrix.of_apply]; rw [dif_neg h]

theorem cornerBlock_mul {n r : ℕ} (hr : r ≤ n) (a g : Matrix (Fin r) (Fin r) Q.x.K) :
    Q.ul n (a * g) = Q.ul n a * Q.ul n g := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  by_cases hi : i.val < r
  · by_cases hj : j.val < r
    · rw [sum_castLE (M := Q.x.K) hr]
      · rw [cornerBlock_apply_of_lt Q _ i j hi hj, Matrix.mul_apply]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [cornerBlock_apply_of_lt Q a i _ hi k.2, cornerBlock_apply_of_lt Q g _ j k.2 hj]
        rfl
      · intro k hk
        simp only [ul, Matrix.of_apply]
        rw [dif_neg (by omega), if_neg (Fin.ne_of_val_ne (by omega)), zero_mul]
    · have e : ∀ k : Fin n, Q.ul n g k j = if k = j then 1 else 0 := fun k => by
        simp only [ul, Matrix.of_apply]; rw [dif_neg (by omega)]
      simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp only [ul, Matrix.of_apply]
      rw [dif_neg (by omega), dif_neg (by omega)]
  · have e : ∀ k : Fin n, Q.ul n a i k = if i = k then 1 else 0 := fun k => by
      simp only [ul, Matrix.of_apply]; rw [dif_neg (by omega)]
    simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [ul, Matrix.of_apply]
    rw [dif_neg (by omega), dif_neg (by omega)]

theorem cornerBlock_one {n r : ℕ} : Q.ul n (1 : Matrix (Fin r) (Fin r) Q.x.K) = 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [ul, Matrix.of_apply, Matrix.one_apply]
  split_ifs with h1 h2 h3 h3 <;> first | rfl | (exfalso; apply h2; exact Fin.ext (by simpa using congrArg Fin.val h3)) | (exfalso; apply h3; exact Fin.ext (by simpa using congrArg Fin.val h2))

theorem yU_mul_ul_sub_one {n r : ℕ} (bM : InertMiddleCoordinates n r → Q.y.K) (bF : OffBlockIndex n r → Q.x.K) (g : Matrix (Fin r) (Fin r) Q.x.K) :
    Q.yU n r bM bF * (Q.ul n g - 1) = Q.ul n g - 1 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  have e : ∀ k, Q.yU n r bM bF i k * (Q.ul n g - 1) k j = (if i = k then 1 else 0) * (Q.ul n g - 1) k j := by
    intro k
    by_cases hk : k.val < r ∧ j.val < r
    · by_cases hik : i = k
      · subst hik; simp [yU]
      · simp only [yU, Matrix.of_apply]
        rw [if_neg hik, if_neg hik, dif_neg (fun h => h.2.1 hk.1)]
    · have z : (Q.ul n g - 1) k j = 0 := by
        simp only [ul, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply]; rw [dif_neg hk, sub_self]
      rw [z, mul_zero, mul_zero]
  simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem D_col {n r : ℕ} (e c : Matrix (Fin r) (Fin r) Q.x.K) :
    ∀ i l : Fin n, r ≤ l.val → ((Q.ul n e - 1) * Q.ul n c) i l = 0 := by
  intro i l hl
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero ?_
  intro k _
  by_cases hk : k.val < r
  · have z : Q.ul n c k l = 0 := by
      simp only [ul, Matrix.of_apply]; rw [dif_neg (by omega), if_neg (Fin.ne_of_val_ne (by omega))]
    rw [z, mul_zero]
  · have z : (Q.ul n e - 1) i k = 0 := by
      simp only [ul, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply]; rw [dif_neg (by omega), sub_self]
    rw [z, zero_mul]

end ArtinGaloisProofs.SliceLocalConstancy
