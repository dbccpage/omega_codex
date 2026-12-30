import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegral.CornerMultiplication
set_option autoImplicit false
open MeasureTheory Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MirabolicCoordinates
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} {Q : QL G}

def top {n r : ℕ} (hr : r ≤ n - r) (i j : Fin n) (hi : i.val < r) (hj : ¬ j.val < r) : OffBlockIndex n r :=
  ⟨(i, j), by
    refine ⟨?_, hj, ?_, ?_⟩
    · show i.val < j.val
      omega
    · show ¬ n - r ≤ i.val
      omega
    · show ¬ (r ≤ i.val ∧ j.val < n - r)
      omega⟩

theorem yU_apply_eq_one_apply_of_lt {n r : ℕ} (bM : InertMiddleCoordinates n r → Q.y.K) (bF : OffBlockIndex n r → Q.x.K) (i j : Fin n) (hj : j.val < r) :
    Q.yU n r bM bF i j = (1 : Matrix (Fin n) (Fin n) Q.x.K) i j := by
  unfold QL.yU
  rw [Matrix.of_apply]
  by_cases e : i = j
  · rw [if_pos e, e, Matrix.one_apply_eq]
  · rw [if_neg e, dif_neg (fun h => h.2.1 hj), Matrix.one_apply_ne e]

theorem yU_apply_eq_top_of_lt_of_not_lt {n r : ℕ} (hr : r ≤ n - r) (bM : InertMiddleCoordinates n r → Q.y.K) (bF : OffBlockIndex n r → Q.x.K) (i j : Fin n)
    (hi : i.val < r) (hj : ¬ j.val < r) : Q.yU n r bM bF i j = bF (top hr i j hi hj) := by
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  unfold QL.yU
  rw [Matrix.of_apply, if_neg hij, dif_pos ⟨(top hr i j hi hj).2.1, hj, by omega⟩, dif_neg (by omega)]
  rfl

theorem yU_apply_eq_zero_of_lt {n r : ℕ} (bM : InertMiddleCoordinates n r → Q.y.K) (bF : OffBlockIndex n r → Q.x.K) (i j : Fin n) (hij : j.val < i.val) :
    Q.yU n r bM bF i j = 0 := by
  unfold QL.yU
  rw [Matrix.of_apply, if_neg (fun e => by rw [e] at hij; omega), dif_neg (fun h => by
    have := h.1; rw [Fin.lt_def] at this; omega)]

theorem Tm_apply_eq_sum_of_lt {n r : ℕ} (hr : r ≤ n - r) (p : Matrix (Fin r) (Fin r) Q.x.K) (b : OffBlockIndex n r → Q.x.K) (t : OffBlockIndex n r)
    (h : t.1.1.val < r) : Tm hr p b t = ∑ l : Fin r, p ⟨t.1.1.val, h⟩ l * b (idx hr l t) := dif_pos h

theorem yU_Tm_apply_of_not_lt {n r : ℕ} (hr : r ≤ n - r) (p : Matrix (Fin r) (Fin r) Q.x.K) (bM : InertMiddleCoordinates n r → Q.y.K)
    (bF : OffBlockIndex n r → Q.x.K) (i j : Fin n) (hi : ¬ i.val < r) :
    Q.yU n r bM (Tm hr p bF) i j = Q.yU n r bM bF i j := by
  unfold QL.yU
  simp only [Matrix.of_apply]
  split_ifs
  all_goals first | rfl | exact dif_neg hi

theorem ul_mul_yU_eq_yU_Tm_mul_ul {n r : ℕ} (hr : r ≤ n - r) (p : Matrix (Fin r) (Fin r) Q.x.K) (bM : InertMiddleCoordinates n r → Q.y.K)
    (bF : OffBlockIndex n r → Q.x.K) : Q.ul n p * Q.yU n r bM bF = Q.yU n r bM (Tm hr p bF) * Q.ul n p := by
  have hrn : r ≤ n := hr.trans (Nat.sub_le n r)
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hi : i.val < r
  · by_cases hj : j.val < r
    · rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
      · rw [yU_apply_eq_one_apply_of_lt _ _ j j hj, yU_apply_eq_one_apply_of_lt _ _ i i hi, Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, one_mul]
      · intro l _ hl
        by_cases hl' : l.val < r
        · rw [yU_apply_eq_one_apply_of_lt _ _ i l hl', Matrix.one_apply_ne (Ne.symm hl), zero_mul]
        · rw [cornerBlock_apply_outside p l j (fun hh => hl' hh.1), Matrix.one_apply_ne (fun e => hl' (by rw [e]; exact hj)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro l _ hl
        by_cases hl' : l.val < r
        · rw [yU_apply_eq_one_apply_of_lt _ _ l j hj, Matrix.one_apply_ne hl, mul_zero]
        · rw [yU_apply_eq_zero_of_lt _ _ l j (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hcol : ∀ l : Fin n, Q.ul n p l j = (1 : Matrix (Fin n) (Fin n) Q.x.K) l j :=
        fun l => cornerBlock_apply_outside p l j (fun hh => hj hh.2)
      simp only [hcol]
      have hR : (∑ l : Fin n, Q.yU n r bM (Tm hr p bF) i l * (1 : Matrix (Fin n) (Fin n) Q.x.K) l j) =
          Q.yU n r bM (Tm hr p bF) i j := by
        rw [← Matrix.mul_apply, Matrix.mul_one]
      rw [hR, yU_apply_eq_top_of_lt_of_not_lt hr _ _ i j hi hj, Tm_apply_eq_sum_of_lt hr p bF _ hi]
      rw [sum_castLE (Q := Q) hrn]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [cornerBlock_apply_inside p i _ hi l.isLt, yU_apply_eq_top_of_lt_of_not_lt hr _ _ _ j (show (Fin.castLE hrn l).val < r from l.isLt) hj]
        rfl
      · intro l hl
        have hne : i ≠ l := fun e => by rw [e] at hi; omega
        rw [cornerBlock_apply_outside p i l (fun hh => by omega), Matrix.one_apply_ne hne, zero_mul]
  · have hrow : ∀ l : Fin n, Q.ul n p i l = (1 : Matrix (Fin n) (Fin n) Q.x.K) i l :=
      fun l => cornerBlock_apply_outside p i l (fun hh => hi hh.1)
    simp only [hrow]
    have hL : (∑ l : Fin n, (1 : Matrix (Fin n) (Fin n) Q.x.K) i l * Q.yU n r bM bF l j) = Q.yU n r bM bF i j := by
      rw [← Matrix.mul_apply, Matrix.one_mul]
    rw [hL]
    have hterm : ∀ l : Fin n, Q.yU n r bM (Tm hr p bF) i l * Q.ul n p l j =
        Q.yU n r bM (Tm hr p bF) i l * (1 : Matrix (Fin n) (Fin n) Q.x.K) l j := by
      intro l
      by_cases hl : l.val < r
      · rw [yU_apply_eq_zero_of_lt _ _ i l (by omega), zero_mul, zero_mul]
      · rw [cornerBlock_apply_outside p l j (fun hh => hl hh.1)]
    simp only [hterm]
    have hR : (∑ l : Fin n, Q.yU n r bM (Tm hr p bF) i l * (1 : Matrix (Fin n) (Fin n) Q.x.K) l j) =
        Q.yU n r bM (Tm hr p bF) i j := by
      rw [← Matrix.mul_apply, Matrix.mul_one]
    rw [hR, yU_Tm_apply_of_not_lt hr p bM bF i j hi]

theorem psi_T {n r' : ℕ} (hr : r' + 1 ≤ n - (r' + 1)) (p : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K)
    (hlast : ∀ j, p (Fin.last r') j = if j = Fin.last r' then 1 else 0) (bM : InertMiddleCoordinates n (r' + 1) → Q.y.K)
    (bF : OffBlockIndex n (r' + 1) → Q.x.K) :
    Q.inertSuperdiagonalCharacter (Q.yU n (r' + 1) bM (Tm hr p bF)) = Q.inertSuperdiagonalCharacter (Q.yU n (r' + 1) bM bF) := by
  have entry : ∀ i j : Fin n, i.val + 1 = j.val →
      Q.yU n (r' + 1) bM (Tm hr p bF) i j = Q.yU n (r' + 1) bM bF i j := by
    intro i j hij
    by_cases hi : i.val < r' + 1
    · by_cases hj : j.val < r' + 1
      · rw [yU_apply_eq_one_apply_of_lt _ _ i j hj, yU_apply_eq_one_apply_of_lt _ _ i j hj]
      · rw [yU_apply_eq_top_of_lt_of_not_lt hr _ _ i j hi hj, yU_apply_eq_top_of_lt_of_not_lt hr _ _ i j hi hj, Tm_apply_eq_sum_of_lt hr p bF _ hi]
        show ∑ l : Fin (r' + 1), p ⟨i.val, hi⟩ l * bF (idx hr l (top hr i j hi hj)) = bF (top hr i j hi hj)
        have hil : (⟨i.val, hi⟩ : Fin (r' + 1)) = Fin.last r' := Fin.ext (by simp; omega)
        rw [hil, Finset.sum_eq_single (Fin.last r')]
        · rw [hlast, if_pos rfl, one_mul]
          congr 1
          apply Subtype.ext
          show (Fin.castLE _ (Fin.last r'), j) = (i, j)
          exact Prod.ext (Fin.ext (by simp; omega)) rfl
        · intro l _ hl
          rw [hlast, if_neg hl, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
    · exact yU_Tm_apply_of_not_lt hr p bM bF i j hi
  have hs : (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then Q.yU n (r' + 1) bM (Tm hr p bF) i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then Q.yU n (r' + 1) bM bF i j else 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      split_ifs with h
      · exact entry i j h
      · rfl
  unfold QL.inertSuperdiagonalCharacter
  rw [hs]

end ArtinGaloisProofs.MirabolicCoordinates
