import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.YGroup2
open ArtinAllFields.Gal
open Polynomial in
theorem ddet_eq_det_updateRow {ι R : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι R) (i₀ : ι)
    (hB : ∀ i k, i ≠ i₀ → B i k = 0) (s : R) : detDifferenceQuotient A B s = (A.updateRow i₀ (B i₀)).det := by
  have h : (Matrix.of fun i k => C (A i k) + X * C (B i k)) =
      (A.map C).updateRow i₀ ((A.map C) i₀ + (X : R[X]) • fun k => C (B i₀ k)) := by
    ext1 i k
    rcases eq_or_ne i i₀ with rfl | hi
    · simp
    · simp [Matrix.updateRow_ne hi, hB i k hi]
  have h2 : (A.map C).updateRow i₀ (fun k => C (B i₀ k)) = (A.updateRow i₀ (B i₀)).map C := by
    ext1 i k
    rcases eq_or_ne i i₀ with rfl | hi
    · simp
    · simp [Matrix.updateRow_ne hi]
  rw [detDifferenceQuotient, h, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, h2]
  change eval s (((C : R →+* R[X]).mapMatrix A).det + X * ((C : R →+* R[X]).mapMatrix _).det).divX = _
  have hX : ∀ b : R, (X * C b).divX = C b := fun b => by
    ext m
    rcases m with _ | m <;> simp [coeff_X, coeff_C]
  rw [← RingHom.map_det, ← RingHom.map_det, divX_add, divX_C, zero_add, hX, eval_C]

variable {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) {up : Bool}

theorem out_trans {i m k : Fin (n + 1)} (h : Out up i k) : Out up i m ∨ Out up m k := by
  cases up <;> simp [Out] at * <;> omega

theorem isUni_mul {x y : Mat n R} (hx : IsUni up x) (hy : IsUni up y) : IsUni up (x * y) := by
  refine ⟨fun i k h => (Matrix.mul_apply (M := x) (N := y)).trans (Finset.sum_eq_zero fun m _ => ?_), fun i => ?_⟩
  · rcases out_trans (m := m) h with h | h
    · simp [hx.1 _ _ h]
    · simp [hy.1 _ _ h]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i, hx.2, hy.2, one_mul]
    · intro m _ hm
      by_cases h : Out up i m
      · simp [hx.1 _ _ h]
      · rw [hy.1 m i (by cases up <;> simp [Out] at * <;> omega), mul_zero]
    · simp

theorem isUni_one : IsUni up (1 : Mat n R) :=
  ⟨fun i k h => Matrix.one_apply_ne (by cases up <;> simp [Out] at * <;> omega), fun _ => Matrix.one_apply_eq _⟩

def col (up : Bool) (P : Fin (n + 1)) (c : Fin (n + 1) → R) : Mat n R :=
  Matrix.of fun i k => (1 : Mat n R) i k + if k = P ∧ Out up i P then c i else 0

theorem isUni_col (P : Fin (n + 1)) (c : Fin (n + 1) → R) : IsUni (!up) (col up P c) := by
  constructor
  · intro i k h
    rw [col, Matrix.of_apply, Matrix.one_apply_ne (by cases up <;> simp [Out] at * <;> omega), if_neg, add_zero]
    rintro ⟨rfl, h'⟩
    cases up <;> simp [Out] at * <;> omega
  · intro i
    rw [col, Matrix.of_apply, Matrix.one_apply_eq, if_neg, add_zero]
    rintro ⟨rfl, h'⟩
    cases up <;> simp [Out] at *

theorem twistedMul_col_apply (P : Fin (n + 1)) (c : Fin (n + 1) → R) (u : Mat n R) (i q : Fin (n + 1)) :
    triangularAlgebraMul t (col up P c) u i q = u i q + if Out up i P then cst t i P q * c i * u P q else 0 := by
  simp only [orderMul_apply, col, Matrix.of_apply, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
  · rw [Finset.sum_eq_single P] <;> simp +contextual [mul_ite, ite_mul]

theorem omul_col_col_neg (P : Fin (n + 1)) (c : Fin (n + 1) → R) :
    triangularAlgebraMul t (col up P c) (col up P (-c)) = 1 := by
  ext i q
  rw [twistedMul_col_apply]
  simp only [col, Matrix.of_apply, Pi.neg_apply]
  by_cases h : Out up i P
  · have h' : ¬ Out up P P := by cases up <;> simp [Out]
    rcases eq_or_ne q P with rfl | hq
    · simp [h, h']
    · simp [h, hq, hq.symm]
  · simp [h]

theorem isUnit_diag (ht : ∀ j, t j ∈ Ring.jacobson R) {y : Mat n R} (hy : IsUnit (Ot.of t y)) (k : Fin (n + 1)) :
    IsUnit (y k k) := by
  obtain ⟨v, hv⟩ := hy
  have e : triangularAlgebraMul t y ((Ot.of t).symm (v⁻¹ : (Ot t)ˣ)) = 1 := by
    have := congrArg (Ot.of t).symm v.mul_inv
    rw [Ot.symm_mul, hv, LinearEquiv.symm_apply_apply, Ot.symm_one] at this
    exact this
  have e' := congrFun (congrFun e k) k
  generalize (Ot.of t).symm (v⁻¹ : (Ot t)ˣ) = z at e'
  rw [orderMul_apply, Matrix.one_apply_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at e'
  simp only [cst_left, one_mul] at e'
  have hJ : ∑ m ∈ Finset.univ.erase k, cst t k m k * y k m * z m k ∈ Ring.jacobson R := by
    refine sum_mem fun m hm => ?_
    refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ?_)
    have hmk : m.1 ≠ k.1 := fun h => Finset.ne_of_mem_erase hm (Fin.ext h)
    rcases lt_or_gt_of_ne hmk with h | h
    · refine Ideal.prod_mem (I := Ring.jacobson R) (Finset.mem_univ ⟨m.1, by omega⟩) ?_
      rw [if_pos (by dsimp only; omega)]; exact ht _
    · refine Ideal.prod_mem (I := Ring.jacobson R) (Finset.mem_univ ⟨k.1, by omega⟩) ?_
      rw [if_pos (by dsimp only; omega)]; exact ht _
  rw [Ring.jacobson_eq_sInf_isMaximal] at hJ
  by_contra hk
  obtain ⟨M, hM, hyM⟩ := exists_max_ideal_of_mem_nonunits hk
  exact hM.ne_top ((Ideal.eq_top_iff_one M).2 (e' ▸ M.add_mem (M.mul_mem_right _ hyM) (Ideal.mem_sInf.1 hJ hM)))

theorem exists_unipotent_triangular_factorization (ht : ∀ j, t j ∈ Ring.jacobson R) (up : Bool) {y : Mat n R} (hy : IsUnit (Ot.of t y)) :
    ∃ k, IsUni (!up) k ∧ ∃ x ∈ tri n R up, y = triangularAlgebraMul t k x := by
  let σ : Fin (n + 1) → ℕ := fun i => if up then i.1 else n - i.1
  have hσ : ∀ i q, Out up i q ↔ σ q < σ i := by
    intro i q; cases up <;> simp [Out, σ] <;> omega
  suffices H : ∀ p, p ≤ n + 1 → ∃ k, IsUni (!up) k ∧ ∃ x : Mat n R, (∀ i q, σ q < p → Out up i q → x i q = 0) ∧
      IsUnit (Ot.of t x) ∧ y = triangularAlgebraMul t k x by
    obtain ⟨k, hk, x, hx, -, e⟩ := H (n + 1) le_rfl
    exact ⟨k, hk, x, fun i q h => hx i q (by cases up <;> simp [σ] <;> omega) h, e⟩
  intro p hp
  induction p with
  | zero => exact ⟨1, isUni_one, y, fun _ _ h => absurd h (Nat.not_lt_zero _), hy, (one_orderMul t y).symm⟩
  | succ p ih =>
    obtain ⟨k, hk, x, hx, hxu, e⟩ := ih (by omega)
    obtain ⟨P, hP⟩ : ∃ P : Fin (n + 1), σ P = p := by
      refine ⟨if up then ⟨p, by omega⟩ else ⟨n - p, by omega⟩, ?_⟩
      cases up <;> simp [σ]; omega
    obtain ⟨w, hw⟩ := isUnit_diag t ht hxu P
    let c : Fin (n + 1) → R := fun i => x i P * ↑w⁻¹
    have hf : triangularAlgebraMul t (col up P c) (col up P (-c)) = 1 := omul_col_col_neg t P c
    have hg : triangularAlgebraMul t (col up P (-c)) (col up P c) = 1 := by simpa using omul_col_col_neg t (up := up) P (-c)
    refine ⟨triangularAlgebraMul t k (col up P c), ?_, triangularAlgebraMul t (col up P (-c)) x, ?_, ?_, ?_⟩
    · rw [triangularAlgebraMul_eq_mul_of_triangular t hk.1 (isUni_col P c).1]
      exact isUni_mul hk (isUni_col P c)
    · intro i q hq ho
      rw [twistedMul_col_apply]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hq | hq
      · have h0 : x P q = 0 := hx P q hq ((hσ _ _).2 (by omega))
        simp [hx i q hq ho, h0]
      · obtain rfl : q = P := Fin.ext (by cases up <;> simp [σ] at hP hq <;> omega)
        rw [if_pos ho, cst_right, one_mul, Pi.neg_apply, neg_mul, mul_assoc, ← hw]
        simp
    · rw [Ot.of_algebraMul]
      refine IsUnit.mul ⟨⟨Ot.of t (col up P (-c)), Ot.of t (col up P c), ?_, ?_⟩, rfl⟩ hxu
      · rw [← Ot.of_algebraMul, hg, Ot.of_one]
      · rw [← Ot.of_algebraMul, hf, Ot.of_one]
    · rw [e, orderMul_assoc, ← orderMul_assoc t (col up P c), hf, one_orderMul]

theorem isUnit_diag_tri {x : Mat n R} (hx : x ∈ tri n R up) (hu : IsUnit (Ot.of t x)) (i : Fin (n + 1)) :
    IsUnit (x i i) := by
  have h := (Matrix.isUnit_iff_isUnit_det _).1 (hu.map (Ot.mat t))
  rw [Ot.mat_of] at h
  have hd : (toMat t x).det = ∏ i, x i i := by
    cases up
    · rw [Matrix.det_of_isLowerTriangular]
      · simp [toMat_apply]
      · intro a b hab
        simp [toMat_apply, hx a b (by simpa [Out] using hab)]
    · rw [Matrix.det_of_isUpperTriangular]
      · simp [toMat_apply]
      · intro a b hab
        simp [toMat_apply, hx a b (by simpa [Out] using hab)]
  rw [hd, IsUnit.prod_univ_iff] at h
  exact h i

theorem eq_one_of_twistedMul_mem_tri {m x : Mat n R} (hm : IsUni (!up) m) (hx : x ∈ tri n R up)
    (hu : IsUnit (Ot.of t x)) (h : triangularAlgebraMul t m x ∈ tri n R up) : m = 1 := by
  let σ : Fin (n + 1) → ℕ := fun i => if up then i.1 else n - i.1
  have hσ : ∀ i q, Out up i q ↔ σ q < σ i := by
    intro i q; cases up <;> simp [Out, σ] <;> omega
  have H : ∀ p, ∀ i P, σ P = p → Out up i P → m i P = 0 := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro i P hP ho
      have := h i P ho
      rw [orderMul_apply, Finset.sum_eq_single P, cst_right, one_mul] at this
      · exact ((isUnit_diag_tri t hx hu P).mul_left_eq_zero).1 this
      · intro q _ hq
        by_cases h1 : Out up q P
        · simp [hx q P h1]
        · have h2 : σ q < σ P := by
            have : q.1 ≠ P.1 := fun e => hq (Fin.ext e)
            cases up <;> simp [σ, Out] at h1 ⊢ <;> omega
          simp [ih (σ q) (by omega) i q rfl ((hσ _ _).2 (by have := (hσ _ _).1 ho; omega))]
      · simp
  ext i q
  rcases eq_or_ne i q with rfl | hiq
  · rw [hm.2, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hiq]
    by_cases ho : Out up i q
    · exact H _ i q rfl ho
    · exact hm.1 i q (by cases up <;> simp [Out] at * <;> omega)

theorem wt_zero_of_lt {i k : Fin (n + 1)} (h : k < i) : wt (0 : Fin n → R) i k = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ ⟨k.1, by omega⟩) (if_pos (by dsimp only; omega))

theorem blk_zero_lower (j : Fin n) (y : Mat n R) : (blk 0 j y).BlockTriangular id := by
  intro i k h
  have h' : (k : Fin (n + 1)) < i := h
  simp [blk, toMat_apply, wt_zero_of_lt h']

theorem minor_zero (j : Fin n) (y : Mat n R) :
    minor 0 j y = ∏ i : Fin (n + 1) with j.1 < i.1, y i i := by
  rw [minor, Matrix.det_of_isUpperTriangular (blk_zero_lower j y)]
  simp only [blk, Matrix.of_apply, toMat_apply, wt_self, one_mul]
  exact (Finset.prod_subtype _ (fun i => by simp) (fun i => y i i)).symm

theorem wt_update_zero_ne (j : Fin n) {i m : Fin (n + 1)} (hi : j.1 < i.1) (hm : m.1 ≤ j.1)
    (h : i ≠ j.succ ∨ m ≠ j.castSucc) : wt (Function.update (0 : Fin n → R) j 1) i m = 0 := by
  have h' : i.1 ≠ j.1 + 1 ∨ m.1 ≠ j.1 := by
    rcases h with h | h
    · exact .inl fun e => h (Fin.ext (by simpa using e))
    · exact .inr fun e => h (Fin.ext (by simpa using e))
  by_cases hm' : m.1 = j.1
  · refine Finset.prod_eq_zero (Finset.mem_univ ⟨j.1 + 1, by omega⟩) ?_
    rw [if_pos (by dsimp only; omega), Function.update_of_ne (by intro e; simpa using congrArg Fin.val e)]
    rfl
  · refine Finset.prod_eq_zero (Finset.mem_univ ⟨m.1, by omega⟩) ?_
    rw [if_pos (by dsimp only; omega), Function.update_of_ne (fun e => hm' (congrArg Fin.val e))]
    rfl

theorem cross_zero (j : Fin n) (x y : Mat n R) (i k) :
    cross 0 j x y i k = if i.1 = j.succ then x j.succ j.castSucc * y j.castSucc k else 0 := by
  rw [cross, Matrix.of_apply]
  by_cases hi : i.1 = j.succ
  · rw [if_pos hi, Fintype.sum_eq_single ⟨j.castSucc, by simp⟩]
    · dsimp only
      rw [hi, show wt (Function.update (0 : Fin n → R) j 1) j.succ j.castSucc = 1 from
        Finset.prod_eq_one fun a _ => ?_, one_mul]
      split_ifs with ha
      · obtain rfl : a = j := Fin.ext (by simp at ha; omega)
        simp
      · rfl
    · intro m hm
      rw [wt_update_zero_ne j i.2 (not_lt.1 m.2) (.inr fun e => hm (Subtype.ext e)), zero_mul, zero_mul]
  · rw [if_neg hi]
    exact Finset.sum_eq_zero fun m _ => by rw [wt_update_zero_ne j i.2 (not_lt.1 m.2) (.inl hi), zero_mul, zero_mul]

theorem defect_zero (j : Fin n) (x y : Mat n R) : defect 0 j x y =
    x j.succ j.castSucc * y j.castSucc j.succ * ∏ i : Fin (n + 1) with j.1 + 1 < i.1, x i i * y i i := by
  let i₀ : {i : Fin (n + 1) // j.1 < i.1} := ⟨j.succ, by simp⟩
  rw [defect, ddet_eq_det_updateRow _ _ i₀ fun i k hi => by rw [cross_zero, if_neg fun e => hi (Subtype.ext e)]]
  have hmin : ∀ k, i₀ ≤ k := fun k => by
    have := k.2
    change j.succ.1 ≤ k.1.1
    simp; omega
  have hT : (blk 0 j x * blk 0 j y).BlockTriangular id := (blk_zero_lower j x).mul (blk_zero_lower j y)
  have hd : ∀ i, (blk 0 j x * blk 0 j y) i i = x i.1 i.1 * y i.1 i.1 := fun i => by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [blk, toMat_apply]
    · intro m _ hm
      rcases lt_or_gt_of_ne hm with h | h
      · rw [blk_zero_lower j x (show id m < id i from h), zero_mul]
      · rw [blk_zero_lower j y (show id i < id m from h), mul_zero]
    · simp
  rw [Matrix.det_of_isUpperTriangular]
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), Matrix.updateRow_self, cross_zero, if_pos rfl]
    refine congrArg _ ?_
    rw [Finset.prod_congr rfl fun i hi => by rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hi), hd]]
    refine Finset.prod_bij (fun i _ => i.1) (fun i hi => ?_) (fun a _ b _ e => Subtype.ext e)
      (fun i hi => ?_) (fun _ _ => rfl)
    · have h1 := i.2
      have h2 : i.1.1 ≠ j.succ.1 := fun e => Finset.ne_of_mem_erase hi (Subtype.ext (Fin.ext e))
      simp at h2 ⊢; omega
    · simp at hi
      exact ⟨⟨i, by omega⟩, by simp [i₀, Fin.ext_iff]; omega, rfl⟩
  · intro i k h
    rw [Matrix.updateRow_ne]
    · exact hT h
    · rintro rfl
      exact (hmin k).not_gt h

theorem eq_last_of_lt (a : Fin (n + 2)) (h : (Fin.last n : Fin (n + 1)).1 < a.1) : a = Fin.last (n + 1) := by
  ext; simp at h ⊢; omega

theorem minor_last (t : Fin (n + 1) → R) (y : Mat (n + 1) R) : minor t (.last n) y = y (.last _) (.last _) := by
  have : Subsingleton {i : Fin (n + 2) // (Fin.last n).1 < i.1} :=
    ⟨fun a b => Subtype.ext ((eq_last_of_lt _ a.2).trans (eq_last_of_lt _ b.2).symm)⟩
  rw [minor, Matrix.det_eq_elem_of_subsingleton _ ⟨Fin.last (n + 1), by simp⟩]
  simp [blk, toMat_apply]

open Polynomial in
theorem defect_last (t : Fin (n + 1) → R) (x y : Mat (n + 1) R) : defect t (.last n) x y =
    ∑ m : Fin (n + 1), wt (Fin.init t) (.last n) m * x (.last _) m.castSucc * y m.castSucc (.last _) := by
  let i₀ : {i : Fin (n + 2) // (Fin.last n).1 < i.1} := ⟨Fin.last (n + 1), by simp⟩
  have hs : Subsingleton {i : Fin (n + 2) // (Fin.last n).1 < i.1} :=
    ⟨fun a b => Subtype.ext ((eq_last_of_lt _ a.2).trans (eq_last_of_lt _ b.2).symm)⟩
  rw [defect, ddet_eq_det_updateRow _ _ i₀ fun i _ hi => absurd (Subsingleton.elim i i₀) hi,
    Matrix.det_eq_elem_of_subsingleton _ i₀, Matrix.updateRow_self, cross, Matrix.of_apply]
  refine (Fintype.sum_bijective (fun m : Fin (n + 1) => (⟨m.castSucc, by simp; omega⟩ : {m : Fin (n + 2) // ¬ (Fin.last n).1 < m.1}))
    ⟨fun a b e => Fin.castSucc_injective _ (congrArg Subtype.val e),
      fun b => ⟨⟨b.1.1, by have := b.2; simp at this; omega⟩, Subtype.ext (Fin.ext rfl)⟩⟩ _ _ fun m => ?_).symm
  have hw : wt (Function.update t (Fin.last n) 1) (Fin.last (n + 1)) m.castSucc = wt (Fin.init t) (Fin.last n) m := by
    simp only [wt, Fin.prod_univ_castSucc, Function.update_self, ite_self, mul_one]
    refine Finset.prod_congr rfl fun a _ => if_congr (by simp) ?_ rfl
    rw [Function.update_of_ne (Fin.castSucc_lt_last a).ne]
    rfl
  change _ = wt _ (Fin.last (n + 1)) m.castSucc * _ * _
  rw [hw]

end ArtinAllFieldsProofs.YGroup2
