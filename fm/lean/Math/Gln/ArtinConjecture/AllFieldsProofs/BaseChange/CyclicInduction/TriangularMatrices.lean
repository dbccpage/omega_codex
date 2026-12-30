import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclicColumnMatrices
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EisensteinLadder Finset

variable {n : ℕ} {R : Type} [CommRing R] {t : Fin (n + 1) → R}

theorem cst_eq_zero (ht : t (Fin.last n) = 0) {i m k : Fin (n + 2)}
    (h : (i = Fin.last _ ∧ k = Fin.last _ ∧ m ≠ Fin.last _) ∨ (m = Fin.last _ ∧ i ≠ Fin.last _ ∧ k ≠ Fin.last _)) :
    cst t i m k = 0 := by
  unfold cst
  apply Finset.prod_eq_zero (Finset.mem_univ (Fin.last n))
  rw [if_pos, ht]
  simp only [Fin.ext_iff, ne_eq, Fin.val_last] at h ⊢
  omega

def colMat (u : Fin (n + 1) → R) : Mat (n + 1) R :=
  .of fun i l => if l = Fin.last (n + 1) then (if h : (i : ℕ) < n + 1 then u ⟨i, h⟩ else 0) else 0

theorem colMat_last (u : Fin (n + 1) → R) (i : Fin (n + 1)) : colMat u i.castSucc (Fin.last (n + 1)) = u i := by
  rw [colMat, Matrix.of_apply, if_pos rfl, dif_pos (show (i.castSucc : ℕ) < n + 1 from i.isLt)]; rfl

theorem colMat_corner (u : Fin (n + 1) → R) : colMat u (Fin.last (n + 1)) (Fin.last (n + 1)) = 0 := by
  simp [colMat]

theorem colMat_ne (u : Fin (n + 1) → R) {i l : Fin (n + 2)} (h : l ≠ Fin.last (n + 1)) : colMat u i l = 0 := by
  simp [colMat, h]

def sub (t : Fin (n + 1) → R) (y : Mat (n + 1) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  .of fun i m => toMat t y i.castSucc m.castSucc - if i = m then y (Fin.last _) (Fin.last _) else 0

def col (y : Mat (n + 1) R) (i : Fin (n + 1)) : R := y i.castSucc (Fin.last (n + 1))

theorem cst_block (i m : Fin (n + 1)) : cst t i.castSucc m.castSucc (Fin.last (n + 1)) = wt t i.castSucc m.castSucc := by
  have h := wt_mul t i.castSucc m.castSucc (Fin.last (n + 1))
  rw [wt_of_le t (Fin.le_last m.castSucc), wt_of_le t (Fin.le_last i.castSucc), mul_one, mul_one] at h
  exact h.symm

theorem sub_mulVec (y : Mat (n + 1) R) (u : Fin (n + 1) → R) (i : Fin (n + 1)) :
    (sub t y).mulVec u i = (∑ m : Fin (n + 1), wt t i.castSucc m.castSucc * y i.castSucc m.castSucc * u m)
      - y (Fin.last _) (Fin.last _) * u i := by
  simp [sub, Matrix.mulVec, dotProduct, sub_mul, toMat_apply, Finset.sum_sub_distrib]

theorem col_omul (ht : t (Fin.last n) = 0) (x y : Mat (n + 1) R) (i : Fin (n + 1)) :
    col (triangularAlgebraMul t x y) i = (sub t x).mulVec (col y) i + x (Fin.last _) (Fin.last _) * col y i
      + col x i * y (Fin.last _) (Fin.last _) := by
  rw [sub_mulVec, col, orderMul_apply, Fin.sum_univ_castSucc]
  simp only [cst_block, cst_right, one_mul, col]
  ring

theorem omul_apply_last_last (ht : t (Fin.last n) = 0) (x y : Mat (n + 1) R) :
    triangularAlgebraMul t x y (Fin.last _) (Fin.last _) = x (Fin.last _) (Fin.last _) * y (Fin.last _) (Fin.last _) := by
  rw [orderMul_apply, Finset.sum_eq_single (Fin.last (n + 1)) (fun m _ hm => by rw [cst_eq_zero ht (.inl ⟨rfl, rfl, hm⟩)]; simp)
    (by simp)]
  simp

theorem toMat_block (ht : t (Fin.last n) = 0) (x y : Mat (n + 1) R) :
    (toMat t (triangularAlgebraMul t x y)).submatrix Fin.castSucc Fin.castSucc =
      (toMat t x).submatrix Fin.castSucc Fin.castSucc * (toMat t y).submatrix Fin.castSucc Fin.castSucc := by
  ext i l
  rw [toMat_orderMul, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have h : wt t (Fin.last (n + 1)) l.castSucc = 0 := by
    unfold wt
    apply Finset.prod_eq_zero (Finset.mem_univ (Fin.last n))
    rw [if_pos, ht]
    simp only [Fin.val_last, Fin.val_castSucc]
    omega
  simp [toMat_apply, h]

theorem sub_eq (y : Mat (n + 1) R) :
    sub t y = (toMat t y).submatrix Fin.castSucc Fin.castSucc - y (Fin.last _) (Fin.last _) • 1 := by
  ext i m; simp [sub, Matrix.one_apply]

theorem comm_col (ht : t (Fin.last n) = 0) {y z : Mat (n + 1) R} (h : triangularAlgebraMul t y z = triangularAlgebraMul t z y) :
    sub t y * sub t z = sub t z * sub t y ∧ (sub t z).mulVec (col y) = (sub t y).mulVec (col z) := by
  constructor
  · have e := congrArg (fun m => (toMat t m).submatrix Fin.castSucc Fin.castSucc) h
    simp only [toMat_block ht] at e
    simp only [sub_eq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, e, smul_smul]
    simp only [smul_sub, smul_smul]
    rw [mul_comm (y (Fin.last _) (Fin.last _))]
    abel
  · funext i
    have e := congrArg (fun m => col m i) h
    simp only [col_omul ht] at e
    linear_combination -e

theorem sub_mulVec_adj [IsDomain R] (ht : t (Fin.last n) = 0) {y φ : Mat (n + 1) R} (h : triangularAlgebraMul t y φ = triangularAlgebraMul t φ y)
    (hd : (sub t φ).det ≠ 0) :
    (sub t y).mulVec ((sub t φ).adjugate.mulVec (col φ)) = (sub t φ).det • col y := by
  obtain ⟨c, e⟩ := comm_col ht h
  have hc : sub t φ * sub t y = sub t y * sub t φ := c.symm
  have key : (sub t φ).det • ((sub t y).mulVec ((sub t φ).adjugate.mulVec (col φ)) - (sub t φ).det • col y) = 0 := by
    have z : (sub t φ).mulVec ((sub t y).mulVec ((sub t φ).adjugate.mulVec (col φ)) - (sub t φ).det • col y) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (sub t φ),
        Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, e, sub_self]
    have z' := congrArg ((sub t φ).adjugate.mulVec) z
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at z'
    exact z'
  exact sub_eq_zero.1 ((smul_eq_zero.1 key).resolve_left hd)

theorem col_killed (ht : t (Fin.last n) = 0) (y : Mat (n + 1) R) (u : Fin (n + 1) → R) (d : R)
    (h : (sub t y).mulVec u = d • col y) : d • edge true y + algebraCommutator t (colMat u) y = 0 := by
  ext i l
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, algebraCommutator, Matrix.sub_apply, orderMul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (Fin.last (n + 1)) (fun m _ hm => by rw [colMat_ne u hm]; ring) (by simp)]
  induction l using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last =>
      rw [Finset.sum_eq_zero (fun m _ => ?_), colMat_corner]
      · simp [edge]
      · by_cases hm : m = Fin.last (n + 1)
        · rw [hm, colMat_corner]; ring
        · rw [cst_eq_zero ht (.inl ⟨rfl, rfl, hm⟩)]; ring
    | cast i =>
      have hi := congrFun h i
      rw [sub_mulVec, Pi.smul_apply, smul_eq_mul, col] at hi
      rw [Fin.sum_univ_castSucc, colMat_corner, colMat_last]
      simp only [cst_block, colMat_last, cst_right, edge, Matrix.of_apply, ne_eq, Fin.castSucc_ne_last,
        not_false_eq_true, and_self, if_true]
      linear_combination -hi
  | cast l =>
    rw [Finset.sum_eq_zero (fun m _ => by rw [colMat_ne u (Fin.castSucc_ne_last l)]; ring)]
    have e : edge true y i l.castSucc = 0 := by simp [edge, Fin.castSucc_ne_last]
    rw [e]
    induction i using Fin.lastCases with
    | last => rw [colMat_corner]; ring
    | cast i => rw [cst_eq_zero ht (.inr ⟨rfl, Fin.castSucc_ne_last i, Fin.castSucc_ne_last l⟩)]; ring

theorem edge_transpose (y : Mat (n + 1) R) : edge false y = (edge true y.transpose).transpose := by
  ext i l
  simp only [edge, Matrix.of_apply, Matrix.transpose_apply, if_true, Bool.false_eq_true, if_false, ne_comm]

theorem edge_true_omul_leibniz (ht : t (Fin.last n) = 0) (x y : Mat (n + 1) R) :
    edge true (triangularAlgebraMul t x y) = triangularAlgebraMul t (edge true x) y + triangularAlgebraMul t x (edge true y) := by
  ext i l
  simp only [Matrix.add_apply, orderMul_apply, ← Finset.sum_add_distrib]
  by_cases h : i ≠ l ∧ l = Fin.last (n + 1)
  · obtain ⟨hi, rfl⟩ := h
    simp only [edge, Matrix.of_apply, if_true, hi, ne_eq, not_false_eq_true, and_self, orderMul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m = Fin.last (n + 1)
    · subst hm; simp [hi]
    · simp [hm]
  · rw [show edge true (triangularAlgebraMul t x y) i l = 0 by simp [edge]; tauto]
    refine (Finset.sum_eq_zero fun m _ => ?_).symm
    simp only [edge, Matrix.of_apply, if_true]
    split_ifs with h1 h2 h2
    · exact absurd (h1.2.trans h2.2.symm) h2.1
    · obtain ⟨hi, rfl⟩ := h1
      have hl : l ≠ Fin.last (n + 1) := fun e => h ⟨e ▸ hi, e⟩
      rw [cst_eq_zero ht (.inr ⟨rfl, hi, hl⟩)]; ring
    · obtain ⟨hm, rfl⟩ := h2
      have hi : i = Fin.last (n + 1) := not_not.1 fun e => h ⟨e, rfl⟩
      rw [cst_eq_zero ht (.inl ⟨hi, rfl, hm⟩)]; ring
    · ring

theorem edge_orderMul (ht : t (Fin.last n) = 0) (b : Bool) (x y : Mat (n + 1) R) :
    edge b (triangularAlgebraMul t x y) = triangularAlgebraMul t (edge b x) y + triangularAlgebraMul t x (edge b y) := by
  cases b
  · simp only [edge_transpose, orderMul_transpose, edge_true_omul_leibniz ht, Matrix.transpose_add, Matrix.transpose_transpose]
    abel
  · exact edge_true_omul_leibniz ht x y

theorem edge_tri {up : Bool} {z : Mat (n + 1) R} (hz : z ∈ tri (n + 1) R up) : edge (!up) z = 0 := by
  ext i l
  simp only [edge, Matrix.of_apply, Matrix.zero_apply]
  split_ifs with h <;> try rfl
  all_goals
    refine hz i l ?_
    have := Fin.le_last i
    have := Fin.le_last l
    cases up <;> simp_all [Out, Fin.lt_iff_val_lt_val, Fin.ext_iff, Fin.le_iff_val_le_val] <;> omega

theorem flag_killed (ht : t (Fin.last n) = 0) {up : Bool} {K K' z y a : Mat (n + 1) R} (hz : z ∈ tri (n + 1) R up)
    (e : triangularAlgebraMul t y K = triangularAlgebraMul t K z) (hK : triangularAlgebraMul t K K' = 1) (ha : triangularAlgebraMul t a K = -edge (!up) K) :
    edge (!up) y + algebraCommutator t a y = 0 := by
  have d := congrArg (edge (!up)) e
  rw [edge_orderMul ht, edge_orderMul ht, edge_tri hz, orderMul_zero, add_zero] at d
  have neg_omul (x w : Mat (n + 1) R) : triangularAlgebraMul t (-x) w = -triangularAlgebraMul t x w := by
    have := smul_orderMul t x w (-1 : R); simpa using this
  have omul_neg (x w : Mat (n + 1) R) : triangularAlgebraMul t x (-w) = -triangularAlgebraMul t x w := by
    have := orderMul_smul t x w (-1 : R); simpa using this
  have eK : edge (!up) K = -triangularAlgebraMul t a K := by rw [ha, neg_neg]
  rw [eK, omul_neg, neg_omul, orderMul_assoc, ← e, ← orderMul_assoc, ← orderMul_assoc] at d
  have key : triangularAlgebraMul t (edge (!up) y + algebraCommutator t a y) K = 0 := by
    rw [algebraCommutator, sub_eq_add_neg, add_orderMul, add_orderMul, neg_omul]
    linear_combination (norm := abel) d
  have k2 := congrArg (fun m => triangularAlgebraMul t m K') key
  simpa [orderMul_assoc, hK] using k2

theorem edge_one (b : Bool) : edge b (1 : Mat n R) = 0 := by
  ext i l; simp only [edge, Matrix.of_apply, Matrix.zero_apply]; split_ifs with h1 h2 <;> first | rfl | (refine Matrix.one_apply_ne ?_; tauto)

theorem edge_map {S : Type} [CommRing S] (f : R →+* S) (b : Bool) (y : Mat n R) : (edge b y).map f = edge b (y.map f) := by
  ext i l; simp only [edge, Matrix.of_apply, Matrix.map_apply]; split_ifs <;> simp

theorem obr_map_ringHom {S : Type} [CommRing S] (f : R →+* S) (t : Fin n → R) (a y : Mat n R) :
    (algebraCommutator t a y).map f = algebraCommutator (f ∘ t) (a.map f) (y.map f) := by
  rw [algebraCommutator, algebraCommutator, ← map_orderMul, ← map_orderMul]; ext; simp

theorem algebraCommutator_one (t : Fin n → R) (a : Mat n R) : algebraCommutator t a 1 = 0 := by simp [algebraCommutator]

theorem flag_beta {t : Fin n → R} {up : Bool} {K K' β w : Mat n R} (hK : IsUni (!up) K) (hK' : IsUni (!up) K')
    (hinv : triangularAlgebraMul t K' K = 1) (hw : w ∈ tri n R (!up)) (hd : ∀ i, w i i = 0) (hβ : β ∈ tri n R up) (e : triangularAlgebraMul t K β = w) :
    w = 0 := by
  have hb : β = triangularAlgebraMul t K' w := by rw [← e, ← orderMul_assoc, hinv, one_orderMul]
  obtain ⟨hb1, hb2⟩ := triangularAlgebraMul_mem_triangular t hK'.1 hw
  rw [← hb] at hb1 hb2
  have : β = 0 := by
    ext i l
    rcases lt_trichotomy i l with h | rfl | h
    · cases up
      · exact hβ i l h
      · exact hb1 i l h
    · rw [hb2 i, hd, mul_zero]; rfl
    · cases up
      · exact hb1 i l h
      · exact hβ i l h
  rw [← e, this, orderMul_zero]

end ArtinAllFieldsProofs.CyclicColumnMatrices
