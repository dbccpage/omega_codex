import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SolutionDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Summands₂
open Gal Polynomial
variable {n c k c' k' : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {t : Fin n → R} (f : R →+* R')

theorem sh_val (h : c + k ≤ n) (i : Fin (k + 1)) : (sh c i : Fin (n + 1)).1 = c + i := Nat.mod_eq_of_lt (by omega)
theorem sh_inj (h : c + k ≤ n) : Function.Injective (sh c : Fin (k + 1) → Fin (n + 1)) := fun a b e => by
  have := congrArg Fin.val e; rw [sh_val h, sh_val h] at this; omega
theorem sh_surj (h : c + k ≤ n) (m : Fin (n + 1)) (a : c ≤ m.1) (b : m.1 ≤ c + k) : ∃ i : Fin (k + 1), sh c i = m :=
  ⟨⟨m - c, by omega⟩, Fin.ext (by rw [sh_val h]; dsimp only; omega)⟩
theorem sh_sh (h : c' + k' ≤ k) (i : Fin (k' + 1)) : (sh c (sh c' i : Fin (k + 1)) : Fin (n + 1)) = sh (c + c') i := by
  rw [sh, sh_val h, ← add_assoc, sh]
def ed (h : c + k ≤ n) (j : Fin k) : Fin n := ⟨c + j, by omega⟩
@[simp] theorem ed_val_eq_add (h : c + k ≤ n) (j) : (ed h j).1 = c + j := rfl
theorem blockParameter_eq (h : c + k ≤ n) (t : Fin n → R) (j) : blockParameter₂ c k t j = t (ed h j) := dif_pos _
theorem blockParameter_blockParameter (h : c' + k' ≤ k) (t : Fin n → R) : blockParameter₂ c' k' (blockParameter₂ c k t) = blockParameter₂ (c + c') k' t := by
  ext j; rw [blockParameter_eq h]; unfold blockParameter₂ ed; grind
theorem map_blockParameter (t : Fin n → R) : f ∘ blockParameter₂ c k t = blockParameter₂ c k (f ∘ t) := by ext; simp [blockParameter₂, apply_dite f]

variable (c k) in
abbrev sm (y : Mat n R) : Mat k R := y.submatrix (sh c) (sh c)
variable (c k t) in
def Ends : Prop := ∀ j : Fin n, j.1 ∈ ends c k → t j = 0

theorem prod_eq_prod_of_eq_one_off_block (h : c + k ≤ n) {a : Fin k → R} {b : Fin n → R} (o : ∀ j : Fin n, j.1 < c ∨ c + k ≤ j.1 → b j = 1)
    (e : ∀ j, a j = b (ed h j)) : ∏ j, a j = ∏ j, b j :=
  Fintype.prod_of_injective (ed h) (fun a b e => by simpa [Fin.ext_iff] using e) _ _
    (fun j hj => o j (by by_contra; exact hj ⟨⟨j - c, by omega⟩, Fin.ext (by simp only [ed_val_eq_add]; omega)⟩)) e
theorem cst_sub (h : c + k ≤ n) (i m l) : cst (blockParameter₂ c k t) i m l = cst t (sh c i) (sh c m) (sh c l) :=
  prod_eq_prod_of_eq_one_off_block h (fun j _ => if_neg (by simp only [sh_val h]; omega)) fun j => if_congr (by simp only [sh_val h, ed_val_eq_add]; omega) (blockParameter_eq ..) rfl
theorem toMat_sub (h : c + k ≤ n) (y) : toMat (blockParameter₂ c k t) (sm c k y) = sm c k (toMat t y) := by
  ext i l
  simp only [Matrix.submatrix_apply, toMat_apply, wt]
  congr 1
  exact (prod_eq_prod_of_eq_one_off_block h (fun j _ => if_neg (by simp only [sh_val h]; omega))
    fun j => if_congr (by simp only [sh_val h, ed_val_eq_add]; omega) (blockParameter_eq ..) rfl)
theorem sm_omul_of_ends (h : c + k ≤ n) (z : Ends c k t) (x y) : sm c k (triangularAlgebraMul t x y) = triangularAlgebraMul (blockParameter₂ c k t) (sm c k x) (sm c k y) := by
  ext i l
  simp only [Matrix.submatrix_apply, orderMul_apply, cst_sub h]
  refine (Fintype.sum_of_injective _ (sh_inj h) _ _ (fun m hm => ?_) fun _ => rfl).symm
  suffices cst t (sh c i) m (sh c l) = 0 by simp [this]
  by_cases a : c ≤ m.1
  · have : ¬ m.1 ≤ c + k := fun b => hm (sh_surj h m a b)
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨c + k, by omega⟩) ((if_pos (by simp only [sh_val h]; omega)).trans (z _ (.inr rfl)))
  · exact Finset.prod_eq_zero (Finset.mem_univ ⟨c - 1, by omega⟩)
      ((if_pos (by simp only [sh_val h]; omega)).trans (z _ (.inl (by dsimp only; omega))))
theorem submatrix_block_one (h : c + k ≤ n) : sm c k (1 : Mat n R) = 1 := Matrix.submatrix_one _ (sh_inj h)

def tl (m : ℕ) (M : Mat n R) : R := (M.submatrix (Subtype.val (p := fun i => m ≤ i.1)) Subtype.val).det
theorem minor_eq (j y) : minor t j y = tl (j.1 + 1) (toMat t y) := rfl
theorem trailingMinor_zero (M : Mat n R) : tl 0 M = M.det := Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv fun _ => Nat.zero_le _) M
theorem trailingMinor_eq_one_of_lt {m} (h : n < m) (M : Mat n R) : tl m M = 1 :=
  have : IsEmpty {i : Fin (n + 1) // m ≤ i.1} := ⟨fun ⟨_, _⟩ => by omega⟩; Matrix.det_isEmpty
theorem trailingMinor_one (m) : tl m (1 : Mat n R) = 1 := by rw [tl, Matrix.submatrix_one _ Subtype.val_injective, Matrix.det_one]
theorem map_trailingMinor (m) (M : Mat n R) : f (tl m M) = tl m (M.map f) := f.map_det _
def Tri (j : ℕ) (M : Mat n R) : Prop := ∀ i l : Fin (n + 1), l.1 ≤ j → j < i.1 → M i l = 0
theorem Ends.tri (z : Ends c k t) {j} (h : j ∈ ends c k) (y) : Tri j (toMat t y) := fun i l a b => by
  rw [toMat_apply, wt_update t (j := ⟨j, by omega⟩) ⟨a, b⟩, z _ h, zero_mul, zero_mul]
theorem Tri.split {M : Mat n R} (T : Tri (c + k) M) (h : c + k ≤ n) {m} (hm : m ≤ k + 1) :
    tl (c + m) M = tl m (sm c k M) * tl (c + k + 1) M := by
  let e : {i : Fin (k + 1) // m ≤ i.1} ⊕ {i : Fin (n + 1) // c + k + 1 ≤ i.1} → {i : Fin (n + 1) // c + m ≤ i.1} :=
    Sum.elim (fun i => ⟨sh c i.1, by have := i.2; rw [sh_val h]; omega⟩) fun i => ⟨i, by have := i.2; omega⟩
  have b : Function.Bijective e := by
    constructor
    · rintro (⟨a, _⟩ | ⟨a, _⟩) (⟨b, _⟩ | ⟨b, _⟩) <;> simp [e, Fin.ext_iff, sh_val h] <;> omega
    · rintro ⟨i, hi⟩
      by_cases a : c + k + 1 ≤ i.1
      · exact ⟨.inr ⟨i, a⟩, rfl⟩
      obtain ⟨i, rfl⟩ := sh_surj h i (by omega) (by omega)
      exact ⟨.inl ⟨i, by rw [sh_val h] at hi; omega⟩, rfl⟩
  unfold tl
  rw [← Matrix.det_submatrix_equiv_self (.ofBijective e b)]
  refine .trans (congrArg _ ?_) (Matrix.det_fromBlocks_zero₂₁ _ (.of fun i l => M (sh c i.1) l.1) _)
  ext (i | i) (l | l)
  exacts [rfl, rfl, T i (sh c l.1) (by rw [sh_val h]; omega) i.2, rfl]
theorem Tri.det {M : Mat n R} (T : Tri (c + k) M) (h : c + k ≤ n) : tl c M = (sm c k M).det * tl (c + k + 1) M := by
  rw [← trailingMinor_zero]; exact T.split h (Nat.zero_le _)
theorem Tri.char {j} {M : Mat n R} (T : Tri j M) : Tri j (M - 1).charmatrix := fun i l a b => by
  have : i ≠ l := by omega
  simp [this, T i l a b]
theorem Tri.charpoly {M : Mat n R} (T : Tri (c + k) M) (h : c + k ≤ n) :
    tl c (M - 1).charmatrix = (sm c k M - 1).charpoly * tl (c + k + 1) (M - 1).charmatrix := by
  rw [T.char.det h, Matrix.charpoly]
  congr 2; ext1 i l
  simp [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.one_apply, (sh_inj h).eq_iff]
theorem Tri.charpoly_eq {M : Mat n R} (T : Tri k M) (h : k + k' + 1 = n) :
    (M - 1).charpoly = (sm 0 k M - 1).charpoly * (sm (k + 1) k' M - 1).charpoly := by
  rw [Matrix.charpoly, ← trailingMinor_zero, Tri.charpoly (k := k) (by rwa [zero_add]) (by omega), zero_add,
    Tri.charpoly (k := k') (fun _ _ _ _ => by omega) (by omega), trailingMinor_eq_one_of_lt (by omega), mul_one]
theorem Ends.dvd (z : Ends c k t) (h : c + k ≤ n) (y) : (toMat (blockParameter₂ c k t) (sm c k y) - 1).charpoly ∣ (toMat t y - 1).charpoly := by
  rw [toMat_sub h]
  refine (Dvd.intro _ ((z.tri (.inr rfl) y).charpoly h).symm).trans ?_
  rw [Matrix.charpoly, ← trailingMinor_zero]
  rcases c with _ | c
  · rfl
  rw [Tri.charpoly (c := 0) (k := c) (z.tri (.inl (by omega)) y) (by omega), zero_add]
  exact dvd_mul_left ..

variable (t) in
def mn (j : ℕ) (y : Mat n R) : R := tl (j + 1) (toMat t y)
theorem orderMinor_one (j) : mn t j 1 = 1 := by rw [mn, toMat_one, trailingMinor_one]
theorem orderMinor_eq_one_of_not_lt {j} (h : ¬ j < n) (y) : mn t j y = 1 := trailingMinor_eq_one_of_lt (by omega) _
theorem map_orderMinor (j y) : f (mn t j y) = mn (f ∘ t) j (y.map f) := by rw [mn, map_trailingMinor, map_toMat, mn]
theorem Ends.orderMinor_mul (z : Ends c k t) (x y) : mn t (c + k) (triangularAlgebraMul t x y) = mn t (c + k) x * mn t (c + k) y := by
  by_cases h : c + k < n
  · have := minor_algebraMul_eq_mul_add_defect t ⟨_, h⟩ x y
    rwa [z _ (.inr rfl), zero_mul, add_zero] at this
  · simp only [orderMinor_eq_one_of_not_lt h, mul_one]
theorem Ends.orderMinor_eq_block_mul (z : Ends c k t) (h : c + k ≤ n) {j} (hj : j ≤ k) (y) :
    mn t (c + j) y = mn (blockParameter₂ c k t) j (sm c k y) * mn t (c + k) y := by
  rw [mn, mn, mn, toMat_sub h, add_assoc, (z.tri (.inr rfl) y).split h (m := j + 1) (by omega)]
theorem Ends.minor_sub (z : Ends c k t) (h : c + k ≤ n) (j y) : minor t (ed h j) y = minor (blockParameter₂ c k t) j (sm c k y) * mn t (c + k) y :=
  z.orderMinor_eq_block_mul h j.2.le y
theorem Ends.defect_sub (z : Ends c k t) (h : c + k ≤ n) (j x y) :
    defect t (ed h j) x y = defect (blockParameter₂ c k t) j (sm c k x) (sm c k y) * mn t (c + k) x * mn t (c + k) y := by
  classical
  let s (j : Fin n) : MvPolynomial R ℤ := if j.1 ∈ ends c k then 0 else .X (t j)
  have zs : Ends c k s := fun _ a => if_pos a
  have ne : s (ed h j) ≠ 0 := (if_neg (by simp only [ends, Set.mem_setOf_eq, ed_val_eq_add]; omega)).trans_ne (MvPolynomial.X_ne_zero _)
  have key (x y) : defect s (ed h j) x y = defect (blockParameter₂ c k s) j (sm c k x) (sm c k y) * mn s (c + k) x * mn s (c + k) y := by
    have := minor_algebraMul_eq_mul_add_defect s (ed h j) x y
    simp only [zs.minor_sub h] at this
    rw [zs.orderMinor_mul, sm_omul_of_ends h zs, minor_algebraMul_eq_mul_add_defect, blockParameter_eq h] at this
    exact mul_left_cancel₀ ne (by linear_combination -this)
  have e : MvPolynomial.counit R ∘ s = t := by ext j; by_cases a : j.1 ∈ ends c k <;> simp [s, a, z j]
  have m (y : Mat n R) : (y.map MvPolynomial.X).map (MvPolynomial.counit R) = y := by ext; simp
  simpa only [map_mul, map_defect, map_orderMinor, map_blockParameter, sm, e, ← Matrix.submatrix_map, m]
    using congrArg (MvPolynomial.counit R) (key (x.map .X) (y.map .X))

theorem submatrixElement_y (g) : (submatrixElement c k t g).y = sm c k g.y := rfl
theorem submatrixElement_e (g j) : (submatrixElement c k t g).e j = blockParameter₂ c k g.e j * Ring.inverse (mn t (c + k) g.y) := by
  refine congrArg (_ * ·) ?_
  split_ifs with h
  · rfl
  · rw [orderMinor_eq_one_of_not_lt h, Ring.inverse_one]
theorem submatrixElement_one (h : c + k ≤ n) : submatrixElement c k t 1 = 1 := El.ext (submatrix_block_one h) (by ext; simp [submatrixElement_e, blockParameter_eq h])
theorem map_inverse [IsLocalHom f] (r : R) : f (Ring.inverse r) = Ring.inverse (f r) := by
  by_cases h : IsUnit r
  · exact (h.map f).mul_left_cancel (by rw [← map_mul, Ring.mul_inverse_cancel _ h, Ring.mul_inverse_cancel _ (h.map f), map_one])
  · rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ (mt (IsUnit.of_map f _) h), map_zero]
theorem map_submatrixElement [IsLocalHom f] (g) : (submatrixElement c k t g).map f = submatrixElement c k (f ∘ t) (g.map f) :=
  El.ext rfl (by ext; simp [El.map, submatrixElement_e, map_inverse, map_orderMinor, ← map_blockParameter])
theorem Ends.submatrixElement_mul (z : Ends c k t) (h : c + k ≤ n) {a b : El n R} (ua : IsUnit (mn t (c + k) a.y)) (ub : IsUnit (mn t (c + k) b.y)) :
    submatrixElement c k t (groupLaw₂ t a b) = groupLaw₂ (blockParameter₂ c k t) (submatrixElement c k t a) (submatrixElement c k t b) := by
  refine El.ext (sm_omul_of_ends h z _ _) (funext fun j => ?_)
  simp only [groupLaw₂, submatrixElement_e, submatrixElement_y, blockParameter_eq h, z.orderMinor_mul, z.defect_sub h, z.minor_sub h, Ring.mul_inverse_rev]
  have := Ring.mul_inverse_cancel _ ua
  have := Ring.mul_inverse_cancel _ ub
  grobner
theorem Ends.submatrixElement_submatrixElement (z : Ends c k t) (h : c + k ≤ n) (h' : c' + k' ≤ k) (g) :
    submatrixElement c' k' (blockParameter₂ c k t) (submatrixElement c k t g) = submatrixElement (c + c') k' t g := by
  refine El.ext (by ext; simp [submatrixElement_y, sh_sh h']) (funext fun j => ?_)
  simp only [submatrixElement_e, ← blockParameter_blockParameter h', blockParameter_eq h', submatrixElement_y, add_assoc, z.orderMinor_eq_block_mul h h', Ring.mul_inverse_rev, mul_assoc]
theorem Ends.tors (z : Ends c k t) (h : c + k ≤ n) {g : El n R} (H : (toMat t g.y).det = 1 ∧ ∀ j, g.a t j = 1) :
    (toMat (blockParameter₂ c k t) (submatrixElement c k t g).y).det = 1 ∧ ∀ j, (submatrixElement c k t g).a (blockParameter₂ c k t) j = 1 := by
  have m (j) (hj : j ∈ ends c k) : mn t j g.y = 1 := by
    by_cases a : j < n
    · have := H.2 ⟨j, a⟩; rwa [El.a, z _ hj, zero_mul, sub_zero] at this
    · exact orderMinor_eq_one_of_not_lt a _
  have o := m _ (.inr rfl)
  refine ⟨?_, fun j => by simpa [El.a, z.minor_sub h, o, submatrixElement_e, submatrixElement_y, blockParameter_eq h] using H.2 (ed h j)⟩
  have := (z.tri (.inr rfl) g.y).det h
  rw [← mn, o, mul_one] at this
  rw [submatrixElement_y, toMat_sub h, ← this]
  cases c
  exacts [(trailingMinor_zero _).trans H.1, m _ (.inl rfl)]

theorem map_poly (a : Fin (n + 1) → R) : (poly a).map f = poly (f ∘ a) := by simp [poly, Polynomial.map_sum]
theorem coeff_poly (a : Fin (n + 1) → R) (i : Fin (n + 1)) : (poly a).coeff i = a i := by simp [poly, Fin.val_inj]
theorem coeff_poly_of_lt (a : Fin (n + 1) → R) {i} (h : n < i) : (poly a).coeff i = 0 :=
  (degree_lt_iff_coeff_zero _ _).1 (degree_sum_fin_lt a) _ h
theorem poly_coeff {P : R[X]} (h : ∀ i, n < i → P.coeff i = 0) : poly (fun i : Fin (n + 1) => P.coeff i) = P := by
  ext i
  by_cases a : n < i
  · rw [h i a, coeff_poly_of_lt _ a]
  · exact coeff_poly _ ⟨i, by omega⟩

variable (n) in
structure Mon (Q : R[X]) : Prop where
  le : Q.natDegree ≤ n + 1
  top : Q.coeff (n + 1) = 1
theorem mon_charpoly (M : Mat n R) : Mon n M.charpoly := by
  constructor <;> nontriviality R
  · simp
  · simpa using M.charpoly_monic.coeff_natDegree
theorem mon_poly (a : Fin (n + 1) → R) : Mon n (X ^ (n + 1) + poly a) :=
  ⟨natDegree_le_iff_coeff_eq_zero.2 fun i h => by simp [h.ne', coeff_poly_of_lt a (Nat.lt_of_succ_lt h)], by simp [coeff_poly_of_lt]⟩
namespace Mon
variable {Q : R[X]} (m : Mon n Q)
include m
theorem monic : Q.Monic := monic_of_natDegree_le_of_coeff_eq_one _ m.le m.top
theorem degree [Nontrivial R] : Q.degree = (n + 1 : ℕ) := degree_eq_of_le_of_coeff_ne_zero (degree_le_of_natDegree_le m.le) (by simp [m.top])
theorem map : Mon n (Q.map f) := ⟨natDegree_map_le.trans m.le, by simp [m.top]⟩
theorem coeff {i} (h : n < i) : Q.coeff i = if i = n + 1 then 1 else 0 := by
  split_ifs with e
  exacts [e ▸ m.top, natDegree_le_iff_coeff_eq_zero.1 m.le _ (by omega)]
theorem coeff_mod (P : R[X]) (i) (h : n < i) : (P %ₘ Q).coeff i = 0 := by
  nontriviality R
  exact (degree_lt_iff_coeff_zero _ _).1 ((degree_modByMonic_lt P m.monic).trans_eq m.degree) _ h
theorem mod_eq {P r : R[X]} (q) (h : ∀ i, n < i → r.coeff i = 0) (e : r + Q * q = P) : P %ₘ Q = r := by
  nontriviality R
  exact (div_modByMonic_unique q r m.monic ⟨e, m.degree ▸ (degree_lt_iff_coeff_zero _ _).2 h⟩).2
theorem poly_mod (P : R[X]) : poly (fun i : Fin (n + 1) => (P %ₘ Q).coeff i) = P %ₘ Q := poly_coeff (m.coeff_mod P)
theorem eq_poly : X ^ (n + 1) + poly (fun i : Fin (n + 1) => Q.coeff i) = Q := by
  ext i
  by_cases a : n < i
  · rw [m.coeff a, (mon_poly _).coeff a]
  · rw [coeff_add, coeff_X_pow, if_neg (by omega), zero_add]; exact coeff_poly _ ⟨i, by omega⟩
end Mon

variable (t) in
def orderPolyEval (y : Mat n R) (P : R[X]) : Mat n R := (Ot.of t).symm (aeval (Ot.of t y) P)
theorem orderPolyShift_eq (η y) : orderPolyShift t η y = orderPolyEval t (y - 1) (poly η) := by simp [orderPolyShift, orderPolyEval, poly, opow, ← Algebra.smul_def]
theorem orderEval_C (y r) : orderPolyEval t y (C r) = r • 1 := by simp [orderPolyEval, Algebra.algebraMap_eq_smul_one]
theorem orderPolyEval_add (y P Q) : orderPolyEval t y (P + Q) = orderPolyEval t y P + orderPolyEval t y Q := by simp [orderPolyEval]
theorem orderPolyEval_mul (y P Q) : orderPolyEval t y (P * Q) = triangularAlgebraMul t (orderPolyEval t y P) (orderPolyEval t y Q) := by simp [orderPolyEval, Ot.symm_mul]
theorem orderEval_X (y) : orderPolyEval t y X = y := by simp [orderPolyEval]
theorem orderEval_one (y) : orderPolyEval t y 1 = 1 := by simp [orderPolyEval]
@[elab_as_elim] theorem ind {Φ : R[X] → Prop} (P : R[X]) (c : ∀ r, Φ (C r)) (add : ∀ P Q, Φ P → Φ Q → Φ (P + Q))
    (x : ∀ P, Φ P → Φ (P * X)) : Φ P := P.induction_on c add fun _ _ h => by rw [pow_succ, ← mul_assoc]; exact x _ h
theorem map_orderPolyEval (y P) : (orderPolyEval t y P).map f = orderPolyEval (f ∘ t) (y.map f) (P.map f) := by
  induction P using ind with
  | c r => ext; simp [orderEval_C, Matrix.one_apply, apply_ite f]
  | add P Q a b => simp [orderPolyEval_add, Matrix.map_add, a, b]
  | x P a => simp [orderPolyEval_mul, orderEval_X, map_orderMul, a]
theorem Ends.sm_oev_of_ends (z : Ends c k t) (h : c + k ≤ n) (y P) : sm c k (orderPolyEval t y P) = orderPolyEval (blockParameter₂ c k t) (sm c k y) P := by
  induction P using ind with
  | c r => rw [orderEval_C, orderEval_C, ← submatrix_block_one h]; rfl
  | add P Q a b => rw [orderPolyEval_add, orderPolyEval_add, ← a, ← b]; rfl
  | x P a => simp only [orderPolyEval_mul, orderEval_X, sm_omul_of_ends h z, a]
theorem Ends.chart (z : Ends c k t) (h : c + k ≤ n) (η y) : sm c k (1 + orderPolyShift t η y) =
    1 + orderPolyShift (blockParameter₂ c k t) (fun i => (poly η %ₘ (toMat (blockParameter₂ c k t) (sm c k y) - 1).charpoly).coeff i) (sm c k y) := by
  show sm c k 1 + sm c k (orderPolyShift t η y) = _
  have (s : Fin k → R) (y) : toMat s y - 1 = toMat s (y - 1) := (((toMatLin s).map_sub y 1).trans (congrArg _ (toMat_one s))).symm
  rw [orderPolyShift_eq, orderPolyShift_eq, (mon_charpoly _).poly_mod, z.sm_oev_of_ends h, orderPolyEval, orderPolyEval, this, aeval_modByMonic_eq_self_of_root (Ot.aeval_charpoly ..), ← submatrix_block_one h]
  rfl

end ArtinAllFields.EF.RankInduction₂.Summands₂
