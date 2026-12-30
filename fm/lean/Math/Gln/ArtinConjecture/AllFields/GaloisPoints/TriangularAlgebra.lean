import Mathlib
noncomputable section
namespace ArtinAllFields.Gal
open Matrix Finset
variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (t : Fin n → R) (f : R →+* R')

abbrev Mat (n : ℕ) (R : Type) : Type := Matrix (Fin (n + 1)) (Fin (n + 1)) R

def wt (i k : Fin (n + 1)) : R := ∏ j : Fin n, if k.1 ≤ j.1 ∧ j.1 < i.1 then t j else 1
def cst (i m k : Fin (n + 1)) : R :=
  ∏ j : Fin n, if m.1 ≤ j.1 ∧ j.1 < i.1 ∧ j.1 < k.1 ∨ j.1 < m.1 ∧ i.1 ≤ j.1 ∧ k.1 ≤ j.1 then t j else 1
def triangularAlgebraMul (y y' : Mat n R) : Mat n R := of fun i k => ∑ m, cst t i m k * y i m * y' m k
def toMat (y : Mat n R) : Mat n R := of fun i k => wt t i k * y i k

theorem orderMul_apply (y y' : Mat n R) (i k) : triangularAlgebraMul t y y' i k = ∑ m, cst t i m k * y i m * y' m k := rfl
theorem toMat_apply (y : Mat n R) (i k) : toMat t y i k = wt t i k * y i k := rfl
theorem wt_of_le {i k : Fin (n + 1)} (h : i ≤ k) : wt t i k = 1 := prod_eq_one fun _ _ => if_neg (by omega)
theorem cst_of_btw {i m k : Fin (n + 1)} (h : i ≤ m ∧ m ≤ k ∨ k ≤ m ∧ m ≤ i) : cst t i m k = 1 :=
  prod_eq_one fun _ _ => if_neg (by omega)
@[simp] theorem wt_self (i) : wt t i i = 1 := wt_of_le t le_rfl
@[simp] theorem cst_left (i k) : cst t i i k = 1 := cst_of_btw t (by omega)
@[simp] theorem cst_right (i k) : cst t i k k = 1 := cst_of_btw t (by omega)
theorem cst_zero (i m k) : cst (0 : Fin n → R) i m k = if i ≤ m ∧ m ≤ k ∨ k ≤ m ∧ m ≤ i then 1 else 0 := by
  split_ifs with h
  · exact cst_of_btw _ h
  by_cases h' : m < i
  · exact prod_eq_zero (mem_univ ⟨m, by omega⟩) (if_pos (by dsimp only; omega))
  · exact prod_eq_zero (mem_univ ⟨m - 1, by omega⟩) (if_pos (by dsimp only; omega))
theorem cst_symm (i m k) : cst t i m k = cst t k m i := prod_congr rfl fun _ _ => if_congr (by omega) rfl rfl
theorem cst_assoc (i a b k) : cst t i a b * cst t i b k = cst t a b k * cst t i a k := by
  simp only [cst, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  split_ifs <;> first | ring1 | omega
theorem wt_mul (i m k) : wt t i m * wt t m k = cst t i m k * wt t i k := by
  simp only [cst, wt, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  split_ifs <;> first | ring1 | omega
theorem map_wt (i k) : f (wt t i k) = wt (f ∘ t) i k := by simp only [wt, map_prod, apply_ite f, map_one, Function.comp]
theorem map_cst (i m k) : f (cst t i m k) = cst (f ∘ t) i m k := by
  simp only [cst, map_prod, apply_ite f, map_one, Function.comp]

section
variable (x y z : Mat n R) (r : R)
theorem orderMul_assoc : triangularAlgebraMul t (triangularAlgebraMul t x y) z = triangularAlgebraMul t x (triangularAlgebraMul t y z) := by
  ext i k
  simp only [orderMul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by linear_combination x i a * y a b * z b k * cst_assoc t i a b k
@[simp] theorem one_orderMul : triangularAlgebraMul t 1 y = y := by ext; simp [orderMul_apply, one_apply]
@[simp] theorem orderMul_one : triangularAlgebraMul t y 1 = y := by ext; simp [orderMul_apply, one_apply]
@[simp] theorem zero_orderMul : triangularAlgebraMul t 0 y = 0 := by ext; simp [orderMul_apply]
@[simp] theorem orderMul_zero : triangularAlgebraMul t y 0 = 0 := by ext; simp [orderMul_apply]
theorem orderMul_add : triangularAlgebraMul t x (y + z) = triangularAlgebraMul t x y + triangularAlgebraMul t x z := by ext; simp [orderMul_apply, mul_add, sum_add_distrib]
theorem add_orderMul : triangularAlgebraMul t (x + y) z = triangularAlgebraMul t x z + triangularAlgebraMul t y z := by ext; simp [orderMul_apply, mul_add, add_mul, sum_add_distrib]
theorem smul_orderMul : triangularAlgebraMul t (r • x) y = r • triangularAlgebraMul t x y := by
  ext; simp only [orderMul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
theorem orderMul_smul : triangularAlgebraMul t x (r • y) = r • triangularAlgebraMul t x y := by
  ext; simp only [orderMul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
theorem orderMul_transpose : (triangularAlgebraMul t x y)ᵀ = triangularAlgebraMul t yᵀ xᵀ := by
  ext; simp only [orderMul_apply, transpose_apply]; exact sum_congr rfl fun _ _ => by rw [cst_symm]; ring
theorem map_orderMul : (triangularAlgebraMul t x y).map f = triangularAlgebraMul (f ∘ t) (x.map f) (y.map f) := by ext; simp [orderMul_apply, map_cst]
theorem map_toMat : (toMat t y).map f = toMat (f ∘ t) (y.map f) := by ext; simp [toMat_apply, map_wt]
@[simp] theorem toMat_one : toMat t 1 = 1 := by ext i k; rcases eq_or_ne i k with rfl | h <;> simp [toMat_apply, *]
theorem toMat_orderMul : toMat t (triangularAlgebraMul t x y) = toMat t x * toMat t y := by
  ext i k
  simp only [toMat_apply, orderMul_apply, Matrix.mul_apply, Finset.mul_sum]
  exact sum_congr rfl fun m _ => by linear_combination -x i m * y m k * wt_mul t i m k
end

def Ot (_t : Fin n → R) : Type := Mat n R
instance : Ring (Ot t) :=
  { (inferInstanceAs (AddCommGroup (Mat n R)) : AddCommGroup (Ot t)) with
    mul := triangularAlgebraMul t, one := (1 : Mat n R), mul_assoc := orderMul_assoc t, one_mul := one_orderMul t, mul_one := orderMul_one t
    zero_mul := zero_orderMul t, mul_zero := orderMul_zero t, left_distrib := orderMul_add t, right_distrib := add_orderMul t }
instance : Algebra R (Ot t) :=
  letI : Module R (Ot t) := inferInstanceAs (Module R (Mat n R))
  .ofModule (fun r x y => smul_orderMul t x y r) fun r x y => orderMul_smul t x y r
def Ot.of : Mat n R ≃ₗ[R] Ot t :=
  { toFun y := y, invFun y := y, map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }
instance : Module.Finite R (Ot t) := .equiv (Ot.of t)
instance : Module.Free R (Ot t) := .of_equiv (Ot.of t)
@[simp] theorem Ot.of_algebraMul (x y) : Ot.of t (triangularAlgebraMul t x y) = Ot.of t x * Ot.of t y := rfl
@[simp] theorem Ot.of_one : Ot.of t 1 = 1 := rfl
theorem Ot.symm_mul (x y) : (Ot.of t).symm (x * y) = triangularAlgebraMul t ((Ot.of t).symm x) ((Ot.of t).symm y) := rfl
@[simp] theorem Ot.symm_one : (Ot.of t).symm 1 = 1 := rfl
def toMatLin : Mat n R →ₗ[R] Mat n R :=
  ⟨⟨toMat t, fun _ _ => by ext; simp [toMat_apply, mul_add]⟩, fun _ _ => by ext; simp [toMat_apply, mul_left_comm]⟩
def Ot.mat : Ot t →ₐ[R] Mat n R := .ofLinearMap (toMatLin t ∘ₗ (Ot.of t).symm.toLinearMap) (toMat_one t) (toMat_orderMul t)
@[simp] theorem Ot.mat_of (y) : Ot.mat t (Ot.of t y) = toMat t y := rfl

def opow (y : Mat n R) (i : ℕ) : Mat n R := (Ot.of t).symm (Ot.of t y ^ i)
@[simp] theorem Ot.of_opow (y i) : Ot.of t (opow t y i) = Ot.of t y ^ i := rfl
@[simp] theorem opow_zero (y) : opow t y 0 = 1 := by simp [opow]
theorem opow_succ (y i) : opow t y (i + 1) = triangularAlgebraMul t (opow t y i) y := by simp [opow, pow_succ, Ot.symm_mul]
theorem map_opow (y i) : (opow t y i).map f = opow (f ∘ t) (y.map f) i := by
  induction i <;> simp [opow_succ, map_orderMul, *]
def orderPolyShift (η : Fin (n + 1) → R) (y : Mat n R) : Mat n R := ∑ i, η i • opow t (y - 1) i
theorem map_orderPolyShift (η y) : (orderPolyShift t η y).map f = orderPolyShift (f ∘ t) (f ∘ η) (y.map f) := by
  have : y.map f - 1 = (y - 1).map f := by simp [Matrix.map_sub]
  ext; simp [orderPolyShift, this, ← map_opow, Matrix.sum_apply]
def uinv (y : Mat n R) : Mat n R := orderPolyShift t (fun i => (-1) ^ i.1) y
theorem map_unipotentInverse (y) : (uinv t y).map f = uinv (f ∘ t) (y.map f) := by simp [uinv, map_orderPolyShift, Function.comp_def]
def algebraCommutator (x y : Mat n R) : Mat n R := triangularAlgebraMul t x y - triangularAlgebraMul t y x

section ddet
open Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι R) (s : R)
def detDifferenceQuotient : R := (of fun i k => C (A i k) + X * C (B i k)).det.divX.eval s
theorem det_add_smul : (A + s • B).det = A.det + s * detDifferenceQuotient A B s := by
  have h (s : R) : (of fun i k => C (A i k) + X * C (B i k)).det.eval s = (A + s • B).det := by
    rw [← coe_evalRingHom, RingHom.map_det]; congr 1; ext; simp [mul_comm s]
  rw [← h, ← X_mul_divX_add (det _), coeff_zero_eq_eval_zero, h, eval_add, eval_mul, eval_X, eval_C, zero_smul, add_zero, add_comm]
  rfl
theorem map_ddet_eq_ddet_map : f (detDifferenceQuotient A B s) = detDifferenceQuotient (A.map f) (B.map f) (f s) := by
  have h (P : R[X]) : P.divX.map f = (P.map f).divX := by ext; simp
  rw [detDifferenceQuotient, detDifferenceQuotient, ← eval_map_apply, h, ← coe_mapRingHom, RingHom.map_det]
  congr 3; ext1; simp
end ddet

def blk (j : Fin n) (y : Mat n R) : Matrix {i : Fin (n + 1) // j.1 < i.1} {i : Fin (n + 1) // j.1 < i.1} R :=
  of fun i k => toMat t y i k
def minor (j : Fin n) (y : Mat n R) : R := (blk t j y).det
def cross (j : Fin n) (y y' : Mat n R) : Matrix {i : Fin (n + 1) // j.1 < i.1} {i : Fin (n + 1) // j.1 < i.1} R :=
  of fun i k => ∑ m : {m : Fin (n + 1) // ¬ j.1 < m.1}, wt (Function.update t j 1) i m * y i m * y' m k
def defect (j : Fin n) (y y' : Mat n R) : R := detDifferenceQuotient (blk t j y * blk t j y') (cross t j y y') (t j)

theorem wt_update {j : Fin n} {i m : Fin (n + 1)} (h : m.1 ≤ j.1 ∧ j.1 < i.1) :
    wt t i m = t j * wt (Function.update t j 1) i m := by
  simp only [wt, ← mul_prod_erase _ _ (mem_univ j), if_pos h, Function.update_self, one_mul]
  exact congrArg _ (prod_congr rfl fun a ha => by rw [Function.update_of_ne (ne_of_mem_erase ha)])
theorem minor_algebraMul_eq_mul_add_defect (j y y') : minor t j (triangularAlgebraMul t y y') = minor t j y * minor t j y' + t j * defect t j y y' := by
  simp only [minor, defect, ← det_mul, ← det_add_smul]
  congr 1; ext i k
  simp only [blk, cross, of_apply, toMat_orderMul, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Fintype.sum_subtype_add_sum_subtype fun m : Fin (n + 1) => j.1 < m.1]
  refine congrArg _ (sum_congr rfl fun m _ => ?_)
  rw [toMat_apply, toMat_apply, wt_update t ⟨not_lt.1 m.2, i.2⟩, wt_of_le t (i := m) (by have := m.2; have := k.2; omega)]; ring
@[simp] theorem minor_one (j) : minor t j 1 = 1 := by
  rw [minor, show blk t j 1 = 1 by ext; simp [blk, one_apply, Subtype.ext_iff], det_one]
theorem map_blk (j y) : (blk t j y).map f = blk (f ∘ t) j (y.map f) := by ext; simp [blk, ← map_toMat]
theorem map_minor (j y) : f (minor t j y) = minor (f ∘ t) j (y.map f) := by simp [minor, RingHom.map_det, map_blk]
theorem map_defect (j y y') : f (defect t j y y') = defect (f ∘ t) j (y.map f) (y'.map f) := by
  simp only [defect, map_ddet_eq_ddet_map, Matrix.map_mul, map_blk]
  congr 1; ext; simp [cross, map_wt, Function.comp_update]

@[ext] structure El (n : ℕ) (R : Type) where
  y : Mat n R
  e : Fin n → R
instance : One (El n R) := ⟨⟨1, 0⟩⟩
@[simp] theorem El.one_y : (1 : El n R).y = 1 := rfl
@[simp] theorem El.one_e : (1 : El n R).e = 0 := rfl
@[simps] def El.map {R R' : Type} (f : R → R') (g : El n R) : El n R' := ⟨g.y.map f, f ∘ g.e⟩
def El.a (g : El n R) (j : Fin n) : R := minor t j g.y - t j * g.e j
def groupLaw₂ (g h : El n R) : El n R := ⟨triangularAlgebraMul t g.y h.y, fun j =>
  defect t j g.y h.y + minor t j g.y * h.e j + g.e j * minor t j h.y - t j * g.e j * h.e j⟩
@[simp] theorem groupMul_y_eq_algebraMul (g h) : (groupLaw₂ t g h).y = triangularAlgebraMul t g.y h.y := rfl
@[simp] theorem a_groupMul (g h j) : (groupLaw₂ t g h).a t j = g.a t j * h.a t j := by simp only [El.a, groupLaw₂, minor_algebraMul_eq_mul_add_defect]; ring
@[simp] theorem a_one (j) : (1 : El n R).a t j = 1 := by simp [El.a]
theorem map_groupMul (g h) : (groupLaw₂ t g h).map f = groupLaw₂ (f ∘ t) (g.map f) (h.map f) :=
  El.ext (map_orderMul ..) (funext fun j => by simp [groupLaw₂, map_defect, map_minor])
@[simp] theorem El.map_one : (1 : El n R).map f = 1 := El.ext (by simp) (funext fun _ => by simp)

theorem El.ext_a [IsDomain R] (ht : ∀ j, t j ≠ 0) {g h : El n R} (e : g.y = h.y) (ea : ∀ j, g.a t j = h.a t j) : g = h :=
  El.ext e (funext fun j => by simpa [El.a, e, ht j] using ea j)
theorem exists_generic : ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (f : D →+* R) (s : Fin n → D),
    (∀ j, s j ≠ 0) ∧ f ∘ s = t ∧ Function.Surjective f ∧ Function.Surjective (El.map (n := n) f) :=
  ⟨MvPolynomial R ℤ, inferInstance, inferInstance, MvPolynomial.counit R, fun j => .X (t j), fun _ => MvPolynomial.X_ne_zero _,
    by ext; simp, MvPolynomial.counit_surjective R, fun g => ⟨g.map .X, by ext <;> simp⟩⟩
theorem groupMul_assoc (g h k) : groupLaw₂ t (groupLaw₂ t g h) k = groupLaw₂ t g (groupLaw₂ t h k) := by
  obtain ⟨D, _, _, f, s, hs, rfl, -, H⟩ := exists_generic t
  obtain ⟨g, rfl⟩ := H g; obtain ⟨h, rfl⟩ := H h; obtain ⟨k, rfl⟩ := H k
  simp only [← map_groupMul]
  exact congrArg _ (El.ext_a s hs (by simp [orderMul_assoc]) (by simp [mul_assoc]))
@[simp] theorem one_groupMul (g) : groupLaw₂ t 1 g = g := by
  obtain ⟨D, _, _, f, s, hs, rfl, -, H⟩ := exists_generic t
  obtain ⟨g, rfl⟩ := H g
  rw [← El.map_one f, ← map_groupMul]
  exact congrArg _ (El.ext_a s hs (by simp) (by simp))
@[simp] theorem groupMul_one (g) : groupLaw₂ t g 1 = g := by
  obtain ⟨D, _, _, f, s, hs, rfl, -, H⟩ := exists_generic t
  obtain ⟨g, rfl⟩ := H g
  rw [← El.map_one f, ← map_groupMul]
  exact congrArg _ (El.ext_a s hs (by simp) (by simp))

def TriangularMonoid (_t : Fin n → R) : Type := El n R
instance : Monoid (TriangularMonoid t) where
  mul := groupLaw₂ t
  one := (1 : El n R)
  mul_assoc := groupMul_assoc t
  one_mul := one_groupMul t
  mul_one := groupMul_one t
def TriangularMonoid.of : El n R ≃ TriangularMonoid t := ⟨fun g => g, fun g => g, fun _ => rfl, fun _ => rfl⟩
@[simp] theorem TriangularMonoid.of_groupMul (g h) : TriangularMonoid.of t (groupLaw₂ t g h) = TriangularMonoid.of t g * TriangularMonoid.of t h := rfl
@[simp] theorem TriangularMonoid.of_one : TriangularMonoid.of t 1 = 1 := rfl

def unipotentConj (k : Mat n R) (g : El n R) : El n R := groupLaw₂ t (groupLaw₂ t ⟨uinv t k, 0⟩ g) ⟨k, 0⟩
theorem map_uconj (k g) : (unipotentConj t k g).map f = unipotentConj (f ∘ t) (k.map f) (g.map f) := by
  have (y : Mat n R) : El.map f ⟨y, 0⟩ = ⟨y.map f, 0⟩ := El.ext rfl (funext fun _ => by simp)
  simp only [unipotentConj, map_groupMul, this, map_unipotentInverse]

def Out (up : Bool) (i k : Fin (n + 1)) : Prop := if up then k < i else i < k
instance (up : Bool) (i k : Fin (n + 1)) : Decidable (Out up i k) := by unfold Out; infer_instance
variable (n R) in
def tri (up : Bool) : Submodule R (Mat n R) where
  carrier := {y | ∀ i k, Out up i k → y i k = 0}
  zero_mem' _ _ _ := rfl
  add_mem' a b i k h := by simp [a i k h, b i k h]
  smul_mem' r _ a i k h := by simp [a i k h]
theorem mem_tri {up} {y : Mat n R} : y ∈ tri n R up ↔ ∀ i k, Out up i k → y i k = 0 := .rfl
def IsUni (up : Bool) (y : Mat n R) : Prop := y ∈ tri n R up ∧ ∀ i, y i i = 1

theorem triangularAlgebraMul_eq_mul_of_triangular {up} {x y : Mat n R} (hx : x ∈ tri n R up) (hy : y ∈ tri n R up) : triangularAlgebraMul t x y = x * y := by
  ext i k
  rw [orderMul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun m _ => ?_
  by_cases a : Out up i m; · simp [hx _ _ a]
  by_cases b : Out up m k; · simp [hy _ _ b]
  rw [cst_of_btw, one_mul]
  cases up <;> simp_all [Out]

end ArtinAllFields.Gal
