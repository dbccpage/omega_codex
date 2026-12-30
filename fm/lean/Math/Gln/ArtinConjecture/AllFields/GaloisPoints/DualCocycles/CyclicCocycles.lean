import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
noncomputable section
namespace ArtinAllFields.Gal.Det
open Finset
variable {n : ℕ} {A R R' : Type} [CommRing A] [CommRing R] [CommRing R'] [Algebra A R]

theorem triangularAlgebraMul_zero_apply_diag (x y : Mat n R) (i) : triangularAlgebraMul 0 x y i i = x i i * y i i := by
  rw [orderMul_apply, Fintype.sum_eq_single i fun m h => by rw [cst_zero, if_neg (by omega)]; simp]; simp
theorem triangularAlgebraMul_zero_apply_adjacent (x y : Mat n R) {i l : Fin (n + 1)} (h : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) :
    triangularAlgebraMul 0 x y i l = x i i * y i l + x i l * y l l := by
  rw [orderMul_apply, Fintype.sum_eq_add i l (by omega) fun m h => by rw [cst_zero, if_neg (by omega)]; simp]; simp

def MatrixVectorAlgebra (n : ℕ) (R : Type) : Type := Mat n R × (Fin n → R)
namespace MatrixVectorAlgebra
section
variable {R R' : Type}
def mk (y : Mat n R) (u : Fin n → R) : MatrixVectorAlgebra n R := (y, u)
def y (a : MatrixVectorAlgebra n R) : Mat n R := a.1
def u (a : MatrixVectorAlgebra n R) : Fin n → R := a.2
@[simp] theorem mk_y (y : Mat n R) (u) : (mk y u).y = y := rfl
@[simp] theorem mk_u (y : Mat n R) (u) : (mk y u).u = u := rfl
@[ext] theorem ext {a b : MatrixVectorAlgebra n R} (h : a.y = b.y) (h' : ∀ j, a.u j = b.u j) : a = b := Prod.ext h (funext h')
def map (f : R → R') (a : MatrixVectorAlgebra n R) : MatrixVectorAlgebra n R' := mk (a.y.map f) fun j => f (a.u j)
@[simp] theorem map_y (f : R → R') (a : MatrixVectorAlgebra n R) : (a.map f).y = a.y.map f := rfl
@[simp] theorem map_u (f : R → R') (a : MatrixVectorAlgebra n R) (j) : (a.map f).u j = f (a.u j) := rfl
end
instance instAddCommGroup : AddCommGroup (MatrixVectorAlgebra n R) := inferInstanceAs (AddCommGroup (Mat n R × (Fin n → R)))
instance instModule : Module A (MatrixVectorAlgebra n R) := inferInstanceAs (Module A (Mat n R × (Fin n → R)))
instance instOne : One (MatrixVectorAlgebra n R) := ⟨mk 1 0⟩
instance instMul : Mul (MatrixVectorAlgebra n R) := ⟨fun a b => mk (triangularAlgebraMul 0 a.y b.y) fun j =>
  a.y j.succ j.castSucc * b.y j.castSucc j.succ + a.y j.succ j.succ * b.u j + a.u j * b.y j.succ j.succ⟩
variable (a b : MatrixVectorAlgebra n R)
@[simp] theorem zero_y : (0 : MatrixVectorAlgebra n R).y = 0 := rfl
@[simp] theorem zero_u : (0 : MatrixVectorAlgebra n R).u = 0 := rfl
@[simp] theorem one_y : (1 : MatrixVectorAlgebra n R).y = 1 := rfl
@[simp] theorem one_u : (1 : MatrixVectorAlgebra n R).u = 0 := rfl
@[simp] theorem add_y : (a + b).y = a.y + b.y := rfl
@[simp] theorem add_u : (a + b).u = a.u + b.u := rfl
@[simp] theorem sub_y : (a - b).y = a.y - b.y := rfl
@[simp] theorem sub_u : (a - b).u = a.u - b.u := rfl
@[simp] theorem neg_y : (-a).y = -a.y := rfl
@[simp] theorem neg_u : (-a).u = -a.u := rfl
@[simp] theorem smul_y (r : A) : (r • a).y = r • a.y := rfl
@[simp] theorem smul_u (r : A) : (r • a).u = r • a.u := rfl
@[simp] theorem mul_y : (a * b).y = triangularAlgebraMul 0 a.y b.y := rfl
@[simp] theorem mul_u (j) : (a * b).u j =
  a.y j.succ j.castSucc * b.y j.castSucc j.succ + a.y j.succ j.succ * b.u j + a.u j * b.y j.succ j.succ := rfl
instance instRing : Ring (MatrixVectorAlgebra n R) where
  mul_assoc a b c := ext (orderMul_assoc ..) fun j => by
    simp only [mul_u, mul_y, triangularAlgebraMul_zero_apply_diag, triangularAlgebraMul_zero_apply_adjacent _ _ (i := j.succ) (l := j.castSucc) (.inr rfl),
      triangularAlgebraMul_zero_apply_adjacent _ _ (l := j.succ) (i := j.castSucc) (.inl rfl)]; ring
  one_mul a := ext (by simp) fun j => by simp [(Fin.castSucc_lt_succ (i := j)).ne']
  mul_one a := ext (by simp) fun j => by simp [(Fin.castSucc_lt_succ (i := j)).ne]
  zero_mul a := by ext1 <;> simp
  mul_zero a := by ext1 <;> simp
  left_distrib a b c := ext (orderMul_add ..) fun j => by simp; ring
  right_distrib a b c := ext (add_orderMul ..) fun j => by simp; ring
instance instIsScalarTower : IsScalarTower A R (MatrixVectorAlgebra n R) := ⟨fun _ _ _ => by ext1 <;> simp⟩
instance instAlgebra : Algebra A (MatrixVectorAlgebra n R) := .ofModule
  (fun r a b => ext (by simpa using smul_orderMul 0 a.y b.y (algebraMap A R r)) (by simp))
  fun r a b => ext (by simpa using orderMul_smul 0 a.y b.y (algebraMap A R r)) (by simp)
def equiv : (Mat n R × (Fin n → R)) ≃ₗ[R] MatrixVectorAlgebra n R :=
  { toFun a := mk a.1 a.2, invFun a := (a.y, a.u), map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }
instance instFinite : Module.Finite R (MatrixVectorAlgebra n R) := .equiv equiv
@[simps] def yL : MatrixVectorAlgebra n R →ₗ[R] Mat n R := ⟨⟨y, add_y⟩, fun _ _ => rfl⟩
@[simps] def uL : MatrixVectorAlgebra n R →ₗ[R] Fin n → R := ⟨⟨u, add_u⟩, fun _ _ => rfl⟩
def toTriangularAlgebra : MatrixVectorAlgebra n R →ₐ[R] Ot (0 : Fin n → R) := .ofLinearMap ((Ot.of 0).toLinearMap ∘ₗ yL) rfl fun _ _ => rfl
theorem toOt_eq_of : toTriangularAlgebra a = Ot.of 0 a.y := rfl
@[simp] theorem sum_y {ι : Type} (s : Finset ι) (f : ι → MatrixVectorAlgebra n R) : (∑ i ∈ s, f i).y = ∑ i ∈ s, (f i).y := map_sum yL f s
@[simp] theorem sum_u {ι : Type} (s : Finset ι) (f : ι → MatrixVectorAlgebra n R) : (∑ i ∈ s, f i).u = ∑ i ∈ s, (f i).u := map_sum uL f s
theorem pow_y (i : ℕ) : (a ^ i).y = opow 0 a.y i := by induction i <;> simp [pow_succ, opow_succ, *]
theorem finrank_eq {k : Type} [Field k] : Module.finrank k (MatrixVectorAlgebra n k) = (n + 1) ^ 2 + n := by
  rw [← equiv.finrank_eq]; simp [Module.finrank_matrix, sq]
theorem central {a : MatrixVectorAlgebra n R} (h : a.y = 0) (b : MatrixVectorAlgebra n R) : a * b = b * a := by ext1 <;> simp [h, mul_comm]

def poly (η : Fin (n + 1) → R) (a : MatrixVectorAlgebra n R) : MatrixVectorAlgebra n R := ∑ i, η i • (a - 1) ^ i.1
theorem poly_y (η) : (poly η a).y = orderPolyShift 0 η a.y := by simp [poly, orderPolyShift, pow_y]

def e (i l : Fin (n + 1)) : MatrixVectorAlgebra n R := mk (Matrix.single i l 1) 0
def z (j : Fin n) : MatrixVectorAlgebra n R := mk 0 (Pi.single j 1)
@[simp] theorem z_y (j) : (z j : MatrixVectorAlgebra n R).y = 0 := rfl
theorem eq_sum : a = ∑ i, ∑ l, a.y i l • e i l + ∑ j, a.u j • z j := by
  ext1
  · simpa [e] using Matrix.matrix_eq_sum_single a.y
  · simp [e, z, Pi.single_apply]
theorem e_mul_y (i m l) : (e i m * e m l : MatrixVectorAlgebra n R).y = Matrix.single i l (cst 0 i m l) := by
  ext a c
  rw [mul_y, orderMul_apply, Fintype.sum_eq_single m fun x h => by simp [e, h.symm]]
  by_cases h : i = a <;> by_cases h' : l = c <;> simp [e, h, h']
theorem e_mul_u (i m m' l) (j : Fin n) : (e i m * e m' l : MatrixVectorAlgebra n R).u j =
    if (i = j.succ ∧ m = j.castSucc) ∧ m' = j.castSucc ∧ l = j.succ then 1 else 0 := by
  simp only [mul_u, e, mk_y, mk_u, Pi.zero_apply, mul_zero, zero_mul, add_zero, Matrix.single_apply, ite_zero_mul_ite_zero, mul_one]
theorem e_mul {i m l : Fin (n + 1)} (h : i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i) : (e i m * e m l : MatrixVectorAlgebra n R) = e i l :=
  ext (by rw [e_mul_y, cst_of_btw _ h]; rfl) fun j => (e_mul_u ..).trans (if_neg (by
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega))
theorem e_mul_ne {i m m' l : Fin (n + 1)} (h : m ≠ m') : (e i m * e m' l : MatrixVectorAlgebra n R) = 0 := by
  refine ext (Matrix.ext fun a c => ?_) fun j => (e_mul_u ..).trans (if_neg fun a => h (a.1.2.trans a.2.1.symm))
  rw [mul_y, orderMul_apply]
  refine sum_eq_zero fun x _ => ?_
  rcases eq_or_ne m x with rfl | a <;> simp [e, h.symm, *]
@[simp] theorem e_left (i l) : (e i i * e i l : MatrixVectorAlgebra n R) = e i l := e_mul (by omega)
@[simp] theorem e_right (i l) : (e i l * e l l : MatrixVectorAlgebra n R) = e i l := e_mul (by omega)
theorem e_mul_out {i m l : Fin (n + 1)} (h : ¬ (i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i)) : (e i m * e m l : MatrixVectorAlgebra n R).y = 0 := by
  rw [e_mul_y, cst_zero, if_neg h, Matrix.single_zero]
theorem z_eq (j : Fin n) : (z j : MatrixVectorAlgebra n R) = e j.succ j.castSucc * e j.castSucc j.succ - e j.castSucc j.succ * e j.succ j.castSucc := by
  have := Fin.castSucc_lt_succ (i := j)
  refine ext (by rw [sub_y, e_mul_out (by omega), e_mul_out (by omega)]; simp) fun a => ?_
  simp only [sub_u, Pi.sub_apply, e_mul_u, z, mk_u, Pi.single_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | simp

theorem mem_of_z {W : Submodule R (MatrixVectorAlgebra n R)} (h : ∀ j, z j ∈ W) {a : MatrixVectorAlgebra n R} (ha : a.y = 0) : a ∈ W := by
  rw [a.eq_sum]; simpa [ha] using W.sum_mem fun j (_ : j ∈ univ) => W.smul_mem (a.u j) (h j)
theorem dual_ext {f : MatrixVectorAlgebra n R →ₗ[R] R} (h : ∀ i l, f (e i l) = 0) (h' : ∀ j, f (z j) = 0) : f = 0 :=
  LinearMap.ext fun a => by rw [a.eq_sum]; simp [h, h']

theorem eq_top {W : Submodule R (MatrixVectorAlgebra n R)} (hm : W * W ≤ W) (h : W.map yL = ⊤) : W = ⊤ := by
  have H (a : MatrixVectorAlgebra n R) : ∃ c : MatrixVectorAlgebra n R, c.y = 0 ∧ a + c ∈ W := by
    obtain ⟨b, hb, e⟩ := h.ge (Submodule.mem_top (x := a.y))
    exact ⟨b - a, sub_eq_zero.2 e, by simpa using hb⟩
  refine top_unique fun a _ => ?_
  obtain ⟨c, hc, m⟩ := H a
  refine (W.add_mem_iff_left (mem_of_z (fun j => ?_) hc)).1 m
  obtain ⟨c, hc, m⟩ := H (e j.succ j.castSucc)
  obtain ⟨d, hd, m'⟩ := H (e j.castSucc j.succ)
  convert W.sub_mem (hm (Submodule.mul_mem_mul m m')) (hm (Submodule.mul_mem_mul m' m)) using 1
  simp only [mul_add, add_mul, central hc (e _ _), central hd, z_eq]; abel

theorem trace_ext {f : MatrixVectorAlgebra n R →ₗ[R] R} (h : ∀ a b, f (a * b) = f (b * a)) (h0 : ∀ i, f (e i i) = 0) : f = 0 := by
  refine dual_ext (fun i l => ?_) fun j => by rw [z_eq, map_sub, h, sub_self]
  rcases eq_or_ne l i with rfl | a
  · exact h0 _
  · simpa [e_mul_ne a] using h (e i i) (e i l)

theorem cyclic_ext {ω : MatrixVectorAlgebra n R →ₗ[R] MatrixVectorAlgebra n R →ₗ[R] R} (h : ∀ a b c, ω (a * b) c = ω a (b * c) + ω b (c * a))
    (h1 : ∀ a, ω a 1 = 0) (hz : ∀ a c, c.y = 0 → ω a c = 0) (hd : ∀ i l, i ≠ l → ω (e i i) (e i l) = 0)
    (hj : ∀ j : Fin n, ω (e j.succ j.castSucc) (e j.castSucc j.succ) = 0) : ω = 0 := by
  have sk {a b} (e : ω a b = 0) : ω b a = 0 := by simpa [h1, e] using (h a b 1).symm
  have d (i) : ω (e i i) = 0 := by
    refine dual_ext (fun a c => ?_) fun j => hz _ _ rfl
    have H := h (e i i) (e i i) (e a c)
    rcases eq_or_ne i a with rfl | x <;> rcases eq_or_ne i c with rfl | y
    · simpa using H
    · exact hd _ _ y
    · simpa [e_mul_ne x, hd a i x.symm] using (h (e i i) (e a a) (e a i)).symm
    · simpa [e_mul_ne x, e_mul_ne y.symm] using H
  have o {i l : Fin (n + 1)} (x : l < i) : ω (e i l) (e l i) = 0 := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt x)
    have := Fin.castSucc_lt_succ (i := j)
    rcases (Fin.le_castSucc_iff.2 x).eq_or_lt with rfl | y
    · exact hj j
    rw [← e_mul (i := j.succ) (m := j.castSucc) (by omega), h, hz _ _ (e_mul_out (by omega)), hz _ _ (e_mul_out (by omega)), add_zero]
  have H (i l) : ω (e i l) = 0 := by
    refine dual_ext (fun a c => ?_) fun j => hz _ _ rfl
    rcases ne_or_eq l a with x | rfl
    · simpa [d, e_mul_ne x] using h (e i l) (e l l) (e a c)
    rcases ne_or_eq i c with x | rfl
    · simpa [d, e_mul_ne x.symm] using h (e i i) (e i l) (e l c)
    rcases lt_trichotomy i l with x | rfl | x
    exacts [sk (o x), by simp [d], o x]
  exact LinearMap.ext fun a => dual_ext (fun i l => sk (by simp [H])) fun j => hz _ _ rfl

open TrivSqZeroExt
def du : MatrixVectorAlgebra n (DualNumber R) := mk (.of fun i l => inl (a.y i l) + inr (b.y i l)) fun j => inl (a.u j) + inr (b.u j)
@[simp] theorem dualElement_y (i l) : (du a b).y i l = inl (a.y i l) + inr (b.y i l) := rfl
@[simp] theorem du_u_eq_inl_add_inr (j) : (du a b).u j = inl (a.u j) + inr (b.u j) := rfl
@[simp] theorem du_map_fst : (du a b).map fst = a := by ext <;> simp
@[simp] theorem du_map_snd : (du a b).map snd = b := by ext <;> simp
theorem eq_dualElement (a : MatrixVectorAlgebra n (DualNumber R)) : a = du (a.map fst) (a.map snd) := by ext <;> simp
theorem dualElement_mul (c d) : du a b * du c d = du (a * c) (b * c + a * d) := by
  refine ext (Matrix.ext fun i l => ?_) fun j => TrivSqZeroExt.ext (by simp) (by simp; ring)
  simp only [mul_y, dualElement_y, add_y, Matrix.add_apply, orderMul_apply, ← sum_add_distrib, inl_sum, inr_sum, cst_zero]
  refine sum_congr rfl fun m _ => ?_
  split_ifs
  · exact TrivSqZeroExt.ext (by simp) (by simp; ring)
  · simp
theorem dualElement_one_zero : du (1 : MatrixVectorAlgebra n R) 0 = 1 :=
  ext (Matrix.ext fun i l => by by_cases h : i = l <;> simp [h]) (by simp)
theorem du_sub_one_eq : du a b - 1 = du (a - 1) b := by rw [← dualElement_one_zero]; ext <;> simp
theorem poly_inr (η : Fin (n + 1) → R) : poly (fun i => inr (η i)) (du a b) = du 0 (poly η a) := by
  have (i : ℕ) : ∃ c, du (a - 1) b ^ i = du ((a - 1) ^ i) c := by
    induction i with
    | zero => exact ⟨0, by simp [dualElement_one_zero]⟩
    | succ i h => obtain ⟨c, h⟩ := h; exact ⟨_, by rw [pow_succ, pow_succ, h, dualElement_mul]⟩
  choose c h using this
  simp only [poly, du_sub_one_eq, h]
  ext <;> simp [Matrix.sum_apply, fst_sum, snd_sum]
theorem poly_inl (η : Fin (n + 1) → R) :
    poly (fun i => inl (η i)) (du a (b * a - a * b)) = du (poly η a) (b * poly η a - poly η a * b) := by
  have h (i : ℕ) : du (a - 1) (b * a - a * b) ^ i = du ((a - 1) ^ i) (b * (a - 1) ^ i - (a - 1) ^ i * b) := by
    induction i with
    | zero => simp [dualElement_one_zero]
    | succ i h => rw [pow_succ, pow_succ, h, dualElement_mul]; congr 1; noncomm_ring
  simp only [poly, du_sub_one_eq, h, mul_sum, sum_mul, ← sum_sub_distrib, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  ext <;> simp [Matrix.sum_apply, fst_sum, snd_sum, -sub_y, -sub_u]

end MatrixVectorAlgebra
end ArtinAllFields.Gal.Det
