import Mathlib
open Matrix Function Filter Topology Finset
namespace ArtinSoluble.L.Crys.CrystallineAscent
variable {R V m n P : Type} [CommRing R] [AddCommGroup V] [Module R V] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype P] [DecidableEq P]

def form (D : Finset n → R) (Z : n → R × R) : R := ∑ J, D J * ∏ i, if i ∈ J then (Z i).1 else (Z i).2

abbrev snoc {α : Type} (Z : m → α) (x : α) : m ⊕ Unit → α := Sum.elim Z fun _ => x

theorem form_det (u : R) (F S : n → n → R) (Z) : form (fun J => u * (of (J.piecewise F S)).det) Z =
    u * (of fun i j => (Z i).1 * F i j + (Z i).2 * S i j).det := by
  have := (detRowAlternating (n := n) (R := R)).toMultilinearMap.map_add_univ (fun i => (Z i).1 • F i) fun i => (Z i).2 • S i
  refine .trans ?_ (congrArg (u * ·) this.symm)
  rw [form, Finset.mul_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [mul_assoc, mul_comm (det _), ← det_mul_column]
  refine congrArg (u * det ·) (funext₂ fun i j => ?_)
  by_cases h : i ∈ J <;> simp [h]

theorem exists_normal {Y : Submodule R V} (f s : n → V →ₗ[R] R) {h : n → V} (y : ∀ j, h j ∈ Y) {D : Finset n → R} {u}
    (e : ∀ J, D J = u * (of fun i j => J.piecewise f s i (h j)).det) {J} (un : IsUnit (D J)) : ∃ g : n → V, (∀ j, g j ∈ Y) ∧
      (∀ i j, J.piecewise f s i (g j) = (1 : Matrix n n R) i j) ∧
      ∀ Z, form D Z = D J * (of fun i j => (Z i).1 * f i (g j) + (Z i).2 * s i (g j)).det := by
  rw [e] at un ⊢
  obtain ⟨N, hN⟩ := ((isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right un)).exists_right_inv
  have key (φ : n → V →ₗ[R] R) : (of fun i j => φ i (∑ k, N k j • h k)) = (of fun i j => φ i (h j)) * N := by
    ext; simp [mul_apply, mul_comm]
  refine ⟨_, fun j => sum_mem fun k _ => Y.smul_mem _ (y k), congrFun₂ ((key _).trans hN), fun Z => ?_⟩
  have : D = fun J => u * (of (J.piecewise (fun i j => f i (h j)) fun i j => s i (h j))).det := funext fun J => by
    rw [e]; congr 3; ext i j; by_cases h : i ∈ J <;> simp [h]
  have k := key fun i => (Z i).1 • f i + (Z i).2 • s i
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at k
  rw [this, form_det, k, det_mul_comm, mul_assoc, ← det_mul, ← mul_assoc, hN, one_mul]

theorem form_sub (D : Finset n → R) (Z) (e : m ↪ n) (h : ∀ i ∉ Set.range e, Z i = (0, 1)) : form (fun J => D (J.map e)) (Z ∘ e) = form D Z := by
  refine Fintype.sum_of_injective (Finset.map e) (Finset.map_injective e) _ _ (fun J n => ?_) fun J => congrArg _ ?_
  · obtain ⟨i, a, b⟩ := not_subset.1 fun le : J ⊆ univ.map e => n ((subset_map_iff.1 le).imp fun _ h => h.2.symm)
    rw [prod_eq_zero (mem_univ i) (by simp [a, h i (by simpa using b)]), mul_zero]
  · exact Fintype.prod_of_injective e e.injective _ _ (fun i n => by rw [h i n, if_neg (by simp_all)]) (by simp)

theorem det_border (M : Matrix m m R) (c : Matrix m Unit R) (r : Matrix Unit m R) (z) :
    (fromBlocks M c r z).det = (M.det • z - r * (M.adjugate * c)) () () := by
  have key {R : Type} [CommRing R] (M : Matrix m m R) (c : Matrix m Unit R) (r : Matrix Unit m R) (z) :
      M.det * (fromBlocks M c r z).det = M.det * (M.det • z - r * (M.adjugate * c)) () () := by
    have : fromBlocks M c r z * fromBlocks 1 (-(M.adjugate * c)) 0 (M.det • 1) = fromBlocks M 0 r (M.det • z - r * (M.adjugate * c)) := by
      simp [fromBlocks_multiply, ← Matrix.mul_assoc, mul_adjugate, neg_add_eq_sub]
    simpa [mul_comm] using congrArg det this
  have := congrArg (Polynomial.evalRingHom 0) ((-M).charpoly_monic.isRegular.left
    (key (-M).charmatrix (c.map Polynomial.C) (r.map Polynomial.C) (z.map Polynomial.C)))
  have e : (Polynomial.evalRingHom 0).mapMatrix (-M).charmatrix = M := by ext i j; by_cases h : i = j <;> simp [h]
  have a (i j) : Polynomial.evalRingHom 0 ((-M).charmatrix.adjugate i j) = M.adjugate i j := congrFun₂ ((RingHom.map_adjugate _ _).trans (congrArg _ e)) i j
  rw [RingHom.mapMatrix_apply] at e
  simp only [Matrix.sub_apply, Matrix.smul_apply, mul_apply, smul_eq_mul, map_sub, map_mul, map_sum, a, RingHom.map_det, RingHom.mapMatrix_apply, fromBlocks_map, e] at this
  simpa [Function.comp_def, mul_apply] using this

variable (C : Type) {A : Type} [NontriviallyNormedField C] [NormedCommRing A] [NormedAlgebra C A]

theorem form_deriv (D : Finset n → A) (Z W : n → A × A) :
    HasDerivAt (fun z : C => form D fun i => Z i + z • W i) (∑ i, form D (update Z i (W i))) 0 := by
  unfold form
  rw [sum_comm]
  refine .fun_sum fun J _ => ?_
  rw [← Finset.mul_sum]
  have d (a b : A) : HasDerivAt (fun z : C => a + z • b) b 0 := by simpa using (hasDerivAt_id (0 : C)).smul_const b
  refine .const_mul _ ((HasDerivAt.fun_finsetProd (f' := fun i => if i ∈ J then (W i).1 else (W i).2) fun i _ => ?_).congr_deriv
    (sum_congr rfl fun i m => ?_))
  · split_ifs <;> apply d
  · rw [← prod_erase_mul _ _ m, update_self]
    rw [smul_eq_mul]; congr 1; exact prod_congr rfl fun j m => by simp [ne_of_mem_erase m]

@[simps] def old : m × P ↪ (m ⊕ Unit) × P := ⟨fun i => (.inl i.1, i.2), fun _ _ => by simp [Prod.ext_iff]⟩
@[simps] def new (j : P) : m × P ⊕ Unit ↪ (m ⊕ Unit) × P := ⟨snoc old (.inr (), j), by rintro (a | a) (b | b) <;> simp [Prod.ext_iff]⟩

theorem artin_deriv (units : ∀ a : A, ∀ᶠ z : C in cofinite, IsUnit (a + z • 1)) {x y : Finset (m ⊕ Unit) → A} {x' y' : Finset ((m ⊕ Unit) × P) → A}
    (h : ∀ t : _ → A, (∑ J, x' J * ∏ i ∈ J, t i.1) * ∑ J, y J * ∏ i ∈ J, t i = (∑ J, y' J * ∏ i ∈ J, t i.1) * ∑ J, x J * ∏ i ∈ J, t i)
    (Z : m → A × A) (zero : form (fun J => x (J.map .inl)) Z = 0) (un : IsUnit (form (fun J => y (J.map .inl)) Z)) :
    form (fun J => x' (J.map old)) (Z ·.1) = 0 ∧ (∑ j, form (fun J => x' (J.map (new j))) (snoc (Z ·.1) (1, 0))) * form (fun J => y (J.map .inl)) Z =
      form (fun J => y' (J.map old)) (Z ·.1) * form x (snoc Z (1, 0)) := by
  have scale {n : Type} [Fintype n] [DecidableEq n] (D) (Z : n → A × A) (t : n → A) (e : ∀ i, (Z i).1 = (Z i).2 * t i) :
      form D Z = (∏ i, (Z i).2) * ∑ J, D J * ∏ i ∈ J, t i := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, ← Fintype.prod_ite_mem J, ← prod_mul_distrib]; simp [e]
  have der (a : Finset ((m ⊕ Unit) × P) → A) (b) (Z W : m ⊕ Unit → A × A) := (form_deriv C a (Z ·.1) (W ·.1)).fun_mul (form_deriv C b Z W)
  have hom (Z : m ⊕ Unit → A × A) : form x' (Z ·.1) * form y Z = form y' (Z ·.1) * form x Z := by
    have t (a b) := (der a b Z fun _ => (0, 1)).continuousAt.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simp only [zero_smul, add_zero] at t
    refine tendsto_nhds_unique_of_eventuallyEq (t _ _) (t _ _) (((eventually_all.2 fun i => units (Z i).2).filter_mono
      (nhdsNE_le_cofinite 0)).mono fun z u => ?_)
    choose t e using fun i => (u i).dvd (a := (Z i + z • (0, 1)).1)
    simp only [scale _ (fun i => Z i + z • (0, 1)) t e, scale _ (fun i : _ × P => Z i.1 + z • (0, 1)) (t ·.1) (e ·.1)]
    rw [mul_mul_mul_comm, h, mul_mul_mul_comm]
  have s (D) : form D (snoc Z (0, 1)) = form (fun J => D (J.map .inl)) Z := (form_sub D _ .inl (by rintro (i | i) <;> simp)).symm
  have s' (D) : form D (fun i : _ × P => snoc Z (0, 1) i.1) = form (fun J => D (J.map old)) (Z ·.1) :=
    (form_sub D _ old (by rintro ⟨i | i, j⟩ <;> simp)).symm
  have z := hom (snoc Z (0, 1))
  rw [s, s, s', zero, mul_zero, un.mul_left_eq_zero] at z
  have nul {n : Type} [Fintype n] [DecidableEq n] (D) (Z : n → A × A) (i) : form D (update Z i 0) = 0 :=
    sum_eq_zero fun J _ => by rw [prod_eq_zero (mem_univ i) (by simp), mul_zero]
  have := (der x' y (snoc Z (0, 1)) (snoc 0 (1, 0))).unique ((der y' x (snoc Z (0, 1)) (snoc 0 (1, 0))).congr_of_eventuallyEq
    (.of_forall fun z => hom fun i => snoc Z (0, 1) i + z • snoc 0 (1, 0) i))
  simp only [zero_smul, add_zero, s, s', z, zero, zero_mul, mul_zero, zero_add, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, nul, sum_const_zero, Fintype.sum_unique (ι := Unit)] at this
  refine ⟨z, .trans (congrArg (· * _) (sum_congr rfl fun j _ => ?_)) (this.trans ?_)⟩
  · rw [← form_sub x' _ (new j) (by rintro ⟨i | i, k⟩ <;> simp +contextual [update_apply, eq_comm])]
    congr 1; funext i; rcases i with i | i <;> simp [update_apply]
  · congr 2; funext i; rcases i with i | i <;> simp

end ArtinSoluble.L.Crys.CrystallineAscent
