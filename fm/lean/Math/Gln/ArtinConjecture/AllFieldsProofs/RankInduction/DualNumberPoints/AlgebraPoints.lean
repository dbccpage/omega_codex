import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.AlgebraRepresentations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PointsAsAlgebraElements
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble

section alg
variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {G : Type} [Group G]

def algOf (x : G → El n R) (g : G) : MatrixVectorAlgebra n R := MatrixVectorAlgebra.mk (x g).y fun j => (x g).e j * tail j (x g⁻¹).y

theorem algOf_map (f : R →+* R') (x : G → El n R) (g : G) :
    algOf (fun g => (x g).map f) g = (algOf x g).map f := by
  ext <;> simp [algOf, tail]

theorem algOf_one_of {x : G → El n R} {g : G} (h : x g = 1) : algOf x g = 1 := by ext1 <;> simp [algOf, h]

section
variable {x : G → El n R} (one : x 1 = 1) (mul : ∀ g h, x (g * h) = groupLaw₂ 0 (x g) (x h))
include one mul

theorem tail_inv' (j : Fin n) (g : G) : tail j (x g⁻¹).y * tail j (x g).y = 1 := by
  rw [← tail_mul, ← groupMul_y_eq_algebraMul, ← mul]; simp [one]

theorem toElement_algebraOf (g : G) : toEl (algOf x g) = x g := by
  ext <;> simp [algOf, mul_assoc, tail_inv' one mul]

theorem algOf_mul (g g' : G) : algOf x (g * g') = algOf x g * algOf x g' := .symm <|
  eq_of_toEl_eq_of_isUnit_tail (fun j => .of_mul_eq_one_right _ (tail_inv' one mul j _)) (by simp only [toEl_mul_eq_gmul, toElement_algebraOf one mul, mul])

theorem algOf_inv_mul (g : G) : algOf x g⁻¹ * algOf x g = 1 := by
  rw [← algOf_mul one mul, inv_mul_cancel, algOf_one_of one]

theorem algOf_mul_inv (g : G) : algOf x g * algOf x g⁻¹ = 1 := by
  rw [← algOf_mul one mul, mul_inv_cancel, algOf_one_of one]

theorem isUnit_algOf (g : G) : IsUnit (algOf x g) :=
  ⟨⟨_, _, algOf_mul_inv one mul g, algOf_inv_mul one mul g⟩, rfl⟩

theorem inverse_algOf (g : G) : Ring.inverse (algOf x g) = algOf x g⁻¹ := by
  rw [show algOf x g = ((⟨_, _, algOf_mul_inv one mul g, algOf_inv_mul one mul g⟩ : (MatrixVectorAlgebra n R)ˣ) : MatrixVectorAlgebra n R) from rfl,
    Ring.inverse_unit]
  rfl

theorem isUnit_tail (j : Fin n) (g : G) : IsUnit (tail j (x g).y) := .of_mul_eq_one_right _ (tail_inv' one mul j g)
end
end alg

section el
variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R']

def toMatrixAlgebraElement (e : El n R) : MatrixVectorAlgebra n R := MatrixVectorAlgebra.mk e.y fun j => e.e j * Ring.inverse (tail j e.y)

theorem toEl_ofEl_of_isUnit_tail {e : El n R} (h : ∀ j, IsUnit (tail j e.y)) : toEl (toMatrixAlgebraElement e) = e := by
  refine El.ext rfl (funext fun j => ?_)
  simp [toMatrixAlgebraElement, mul_assoc, Ring.inverse_mul_cancel _ (h j)]

theorem tail_map (f : R →+* R') (j : Fin n) (y : Mat n R) : tail j (y.map f) = f (tail j y) := by
  simp [tail, map_prod]

theorem ofEl_map_localHom (f : R →+* R') [IsLocalHom f] (e : El n R) : toMatrixAlgebraElement (e.map f) = (toMatrixAlgebraElement e).map f := by
  refine MatrixVectorAlgebra.ext (by simp [toMatrixAlgebraElement]) fun j => ?_
  simp only [toMatrixAlgebraElement, El.map_e, El.map_y, MatrixVectorAlgebra.mk_u, MatrixVectorAlgebra.map_u, Function.comp_apply, tail_map, map_mul]
  congr 1
  by_cases hu : IsUnit (tail j e.y)
  · obtain ⟨u, hu⟩ := hu
    rw [← hu, Ring.inverse_unit, show f ↑u = ↑(Units.map (f : R →* R') u) from rfl, Ring.inverse_unit]
    rfl
  · rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ fun h => hu (h.of_map f _), map_zero]

theorem isUnit_of_gt {e : El n R} (h : IsUnit (TriangularMonoid.of (0 : Fin n → R) e)) :
    (∀ j, IsUnit (tail j e.y)) ∧ IsUnit (toMatrixAlgebraElement e) := by
  obtain ⟨⟨a, k, h1, h2⟩, ha⟩ := h
  have ha' : a = TriangularMonoid.of 0 e := ha
  have e1 : groupLaw₂ 0 e k = 1 := by
    show TriangularMonoid.of 0 e * k = 1
    rw [← ha']; exact h1
  have e2 : groupLaw₂ 0 k e = 1 := by
    show k * TriangularMonoid.of 0 e = 1
    rw [← ha']; exact h2
  have te : ∀ j, IsUnit (tail j e.y) := fun j =>
    IsUnit.of_mul_eq_one (tail j k.y) (by rw [← tail_mul, show triangularAlgebraMul 0 e.y k.y = (groupLaw₂ 0 e k).y from rfl, e1]; simp)
  have tk : ∀ j, IsUnit (tail j k.y) := fun j =>
    IsUnit.of_mul_eq_one (tail j e.y) (by rw [← tail_mul, show triangularAlgebraMul 0 k.y e.y = (groupLaw₂ 0 k e).y from rfl, e2]; simp)
  refine ⟨te, ⟨⟨toMatrixAlgebraElement e, toMatrixAlgebraElement k, ?_, ?_⟩, rfl⟩⟩
  · exact eq_of_toEl_eq_of_isUnit_tail (by simp) (by rw [toEl_mul_eq_gmul, toEl_ofEl_of_isUnit_tail te, toEl_ofEl_of_isUnit_tail tk, e1, toEl_one_eq_one])
  · exact eq_of_toEl_eq_of_isUnit_tail (by simp) (by rw [toEl_mul_eq_gmul, toEl_ofEl_of_isUnit_tail te, toEl_ofEl_of_isUnit_tail tk, e2, toEl_one_eq_one])
end el

section frame
variable {n : ℕ} {R : Type} [CommRing R]
open TrivSqZeroExt

theorem dualElement_inj {a b c d : MatrixVectorAlgebra n R} (h : MatrixVectorAlgebra.du a b = MatrixVectorAlgebra.du c d) : a = c ∧ b = d := by
  constructor
  · have := congrArg (MatrixVectorAlgebra.map fst) h; rwa [MatrixVectorAlgebra.du_map_fst, MatrixVectorAlgebra.du_map_fst] at this
  · have := congrArg (MatrixVectorAlgebra.map snd) h; rwa [MatrixVectorAlgebra.du_map_snd, MatrixVectorAlgebra.du_map_snd] at this

theorem cob_of_frame {a a' J J' C : MatrixVectorAlgebra n R} (ha : IsUnit a) (hJ : IsUnit J)
    (h : MatrixVectorAlgebra.du a a' * MatrixVectorAlgebra.du J J' = MatrixVectorAlgebra.du J J' * MatrixVectorAlgebra.du C 0) :
    a' * Ring.inverse a = a * -(J' * Ring.inverse J) * Ring.inverse a - -(J' * Ring.inverse J) := by
  rw [MatrixVectorAlgebra.dualElement_mul, MatrixVectorAlgebra.dualElement_mul] at h
  obtain ⟨e1, e2⟩ := dualElement_inj h
  obtain ⟨ua, rfl⟩ := ha
  obtain ⟨uJ, rfl⟩ := hJ
  rw [Ring.inverse_unit, Ring.inverse_unit]
  rw [mul_zero, add_zero] at e2
  have hC : C = ↑uJ⁻¹ * ↑ua * ↑uJ := by rw [mul_assoc, e1, ← mul_assoc, Units.inv_mul, one_mul]
  have ha' : a' = (J' * C - ↑ua * J') * ↑uJ⁻¹ := by
    rw [← e2, add_sub_cancel_right, mul_assoc, Units.mul_inv, mul_one]
  rw [ha', hC]
  simp only [sub_mul, mul_sub, mul_neg, neg_mul, sub_neg_eq_add, mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
  abel
end frame

section cont
variable {n : ℕ} {A R : Type} [CommRing A] [CommRing R] [Algebra A R]

theorem isCont_algOf {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {x : G → El n R}
    (hy : ∀ i l, IsCont A fun g => (x g).y i l) (he : ∀ j, IsCont A fun g => (x g).e j) : IsCont A (algOf x) :=
  isCont_iff_components.2 ⟨hy, fun j => (he j).mul (IsCont.prod _ fun i _ => (hy i i).comp continuous_inv)⟩

def inlLinear : R →ₗ[A] DualNumber R where
  toFun := TrivSqZeroExt.inl
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp

def inrLinear : R →ₗ[A] DualNumber R where
  toFun := TrivSqZeroExt.inr
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp

def mapSndL : MatrixVectorAlgebra n (DualNumber R) →ₗ[A] MatrixVectorAlgebra n R where
  toFun := MatrixVectorAlgebra.map TrivSqZeroExt.snd
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp

theorem isCont_inl_add_inr {T : Type} [TopologicalSpace T] {f g : T → R} (hf : IsCont A f) (hg : IsCont A g) :
    IsCont A fun t => (TrivSqZeroExt.inl (f t) + TrivSqZeroExt.inr (g t) : DualNumber R) :=
  (hf.map inlLinear).add (hg.map inrLinear)
end cont

end ArtinAllFieldsProofs.PointsAsAlgebraElements
