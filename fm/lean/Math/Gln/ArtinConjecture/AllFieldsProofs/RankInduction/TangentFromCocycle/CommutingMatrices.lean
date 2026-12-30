import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.DualNumberPoints.AlgebraPoints
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.AlgebraRepresentations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TangentSolutionOfCocycle
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinAllFieldsProofs.PointsAsAlgebraElements Finset

section chart
variable {n : ℕ} {R : Type} [CommRing R]

theorem opow_diag (x : Mat n R) (k : ℕ) (i : Fin (n + 1)) : opow 0 x k i i = x i i ^ k := by
  induction k with
  | zero => simp
  | succ k h => rw [opow_succ, triangularAlgebraMul_zero_apply_diag, h, pow_succ]

theorem orderPolyShift_diag (η : Fin (n + 1) → R) (A : Mat n R) (i : Fin (n + 1)) :
    orderPolyShift 0 η A i i = ∑ k, η k * (A i i - 1) ^ k.1 := by
  simp [orderPolyShift, Matrix.sum_apply, opow_diag]

theorem comm_zero {A D : Mat n R} (sep : ∀ i l, i ≠ l → IsUnit (A i i - A l l)) (hD : ∀ i, D i i = 0)
    (c : triangularAlgebraMul 0 A D = triangularAlgebraMul 0 D A) : D = 0 := by
  suffices H : ∀ (d : ℕ) (i l : Fin (n + 1)), i.1 - l.1 + (l.1 - i.1) = d → D i l = 0 by
    ext i l; exact H _ i l rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro i l e
  rcases eq_or_ne i l with rfl | ne
  · exact hD i
  have h1 : triangularAlgebraMul 0 A D i l = A i i * D i l := by
    rw [orderMul_apply, sum_eq_single i]
    · simp
    · intro m _ hm
      by_cases hb : i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i
      · rw [ih (m.1 - l.1 + (l.1 - m.1)) (by omega) m l rfl]; simp
      · rw [cst_zero, if_neg hb]; simp
    · simp
  have h2 : triangularAlgebraMul 0 D A i l = D i l * A l l := by
    rw [orderMul_apply, sum_eq_single l]
    · simp
    · intro m _ hm
      by_cases hb : i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i
      · rw [ih (i.1 - m.1 + (m.1 - i.1)) (by omega) i m rfl]; simp
      · rw [cst_zero, if_neg hb]; simp
    · simp
  have h3 : (A i i - A l l) * D i l = 0 := by
    rw [sub_mul, sub_eq_zero, ← h1, c, h2, mul_comm]
  exact (sep i l ne).mul_right_eq_zero.1 h3

theorem isUnit_vandermonde_diag_sub_one {A : Mat n R} (sep : ∀ i l, i ≠ l → IsUnit (A i i - A l l)) :
    IsUnit (Matrix.vandermonde fun i => A i i - 1) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_vandermonde]
  refine IsUnit.prod_iff.2 fun i _ => IsUnit.prod_iff.2 fun l hl => ?_
  simpa using sep l i (ne_of_gt (mem_Ioi.1 hl))

theorem chart_inj {A : Mat n R} (sep : ∀ i l, i ≠ l → IsUnit (A i i - A l l)) {η η' : Fin (n + 1) → R}
    (h : orderPolyShift 0 η A = orderPolyShift 0 η' A) : η = η' := by
  refine Matrix.mulVec_injective_of_isUnit (isUnit_vandermonde_diag_sub_one sep) (funext fun i => ?_)
  have := congrFun (congrFun h i) i
  rw [orderPolyShift_diag, orderPolyShift_diag] at this
  simpa [Matrix.mulVec, dotProduct, mul_comm] using this

theorem chart_exists {A B : Mat n R} (sep : ∀ i l, i ≠ l → IsUnit (A i i - A l l)) (c : triangularAlgebraMul 0 A B = triangularAlgebraMul 0 B A) :
    ∃ η, B = 1 + orderPolyShift 0 η A := by
  obtain ⟨η, e⟩ := Matrix.mulVec_surjective_iff_isUnit.2 (isUnit_vandermonde_diag_sub_one sep) fun i => B i i - 1
  refine ⟨η, sub_eq_zero.1 (comm_zero sep (fun i => ?_) ?_)⟩
  · have := congrFun e i
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] at this
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, orderPolyShift_diag]
    rw [sum_congr rfl fun k _ => mul_comm (η k) ((A i i - 1) ^ k.1), this]; ring
  · have hA : Commute (MatrixVectorAlgebra.mk A 0) (MatrixVectorAlgebra.poly η (MatrixVectorAlgebra.mk A 0)) :=
      Commute.sum_right _ _ _ fun k _ =>
        (((Commute.refl (MatrixVectorAlgebra.mk A 0 : MatrixVectorAlgebra n R)).sub_right (Commute.one_right _)).pow_right _).smul_right _
    have hB : triangularAlgebraMul 0 A (orderPolyShift 0 η A) = triangularAlgebraMul 0 (orderPolyShift 0 η A) A := by
      have := congrArg MatrixVectorAlgebra.y hA.eq
      simpa [MatrixVectorAlgebra.poly_y] using this
    simp only [sub_eq_add_neg, orderMul_add, add_orderMul, c, ← neg_one_smul R (1 + orderPolyShift 0 η A), orderMul_smul, smul_orderMul, one_orderMul,
      orderMul_one, hB]
end chart

section lift
open TrivSqZeroExt
variable {n : ℕ} {R : Type} [CommRing R] {G : Type} [Group G]

def fs : DualNumber R →+* R := TrivSqZeroExt.fstHom R R R
def il : R →+* DualNumber R := TrivSqZeroExt.inlHom R R

@[simp] theorem fs_apply (x : DualNumber R) : fs x = x.fst := rfl
@[simp] theorem il_apply_eq_inl (x : R) : il x = TrivSqZeroExt.inl x := rfl

theorem dualElement_zero_eq_map (a : MatrixVectorAlgebra n R) : MatrixVectorAlgebra.du a 0 = a.map (il : R →+* DualNumber R) := by
  ext <;> simp

theorem dualElement_map_fst (a b : MatrixVectorAlgebra n R) : (MatrixVectorAlgebra.du a b).map (fs : DualNumber R →+* R) = a := MatrixVectorAlgebra.du_map_fst a b

variable (a : G → MatrixVectorAlgebra n R) (c : G → MatrixVectorAlgebra n R)

def lift (g : G) : MatrixVectorAlgebra n (DualNumber R) := MatrixVectorAlgebra.du (a g) (c g * a g)

theorem lift_fst (g : G) : (lift a c g).map (fs : DualNumber R →+* R) = a g := dualElement_map_fst _ _

variable {a c} (hone : a 1 = 1) (hmul : ∀ g h, a (g * h) = a g * a h)
  (hc : ∀ g h, c (g * h) = c g + a g * c h * Ring.inverse (a g))
include hone hc

theorem cocycle_one_eq_zero₄ : c 1 = 0 := by
  have e := hc 1 1
  rwa [one_mul, hone, one_mul, Ring.inverse_one, mul_one, left_eq_add] at e

theorem lift_one : lift a c 1 = 1 := by
  rw [lift, cocycle_one_eq_zero₄ hone hc, hone, zero_mul, MatrixVectorAlgebra.dualElement_one_zero]

include hmul

theorem inv_a (g : G) : Ring.inverse (a g) * a g = 1 :=
  Ring.inverse_mul_cancel _ ⟨⟨a g, a g⁻¹, by rw [← hmul, mul_inv_cancel, hone], by rw [← hmul, inv_mul_cancel, hone]⟩, rfl⟩

theorem lift_mul (g h : G) : lift a c (g * h) = lift a c g * lift a c h := by
  rw [lift, lift, lift, MatrixVectorAlgebra.dualElement_mul, hmul, hc]
  congr 1
  calc (c g + a g * c h * Ring.inverse (a g)) * (a g * a h)
      = c g * (a g * a h) + a g * c h * (Ring.inverse (a g) * a g) * a h := by noncomm_ring
    _ = _ := by rw [inv_a hone hmul hc, mul_one]; noncomm_ring

theorem toEl_lift_mul_eq_gmul (g h : G) :
    toEl (lift a c (g * h)) = groupLaw₂ 0 (toEl (lift a c g)) (toEl (lift a c h)) := by
  rw [lift_mul hone hmul hc, toEl_mul_eq_gmul]

theorem toEl_lift_one_eq_one : toEl (lift a c (1 : G)) = 1 := by rw [lift_one hone hc, toEl_one_eq_one]

theorem algOf_lift (g : G) : algOf (fun g => toEl (lift a c g)) g = lift a c g := by
  have one := toEl_lift_one_eq_one hone hmul hc
  have mul := toEl_lift_mul_eq_gmul hone hmul hc
  refine eq_of_toEl_eq_of_isUnit_tail (fun j => ?_) (toElement_algebraOf (x := fun g => toEl (lift a c g)) one mul g)
  exact isUnit_tail (x := fun g => toEl (lift a c g)) one mul j g

theorem lift_frame {g : G} {b : MatrixVectorAlgebra n R} (h : c g = a g * b * Ring.inverse (a g) - b) :
    lift a c g * MatrixVectorAlgebra.du 1 (-b) = MatrixVectorAlgebra.du 1 (-b) * MatrixVectorAlgebra.du (a g) 0 := by
  rw [lift, MatrixVectorAlgebra.dualElement_mul, MatrixVectorAlgebra.dualElement_mul, h, sub_mul, mul_assoc _ (Ring.inverse (a g)), inv_a hone hmul hc]
  congr 1 <;> noncomm_ring
end lift

section cont
variable {n : ℕ} {A R : Type} [CommRing A] [CommRing R] [Algebra A R]

def sndL : DualNumber R →ₗ[A] R where
  toFun := TrivSqZeroExt.snd
  map_add' a b := by simp
  map_smul' c a := by simp

theorem isCont_lift {G : Type} [TopologicalSpace G] {a c : G → MatrixVectorAlgebra n R} (ha : IsCont A a) (hc : IsCont A c) :
    IsCont A fun g => lift a c g :=
  isCont_iff_components.2 ⟨fun i l => isCont_inl_add_inr ((isCont_iff_components.1 ha).1 i l) ((isCont_iff_components.1 (hc.mul ha)).1 i l),
    fun j => isCont_inl_add_inr ((isCont_iff_components.1 ha).2 j) ((isCont_iff_components.1 (hc.mul ha)).2 j)⟩

theorem isCont_snd_lift {G : Type} [TopologicalSpace G] {a c : G → MatrixVectorAlgebra n R} (ha : IsCont A a) (hc : IsCont A c) :
    (∀ i l, IsCont A fun g => (toEl (lift a c g)).y i l |>.snd) ∧ ∀ j, IsCont A fun g => (toEl (lift a c g)).e j |>.snd := by
  obtain ⟨hy, hu⟩ := isCont_iff_components.1 (isCont_lift ha hc)
  exact ⟨fun i l => (hy i l).map sndL, fun j => ((hu j).mul (IsCont.prod _ fun i _ => hy i i)).map sndL⟩
end cont

end ArtinAllFieldsProofs.TangentSolutionOfCocycle
