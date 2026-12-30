import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.GaussRingPrimitiveValues
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.QuotientsOfPolynomials

noncomputable section

namespace PadicSections
namespace G
section S2

open Polynomial

variable {K : Type} [Field K] (w : ValuationSubring K) {Y : Type} [Field Y] [Algebra K Y]
  {Y₀ : Type} [Field Y₀] [Algebra (IsLocalRing.ResidueField w) Y₀]

abbrev GaussGenericEval (z y : Y) : Polynomial (Polynomial w) →+* Y :=
  BivariateEval ((algebraMap K Y).comp w.subtype) z y

abbrev GaussSpecialEval (z₀ y₀ : Y₀) : Polynomial (Polynomial w) →+* Y₀ :=
  BivariateEval ((algebraMap (IsLocalRing.ResidueField w) Y₀).comp (IsLocalRing.residue w)) z₀ y₀

def IsGaussReductionData (p : ℕ) (Φ : Polynomial (Polynomial w)) (z y : Y) (z₀ y₀ : Y₀) : Prop :=
  0 < p ∧ Φ.Monic ∧ Φ.natDegree = p ∧ GaussGenericEval w z y Φ = 0 ∧
    GaussSpecialEval w z₀ y₀ Φ = 0 ∧ Transcendental K z ∧
    Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y = p ∧
    (∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y)) ∧
    Transcendental (IsLocalRing.ResidueField w) z₀ ∧
    Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField w) ({z₀} : Set Y₀)) Y₀ = p ∧
    (∀ a : Y₀, a ∈ IntermediateField.adjoin (IsLocalRing.ResidueField w) ({z₀, y₀} : Set Y₀))

variable {w}
variable {p : ℕ} {Φ : Polynomial (Polynomial w)} {z y : Y} {z₀ y₀ : Y₀}

theorem gaussSpecialEval_eq_zero_of_gaussGenericEval_eq_zero (H : IsGaussReductionData w p Φ z y z₀ y₀) (P : Polynomial (Polynomial w))
    (h : GaussGenericEval w z y P = 0) : GaussSpecialEval w z₀ y₀ P = 0 :=
  monicCurve_ker w H.1 Φ H.2.1 H.2.2.1 H.2.2.2.2.2.1 H.2.2.2.2.2.2.1 H.2.2.2.2.2.2.2.1 H.2.2.2.1
    H.2.2.2.2.1 P h

theorem gaussGenericEval_ne_zero_of_gaussSpecialEval_ne_zero (H : IsGaussReductionData w p Φ z y z₀ y₀) {Q : Polynomial (Polynomial w)}
    (h : GaussSpecialEval w z₀ y₀ Q ≠ 0) : GaussGenericEval w z y Q ≠ 0 :=
  fun h0 => h (gaussSpecialEval_eq_zero_of_gaussGenericEval_eq_zero H Q h0)

theorem gaussSpecialEval_div_eq_of_generic_div_eq (H : IsGaussReductionData w p Φ z y z₀ y₀)
    {P Q P' Q' : Polynomial (Polynomial w)} (hQ : GaussSpecialEval w z₀ y₀ Q ≠ 0)
    (hQ' : GaussSpecialEval w z₀ y₀ Q' ≠ 0)
    (h : GaussGenericEval w z y P / GaussGenericEval w z y Q =
      GaussGenericEval w z y P' / GaussGenericEval w z y Q') :
    GaussSpecialEval w z₀ y₀ P / GaussSpecialEval w z₀ y₀ Q =
      GaussSpecialEval w z₀ y₀ P' / GaussSpecialEval w z₀ y₀ Q' := by
  rw [div_eq_div_iff (gaussGenericEval_ne_zero_of_gaussSpecialEval_ne_zero H hQ) (gaussGenericEval_ne_zero_of_gaussSpecialEval_ne_zero H hQ')] at h
  rw [div_eq_div_iff hQ hQ']
  have h0 : GaussGenericEval w z y (P * Q' - P' * Q) = 0 := by
    rw [map_sub, map_mul, map_mul, h, sub_self]
  have h1 := gaussSpecialEval_eq_zero_of_gaussGenericEval_eq_zero H _ h0
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h1
  exact h1

theorem exists_eq_const_mul_gaussGenericEval_div (H : IsGaussReductionData w p Φ z y z₀ y₀) {a : Y} (ha : a ≠ 0) :
    ∃ (c : K) (P Q : Polynomial (Polynomial w)), c ≠ 0 ∧ GaussSpecialEval w z₀ y₀ P ≠ 0 ∧
      GaussSpecialEval w z₀ y₀ Q ≠ 0 ∧
      a = algebraMap K Y c * (GaussGenericEval w z y P / GaussGenericEval w z y Q) := by
  obtain ⟨P₁, Q₁, hQ₁, rfl⟩ := exists_eq_bivariateEval_div H.2.2.2.2.2.2.2.1 a
  have hP₁ : BivariateEval (algebraMap K Y) z y P₁ ≠ 0 := by
    intro h; apply ha; rw [h, zero_div]
  obtain ⟨c₁, P, hc₁, hP, e1⟩ := monicCurve_eval_eq_const_mul_primitive w H.1 Φ H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2.2.2.2.1
    H.2.2.2.2.2.2.2.2.2.1 H.2.2.2.2.2.2.2.2.2.2 P₁ hP₁
  obtain ⟨c₂, Q, hc₂, hQ, e2⟩ := monicCurve_eval_eq_const_mul_primitive w H.1 Φ H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2.2.2.2.1
    H.2.2.2.2.2.2.2.2.2.1 H.2.2.2.2.2.2.2.2.2.2 Q₁ hQ₁
  refine ⟨c₁ / c₂, P, Q, div_ne_zero hc₁ hc₂, hP, hQ, ?_⟩
  rw [e1, e2, map_div₀, mul_div_mul_comm]

end S2
section S3

open Polynomial

variable {K : Type} [Field K] {w : ValuationSubring K} {Y : Type} [Field Y] [Algebra K Y]
  {Y₀ : Type} [Field Y₀] [Algebra (IsLocalRing.ResidueField w) Y₀]
  {p : ℕ} {Φ : Polynomial (Polynomial w)} {z y : Y} {z₀ y₀ : Y₀}

theorem gaussGenericEval_C_mul (c : w) (P : Polynomial (Polynomial w)) (z y : Y) :
    GaussGenericEval w z y (C (C c) * P) = algebraMap K Y c * GaussGenericEval w z y P := by
  rw [map_mul, bivariateEval_CC]; rfl

def CurveGaussRing (H : IsGaussReductionData w p Φ z y z₀ y₀) : ValuationSubring Y where
  carrier := {a | ∃ P Q : Polynomial (Polynomial w), GaussSpecialEval w z₀ y₀ Q ≠ 0 ∧
    a = GaussGenericEval w z y P / GaussGenericEval w z y Q}
  mul_mem' := by
    rintro a b ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * Q' + P' * Q, Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul,
      div_add_div _ _ (gaussGenericEval_ne_zero_of_gaussSpecialEval_ne_zero H hQ) (gaussGenericEval_ne_zero_of_gaussSpecialEval_ne_zero H hQ')]
    ring
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro a ⟨P, Q, hQ, rfl⟩
    exact ⟨-P, Q, hQ, by rw [map_neg, neg_div]⟩
  mem_or_inv_mem' := by
    intro a
    by_cases ha : a = 0
    · left; exact ⟨0, 1, by simp, by simp [ha]⟩
    obtain ⟨c, P, Q, hc, hP, hQ, rfl⟩ := exists_eq_const_mul_gaussGenericEval_div H ha
    rcases w.mem_or_inv_mem c with hcw | hcw
    · left
      refine ⟨C (C ⟨c, hcw⟩) * P, Q, hQ, ?_⟩
      rw [gaussGenericEval_C_mul, mul_div_assoc]
    · right
      refine ⟨C (C ⟨c⁻¹, hcw⟩) * Q, P, hP, ?_⟩
      rw [gaussGenericEval_C_mul, mul_inv, inv_div, map_inv₀, mul_div_assoc]

theorem mem_curveGaussRing_iff (H : IsGaussReductionData w p Φ z y z₀ y₀) {a : Y} :
    a ∈ CurveGaussRing H ↔ ∃ P Q : Polynomial (Polynomial w), GaussSpecialEval w z₀ y₀ Q ≠ 0 ∧
      a = GaussGenericEval w z y P / GaussGenericEval w z y Q := Iff.rfl

open Classical in
def GaussRingResidueFun (H : IsGaussReductionData w p Φ z y z₀ y₀) (a : CurveGaussRing H) : Y₀ :=
  GaussSpecialEval w z₀ y₀ ((mem_curveGaussRing_iff H).1 a.2).choose /
    GaussSpecialEval w z₀ y₀ ((mem_curveGaussRing_iff H).1 a.2).choose_spec.choose

theorem gaussRingResidueFun_eq (H : IsGaussReductionData w p Φ z y z₀ y₀) (a : CurveGaussRing H)
    {P Q : Polynomial (Polynomial w)} (hQ : GaussSpecialEval w z₀ y₀ Q ≠ 0)
    (ha : (a : Y) = GaussGenericEval w z y P / GaussGenericEval w z y Q) :
    GaussRingResidueFun H a = GaussSpecialEval w z₀ y₀ P / GaussSpecialEval w z₀ y₀ Q := by
  have hs := ((mem_curveGaussRing_iff H).1 a.2).choose_spec.choose_spec
  unfold GaussRingResidueFun
  exact gaussSpecialEval_div_eq_of_generic_div_eq H hs.1 hQ (hs.2.symm.trans ha)

end S3
section S4

open Polynomial

variable {K : Type} [Field K] {w : ValuationSubring K} {Y : Type} [Field Y] [Algebra K Y]
  {Y₀ : Type} [Field Y₀] [Algebra (IsLocalRing.ResidueField w) Y₀]
  {p : ℕ} {Φ : Polynomial (Polynomial w)} {z y : Y} {z₀ y₀ : Y₀}

def GaussRingResidueHom (H : IsGaussReductionData w p Φ z y z₀ y₀) : CurveGaussRing H →+* Y₀ where
  toFun := GaussRingResidueFun H
  map_one' := by
    rw [gaussRingResidueFun_eq H 1 (P := 1) (Q := 1) (by simp) (by simp)]
    simp
  map_mul' a b := by
    obtain ⟨P, Q, hQ, ha⟩ := (mem_curveGaussRing_iff H).1 a.2
    obtain ⟨P', Q', hQ', hb⟩ := (mem_curveGaussRing_iff H).1 b.2
    rw [gaussRingResidueFun_eq H a hQ ha, gaussRingResidueFun_eq H b hQ' hb,
      gaussRingResidueFun_eq H (a * b) (P := P * P') (Q := Q * Q')
        (by rw [map_mul]; exact mul_ne_zero hQ hQ')
        (by change (a : Y) * (b : Y) = _; rw [ha, hb, map_mul, map_mul, div_mul_div_comm]),
      map_mul, map_mul, div_mul_div_comm]
  map_zero' := by
    rw [gaussRingResidueFun_eq H 0 (P := 0) (Q := 1) (by simp) (by simp)]
    simp
  map_add' a b := by
    obtain ⟨P, Q, hQ, ha⟩ := (mem_curveGaussRing_iff H).1 a.2
    obtain ⟨P', Q', hQ', hb⟩ := (mem_curveGaussRing_iff H).1 b.2
    rw [gaussRingResidueFun_eq H a hQ ha, gaussRingResidueFun_eq H b hQ' hb,
      gaussRingResidueFun_eq H (a + b) (P := P * Q' + P' * Q) (Q := Q * Q')
        (by rw [map_mul]; exact mul_ne_zero hQ hQ')
        (by
          change (a : Y) + (b : Y) = _
          rw [ha, hb, map_add, map_mul, map_mul, map_mul,
            div_add_div _ _ (gaussGenericEval_ne_zero_of_gaussSpecialEval_ne_zero H hQ) (gaussGenericEval_ne_zero_of_gaussSpecialEval_ne_zero H hQ')]
          ring),
      map_add, map_mul, map_mul, map_mul, div_add_div _ _ hQ hQ']
    ring

theorem gaussRingResidueHom_eq (H : IsGaussReductionData w p Φ z y z₀ y₀) (a : CurveGaussRing H)
    {P Q : Polynomial (Polynomial w)} (hQ : GaussSpecialEval w z₀ y₀ Q ≠ 0)
    (ha : (a : Y) = GaussGenericEval w z y P / GaussGenericEval w z y Q) :
    GaussRingResidueHom H a = GaussSpecialEval w z₀ y₀ P / GaussSpecialEval w z₀ y₀ Q :=
  gaussRingResidueFun_eq H a hQ ha

theorem gaussGenericEval_mem_curveGaussRing (H : IsGaussReductionData w p Φ z y z₀ y₀) (P : Polynomial (Polynomial w)) :
    GaussGenericEval w z y P ∈ CurveGaussRing H :=
  ⟨P, 1, by simp, by simp⟩

theorem gaussRingResidueHom_of (H : IsGaussReductionData w p Φ z y z₀ y₀) (P : Polynomial (Polynomial w)) :
    GaussRingResidueHom H ⟨_, gaussGenericEval_mem_curveGaussRing H P⟩ = GaussSpecialEval w z₀ y₀ P := by
  rw [gaussRingResidueHom_eq H _ (P := P) (Q := 1) (by simp) (by simp)]
  simp

theorem algebraMap_mem_curveGaussRing (H : IsGaussReductionData w p Φ z y z₀ y₀) {c : K} (hc : c ∈ w) :
    algebraMap K Y c ∈ CurveGaussRing H := by
  have := gaussGenericEval_mem_curveGaussRing H (C (C ⟨c, hc⟩))
  rwa [bivariateEval_CC] at this

theorem gaussRingResidueHom_const (H : IsGaussReductionData w p Φ z y z₀ y₀) {c : K} (hc : c ∈ w) :
    GaussRingResidueHom H ⟨_, algebraMap_mem_curveGaussRing H hc⟩ =
      algebraMap (IsLocalRing.ResidueField w) Y₀ (IsLocalRing.residue w ⟨c, hc⟩) := by
  have e : (⟨_, algebraMap_mem_curveGaussRing H hc⟩ : CurveGaussRing H) =
      ⟨_, gaussGenericEval_mem_curveGaussRing H (C (C ⟨c, hc⟩))⟩ := by
    apply Subtype.ext
    show algebraMap K Y c = GaussGenericEval w z y (C (C ⟨c, hc⟩))
    rw [bivariateEval_CC]; rfl
  rw [e, gaussRingResidueHom_of, bivariateEval_CC]
  rfl

theorem fst_generator_mem_curveGaussRing (H : IsGaussReductionData w p Φ z y z₀ y₀) : z ∈ CurveGaussRing H := by
  have := gaussGenericEval_mem_curveGaussRing H (C X); rwa [bivariateEval_C_X] at this

theorem snd_generator_mem_curveGaussRing (H : IsGaussReductionData w p Φ z y z₀ y₀) : y ∈ CurveGaussRing H := by
  have := gaussGenericEval_mem_curveGaussRing H X; rwa [bivariateEval_X] at this

theorem gaussRingResidueHom_z (H : IsGaussReductionData w p Φ z y z₀ y₀) :
    GaussRingResidueHom H ⟨z, fst_generator_mem_curveGaussRing H⟩ = z₀ := by
  rw [gaussRingResidueHom_eq H _ (P := C X) (Q := 1) (by simp)
    (by rw [map_one, div_one, bivariateEval_C_X])]
  rw [map_one, div_one, bivariateEval_C_X]

theorem gaussRingResidueHom_y (H : IsGaussReductionData w p Φ z y z₀ y₀) :
    GaussRingResidueHom H ⟨y, snd_generator_mem_curveGaussRing H⟩ = y₀ := by
  rw [gaussRingResidueHom_eq H _ (P := X) (Q := 1) (by simp)
    (by rw [map_one, div_one, bivariateEval_X])]
  rw [map_one, div_one, bivariateEval_X]

end S4
end G
end PadicSections
