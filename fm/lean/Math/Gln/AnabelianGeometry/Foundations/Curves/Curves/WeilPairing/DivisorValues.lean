import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.LevelCompatibility

universe u

namespace PadicSections
namespace K

open B V

section Val

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem ClPairV_isval_mul {V : HPlace k F} {f g : F} {a b : k} (ha : IsValueAtPlace V f a)
    (hb : IsValueAtPlace V g b) (hg : V.1.valuation g = 1) : IsValueAtPlace V (f * g) (a * b) := by
  unfold IsValueAtPlace at *
  have e : f * g - algebraMap k F (a * b) =
      (f - algebraMap k F a) * g + algebraMap k F a * (g - algebraMap k F b) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul, hg, mul_one]; exact ha
  · rw [map_mul]
    exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 a))).trans_lt hb

theorem ClPairV_val_mul (hD1 : ∀ V : HPlace k F, V.deg = 1) {V : HPlace k F} {f g : F}
    (hf : V.1.valuation f = 1) (hg : V.1.valuation g = 1) :
    UnitValueAtPlace V (f * g) = UnitValueAtPlace V f * UnitValueAtPlace V g :=
  unitValueAtPlace_eq_of_value (ClPairV_isval_mul (isValue_unitValueAtPlace V (hD1 V) hf) (isValue_unitValueAtPlace V (hD1 V) hg) hg)
    (mul_ne_zero (unitValueAtPlace_ne_zero V f) (unitValueAtPlace_ne_zero V g))

theorem ClPairV1_mul (hD1 : ∀ V : HPlace k F, V.deg = 1) {f g : F} {X : HDiv k F}
    (hf : ∀ V ∈ X.support, V.1.valuation f = 1) (hg : ∀ V ∈ X.support, V.1.valuation g = 1) :
    ValueProdOnDivisor (f * g) X = ValueProdOnDivisor f X * ValueProdOnDivisor g X := by
  unfold ValueProdOnDivisor
  rw [← Finsupp.prod_mul]
  refine Finsupp.prod_congr fun V hV => ?_
  rw [ClPairV_val_mul hD1 (hf V hV) (hg V hV), mul_zpow]

theorem ClPairV_val_const {V : HPlace k F} {c : k} (hc : c ≠ 0) :
    UnitValueAtPlace V (algebraMap k F c) = c :=
  unitValueAtPlace_eq_of_value (by simp [IsValueAtPlace]) hc

theorem ClPairV_P_one (X : HDiv k F) : ValueProdOnDivisor (1 : F) X = 1 := by
  have hv : ∀ V : HPlace k F, UnitValueAtPlace V (1 : F) = 1 := fun V => by
    simpa using ClPairV_val_const (V := V) (one_ne_zero : (1 : k) ≠ 0)
  unfold ValueProdOnDivisor Finsupp.prod
  simp [hv]

theorem ClPairV1_pow (hD1 : ∀ V : HPlace k F, V.deg = 1) {f : F} {X : HDiv k F}
    (hf : ∀ V ∈ X.support, V.1.valuation f = 1) (n : ℕ) :
    ValueProdOnDivisor (f ^ n) X = ValueProdOnDivisor f X ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ClPairV_P_one]
  | succ n ih =>
    rw [pow_succ, ClPairV1_mul hD1 (fun V hV => by rw [map_pow, hf V hV, one_pow]) hf, ih,
      pow_succ]

theorem ClPairV1_const (hD1 : ∀ V : HPlace k F, V.deg = 1) {c : k} (hc : c ≠ 0) {X : HDiv k F}
    (hX : HDiv.deg X = 0) : ValueProdOnDivisor (algebraMap k F c) X = 1 := by
  have e : (X.prod fun V n => UnitValueAtPlace V (algebraMap k F c) ^ n) = X.prod fun _ n => c ^ n :=
    Finsupp.prod_congr fun _ _ => by rw [ClPairV_val_const hc]
  have hs : ∑ V ∈ X.support, X V = 0 := by
    unfold HDiv.deg Finsupp.sum at hX
    simpa [hD1] using hX
  rw [ValueProdOnDivisor, e]
  unfold Finsupp.prod
  rw [← zpow_finset_sum_eq_prod c hc, hs, zpow_zero]

theorem ClPairV2_push (hD1 : ∀ V : HPlace k F, V.deg = 1) (s : ConstantPreservingAut₃ k F) (τ : k ≃+* k)
    (hτ : ActsOnConstantsBy s τ) {f : F} {X : HDiv k F} (hf : ∀ V ∈ X.support, V.1.valuation f = 1) :
    ValueProdOnDivisor (s.σ f) (HDiv.push s X) = τ (ValueProdOnDivisor f X) := by
  rw [valueProdOnDivisor_push, map_valueProdOnDivisor]
  refine Finsupp.prod_congr fun V hV => ?_
  rw [unitValueAtPlace_push s τ hτ (isValue_unitValueAtPlace V (hD1 V) (hf V hV)) (unitValueAtPlace_ne_zero V f)]

theorem ClPairV3_v1 (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F} {X Y : HDiv k F}
    (hf : IsDivOf k F f X) (hdis : Disjoint X.support Y.support) :
    ∀ V ∈ Y.support, V.1.valuation f = 1 := fun _ hV =>
  valuation_eq_one_of_isDivOf_apply_zero hU hf (Finsupp.notMem_support_iff.1 (Finset.disjoint_right.1 hdis hV))

theorem divisorValue_weil_reciprocity₂ [IsAlgClosed k] (hF : IsFunField k F) (hWR : WeilReciprocity₂.{u})
    (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) (hD1 : ∀ V : HPlace k F, V.deg = 1)
    {f h : F} {D E : HDiv k F} (hf : f ≠ 0) (hh : h ≠ 0) (hfD : IsDivOf k F f D)
    (hhE : IsDivOf k F h E) (hdis : Disjoint D.support E.support) :
    ValueProdOnDivisor f E = ValueProdOnDivisor h D :=
  hWR k F hF f h D E hf hh hfD hhE hdis _ _ (evalOnDivisor_valueProdOnDivisor hD1 (ClPairV3_v1 hU hfD hdis))
    (evalOnDivisor_valueProdOnDivisor hD1 (ClPairV3_v1 hU hhE hdis.symm))

end Val

end K
end PadicSections
