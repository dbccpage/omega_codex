import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements

namespace PadicSections
namespace G
namespace ConstantDivisorValues

open B V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem P_single (f : F) (P : HPlace k F) :
    ValueProdOnDivisor f (Finsupp.single P (1 : ℤ)) = UnitValueAtPlace P f := by
  unfold ValueProdOnDivisor
  rw [Finsupp.prod_single_index (by simp), zpow_one]

theorem isval_mul {P : HPlace k F} {f h : F} {a b : k} (ha : IsValueAtPlace P f a)
    (hb : IsValueAtPlace P h b) (hb0 : b ≠ 0) : IsValueAtPlace P (f * h) (a * b) := by
  unfold IsValueAtPlace at *
  have h1 := valuation_eq_one_of_value_ne_zero₆ hb hb0
  have e : f * h - algebraMap k F (a * b) =
      (f - algebraMap k F a) * h + algebraMap k F a * (h - algebraMap k F b) := by
    rw [map_mul]; ring
  rw [e]
  apply Valuation.map_add_lt
  · rw [map_mul, h1, mul_one]; exact ha
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.1.valuation_le_one_iff _).2 (P.2.1 a))) hb

theorem P_mul (hdeg : ∀ V : HPlace k F, V.deg = 1) {f h : F} {X : HDiv k F}
    (hf : ∀ V ∈ X.support, V.1.valuation f = 1) (hh : ∀ V ∈ X.support, V.1.valuation h = 1) :
    ValueProdOnDivisor (f * h) X = ValueProdOnDivisor f X * ValueProdOnDivisor h X := by
  unfold ValueProdOnDivisor
  rw [← Finsupp.prod_mul]
  refine Finsupp.prod_congr fun V hV => ?_
  have e := unitValueAtPlace_eq_of_value (isval_mul (isValue_unitValueAtPlace V (hdeg V) (hf V hV))
    (isValue_unitValueAtPlace V (hdeg V) (hh V hV)) (unitValueAtPlace_ne_zero V h))
    (mul_ne_zero (unitValueAtPlace_ne_zero V f) (unitValueAtPlace_ne_zero V h))
  rw [e, mul_zpow]

theorem P_const {c : k} (hc : c ≠ 0) (X : HDiv k F) :
    ValueProdOnDivisor (algebraMap k F c) X = c ^ (X.sum fun _ n => n) := by
  classical
  unfold ValueProdOnDivisor
  have hv : ∀ V : HPlace k F, UnitValueAtPlace V (algebraMap k F c) = c := fun V =>
    unitValueAtPlace_eq_of_value (by unfold IsValueAtPlace; simp) hc
  simp only [hv]
  unfold Finsupp.prod Finsupp.sum
  induction X.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hc, ih]

theorem P_tau (hdeg : ∀ V : HPlace k F, V.deg = 1) (s : ConstantPreservingAut₃ k F) (τ : k ≃+* k)
    (hτ : ActsOnConstantsBy s τ) {f : F} {X : HDiv k F} (hf : ∀ V ∈ X.support, V.1.valuation f = 1) :
    τ (ValueProdOnDivisor f X) = ValueProdOnDivisor (s.σ f) (HDiv.push s X) := by
  rw [map_valueProdOnDivisor, valueProdOnDivisor_push]
  refine Finsupp.prod_congr fun V hV => ?_
  rw [unitValueAtPlace_push s τ hτ (isValue_unitValueAtPlace V (hdeg V) (hf V hV)) (unitValueAtPlace_ne_zero V f)]

theorem sum_id_deg (hdeg : ∀ V : HPlace k F, V.deg = 1) (X : HDiv k F) :
    (X.sum fun _ n => n) = HDiv.deg X := by
  unfold HDiv.deg
  refine Finsupp.sum_congr fun V _ => ?_
  rw [hdeg V]; simp

end ConstantDivisorValues

namespace ConstantDivisorValues

open B V FrobeniusTraceConstantExtension

variable {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Field F] [Algebra Om F]

theorem conDiv_sum (cP : HPlace k K → HPlace Om F) (D : HDiv k K) :
    ((conDiv cP D).sum fun _ n => n) = D.sum fun _ n => n := by
  unfold conDiv
  rw [Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

theorem conDiv_apply {cP : HPlace k K → HPlace Om F} (hinj : Function.Injective cP)
    (D : HDiv k K) (P : HPlace k K) : conDiv cP D (cP P) = D P := by
  unfold conDiv
  rw [Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.mapDomain_apply_of_injective hinj D P

theorem conDiv_notin {cP : HPlace k K → HPlace Om F} (D : HDiv k K) (W : HPlace Om F)
    (hW : W ∉ Set.range cP) : conDiv cP D W = 0 := by
  unfold conDiv
  rw [Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.mapDomain_of_notMem_range D W hW

theorem conDiv_push {cP : HPlace k K → HPlace Om F} (s : ConstantPreservingAut₃ Om F)
    (hs : ∀ P, HPlace.push s (cP P) = cP P) (D : HDiv k K) :
    HDiv.push s (conDiv cP D) = conDiv cP D := by
  unfold conDiv HDiv.push
  simp only [Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  have : (HPlace.push s ∘ cP) = cP := funext hs
  rw [this]

theorem conDiv_single (cP : HPlace k K → HPlace Om F) (P : HPlace k K) :
    conDiv cP (Finsupp.single P (1 : ℤ)) = Finsupp.single (cP P) 1 := by
  unfold conDiv
  rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]

end ConstantDivisorValues
end G
end PadicSections
