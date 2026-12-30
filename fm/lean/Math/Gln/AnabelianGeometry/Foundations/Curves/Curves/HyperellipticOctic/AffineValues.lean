import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.PlaceValuations

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem valuation_sub_value_at_point_lt_one (C : KCurve K F f) {V : B.HPlace K F} {a b : K} (hV : C.IsFirstChartPoint V a b)
    (P Q : K[X]) : V.1.valuation (aeval C.x P + aeval C.x Q * C.y -
      algebraMap K F (P.eval a + Q.eval a * b)) < 1 := by
  have hy : C.y ∈ V.1 := mem_place_of_sub_const_lt_one V hV.2
  have e : aeval C.x P + aeval C.x Q * C.y - algebraMap K F (P.eval a + Q.eval a * b) =
      (aeval C.x P - algebraMap K F (P.eval a)) +
      ((aeval C.x Q - algebraMap K F (Q.eval a)) * C.y +
        algebraMap K F (Q.eval a) * (C.y - algebraMap K F b)) := by
    simp only [map_add, map_mul]; ring
  rw [e]
  refine V.1.valuation.map_add_lt (valuation_aeval_sub_const_eval_lt_one V hV.1 P) (V.1.valuation.map_add_lt ?_ ?_)
  · rw [map_mul]
    exact mul_lt_one_of_lt_of_le (valuation_aeval_sub_const_eval_lt_one V hV.1 Q) ((V.1.valuation_le_one_iff _).2 hy)
  · rw [map_mul, mul_comm]
    exact mul_lt_one_of_lt_of_le hV.2 (valuation_const_le_one₃ V _)

theorem valuation_eq_one_of_value_ne_zero₅ (C : KCurve K F f) {V : B.HPlace K F} {a b : K} (hV : C.IsFirstChartPoint V a b)
    {P Q : K[X]} (h : P.eval a + Q.eval a * b ≠ 0) :
    V.1.valuation (aeval C.x P + aeval C.x Q * C.y) = 1 := by
  have h1 := valuation_sub_value_at_point_lt_one C hV P Q
  rw [← valuation_const_eq_one_of_ne_zero₅ V h] at h1
  have h2 := V.1.valuation.map_add_eq_of_lt_left h1
  rw [add_sub_cancel, valuation_const_eq_one_of_ne_zero₅ V h] at h2
  exact h2

theorem exists_root_congr_of_valuation_aeval_lt_one [IsAlgClosed K] (V : B.HPlace K F) {z : F} (hz : z ∈ V.1) {p : K[X]}
    (hp : p ≠ 0) (h : V.1.valuation (aeval z p) < 1) :
    ∃ r, p.IsRoot r ∧ V.1.valuation (z - algebraMap K F r) < 1 := by
  by_contra hc
  push Not at hc
  have hpf := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p))
  have he := congrArg (aeval z) hpf
  simp only [map_mul, aeval_C, map_multiset_prod, Multiset.map_map] at he
  rw [← he, map_mul, map_multiset_prod, Multiset.map_map, valuation_const_eq_one_of_ne_zero₅ V (leadingCoeff_ne_zero.2 hp),
    one_mul, Multiset.prod_eq_one] at h
  · exact lt_irrefl _ h
  intro g hg
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hg
  have hr' : p.IsRoot r := (mem_roots hp).1 hr
  simp only [Function.comp_apply, map_sub, aeval_X, aeval_C]
  refine le_antisymm ?_ (hc r hr')
  exact (V.1.valuation_le_one_iff _).2 (sub_mem hz (V.2.1 r))

end K
end PadicSections

end
