import Gln.AnabelianGeometry.Foundations.Curves.PointSplitting.Statement
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.CompletenessStatement

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

theorem teichmullerMap_one₂ {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) :
    om.om 1 = 1 := by
  obtain ⟨n, hn, h⟩ := om.root 1 one_ne_zero
  have h1 : om.om 1 = om.om 1 * om.om 1 := by simpa using om.mul 1 1
  have h0 : om.om 1 ≠ 0 := by
    intro h0
    rw [h0, zero_pow] at h
    · exact zero_ne_one h
    · have : 2 ≤ p ^ n := by
        calc 2 ≤ p := (Fact.out : p.Prime).two_le
          _ ≤ p ^ n := Nat.le_self_pow (by omega) p
      omega
  have := mul_left_cancel₀ h0 (h1.symm.trans (mul_one _).symm)
  exact this

theorem teichmullerMap_list_prod {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p)
    (l : List (AlgebraicClosure k)) : om.om l.prod = (l.map om.om).prod := by
  induction l with
  | nil => simpa using teichmullerMap_one₂ om
  | cons a l ih => simp [om.mul, ih]


theorem prod_pow_digit_sum_card_eq_prod_map {k : Type} [Field k] [Fintype k] {I : Type} [Fintype I] (a : I → k)
    (u : List (I → Fin (Fintype.card k))) :
    ∏ i, a i ^ (∑ pos : Fin u.length, ((u.get pos) i).val * Fintype.card k ^ (pos : ℕ)) =
      (u.map (fun d => ∏ i, a i ^ (d i).val)).prod := by
  have h1 : ∀ i, a i ^ (∑ pos : Fin u.length, ((u.get pos) i).val * Fintype.card k ^ (pos : ℕ)) =
      ∏ pos : Fin u.length, a i ^ ((u.get pos) i).val := by
    intro i
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun pos _ => ?_
    rw [pow_mul, FiniteField.pow_card_pow]
  simp_rw [h1]
  rw [Finset.prod_comm]
  exact Fin.prod_univ_fun_getElem u (fun d => ∏ i, a i ^ (d i).val)

end Hzk
end G
end PadicSections
