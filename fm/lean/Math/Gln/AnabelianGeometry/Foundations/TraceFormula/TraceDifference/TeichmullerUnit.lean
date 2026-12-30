import Gln.AnabelianGeometry.Foundations.TraceFormula.TraceDifference.FromPointSums

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

theorem teichmullerMap_pow₂ (om : TeichmullerMapData k p) (x : AlgebraicClosure k) (n : ℕ) :
    om.om (x ^ n) = om.om x ^ n := by
  induction n with
  | zero => simpa using teichmullerMap_one₂ om
  | succ n ih => rw [pow_succ, om.mul, ih, pow_succ]

theorem teichmullerMap_ne_zero (om : TeichmullerMapData k p) (x : AlgebraicClosure k) (hx : x ≠ 0) : om.om x ≠ 0 := by
  obtain ⟨n, hn, h⟩ := om.root x hx
  intro h0
  rw [h0, zero_pow] at h
  · exact zero_ne_one h
  · have : 2 ≤ p ^ n := by
      calc 2 ≤ p := (Fact.out : p.Prime).two_le
        _ ≤ p ^ n := Nat.le_self_pow (by omega) p
    omega

variable [Fintype k]

theorem teichmuller_algebraMap_mem_wittRing (om : TeichmullerMapData k p) (b : k) :
    om.om (algebraMap k (AlgebraicClosure k) b) ∈ TeichmullerWittSubring k om (Nat.card k) := by
  apply Subring.subset_closure
  refine Or.inr ⟨_, ?_, rfl⟩
  show (algebraMap k (AlgebraicClosure k) b) ^ Nat.card k = _
  rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

def TeichmullerUnitWitt (om : TeichmullerMapData k p) (b : k) (hb : b ≠ 0) : (TeichmullerWittSubring k om (Nat.card k))ˣ where
  val := ⟨_, teichmuller_algebraMap_mem_wittRing om b⟩
  inv := ⟨_, teichmuller_algebraMap_mem_wittRing om b⁻¹⟩
  val_inv := Subtype.ext (by
    simp only [MulMemClass.mk_mul_mk, OneMemClass.coe_one]
    rw [← om.mul, ← map_mul, mul_inv_cancel₀ hb, map_one, teichmullerMap_one₂])
  inv_val := Subtype.ext (by
    simp only [MulMemClass.mk_mul_mk, OneMemClass.coe_one]
    rw [← om.mul, ← map_mul, inv_mul_cancel₀ hb, map_one, teichmullerMap_one₂])

theorem teichmullerUnitWitt_pow (om : TeichmullerMapData k p) (b : k) (hb : b ≠ 0) :
    TeichmullerUnitWitt om b hb ^ (Nat.card k - 1) = 1 := by
  apply Units.ext
  apply Subtype.ext
  rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow]
  show om.om (algebraMap k (AlgebraicClosure k) b) ^ (Nat.card k - 1) = ((1 : TeichmullerWittSubring k om (Nat.card k)) : PadicAlgCl p)
  rw [← teichmullerMap_pow₂, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_sub_one_eq_one b hb,
    map_one, teichmullerMap_one₂, OneMemClass.coe_one]

theorem coe_prod_teichmuller_units {Sg : Type} (om : TeichmullerMapData k p) (f : Sg → k) (hf : ∀ d, f d ≠ 0) (u : List Sg) :
    ((((u.map (fun d => TeichmullerUnitWitt om (f d) (hf d))).prod : (TeichmullerWittSubring k om (Nat.card k))ˣ) :
      TeichmullerWittSubring k om (Nat.card k)) : PadicAlgCl p) = om.om (algebraMap k _ ((u.map f).prod)) := by
  induction u with
  | nil => simp [teichmullerMap_one₂]
  | cons d u ih =>
    simp only [List.map_cons, List.prod_cons, Units.val_mul, MulMemClass.coe_mul, ih, map_mul, om.mul]
    rfl

theorem prod_pow_digit_sum_eq_prod_map {I : Type} [Fintype I] (q : ℕ) (hq : q = Fintype.card k) (a : I → k)
    (u : List (I → Fin q)) :
    ∏ i, a i ^ (∑ pos : Fin u.length, ((u.get pos) i).val * q ^ (pos : ℕ)) =
      (u.map (fun d => ∏ i, a i ^ (d i).val)).prod := by
  subst hq
  exact prod_pow_digit_sum_card_eq_prod_map a u

end

end Hzk
end G
end PadicSections
