import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialContraction.TeichmullerConstant
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialContraction.StablePart

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem nontrivial_Wv_one (S : Src K) (hS : SrcAx p S) (om : TeichmullerMapData S.k p) : Nontrivial (BaseWittLevelRing S om 1) :=
  Ideal.Quotient.nontrivial_iff.2 (by rw [Ne, Ideal.span_singleton_eq_top, pow_one]; exact not_isUnit_prime_baseWittRing S hS om)

theorem natCast_prime_baseWittLevelRing_one (S : Src K) (om : TeichmullerMapData S.k p) : ((p : ℕ) : BaseWittLevelRing S om 1) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _) p, Ideal.Quotient.eq_zero_iff_mem, pow_one]
  exact Ideal.mem_span_singleton_self _

theorem coefficientRingHypotheses_baseWittLevelRing (S : Src K) (hS : SrcAx p S) (om : TeichmullerMapData S.k p) :
    CoefficientRingHypotheses (BaseWittLevelRing S om 1) (qq S) (cK S om 1) := by
  obtain ⟨h3, hzq, _, hz1, hzq1⟩ := teichmullerOfParam_pow_eq_and_ne S hS om
  have hchk := hS.2.1
  haveI := nontrivial_Wv_one S hS om
  haveI : CharP (BaseWittLevelRing S om 1) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (natCast_prime_baseWittLevelRing_one S om)
  have hfin : Finite S.k := hS.1
  letI : Fintype S.k := Fintype.ofFinite S.k
  obtain ⟨n, _, hn⟩ := FiniteField.card S.k p
  have hqf : qq S = p ^ (n : ℕ) := by show Nat.card S.k = _; rw [Nat.card_eq_fintype_card, hn]
  have hcT : (cT S om) ^ (qq S - 1) = 1 := Subtype.ext (by simpa [cT] using hzq1)
  have hcq : (cT S om) ^ qq S = cT S om := Subtype.ext (by simpa [cT] using hzq)
  have hcb1 : (cK S om 1) ^ (qq S - 1) = 1 := by unfold cK; rw [← map_pow, hcT, map_one]
  have hcbq : (cK S om 1) ^ qq S = cK S om 1 := by unfold cK; rw [← map_pow, hcq]
  have hfr : ∀ w : BaseWittLevelRing S om 1, w ^ qq S = w → (X - C w) ^ qq S = X ^ qq S - C w := by
    intro w hw
    rw [hqf, sub_pow_char_pow, ← C_pow, ← hqf, hw]
  have hq0 : ((qq S : ℕ) : BaseWittLevelRing S om 1) = 0 := by
    rw [hqf, Nat.cast_pow, natCast_prime_baseWittLevelRing_one, zero_pow (by exact_mod_cast n.ne_zero)]
  have hgeom : ∑ i ∈ Finset.range (qq S - 1), TeichmullerOfParam S om ^ i = 0 := by
    rw [geom_sum_eq hz1, hzq1, sub_self, zero_div]
  have hW : ∑ i ∈ Finset.range (qq S - 1), (cT S om) ^ i = 0 := Subtype.ext (by simpa [cT] using hgeom)
  have hR : ∑ i ∈ Finset.range (qq S - 1), (cK S om 1) ^ i = 0 := by
    unfold cK
    simp_rw [← map_pow, ← map_sum, hW, map_zero]
  have hsh : ∑ i ∈ Finset.range (qq S - 1), (cK S om 1) ^ (i + 1) =
      cK S om 1 * ∑ i ∈ Finset.range (qq S - 1), (cK S om 1) ^ i := by
    rw [Finset.mul_sum]; simp [pow_succ']
  have key : (1 - cK S om 1) * ∑ i ∈ Finset.range (qq S - 1), ∑ j ∈ Finset.range (i + 1),
      (cK S om 1) ^ j = -1 := by
    rw [Finset.mul_sum]
    simp_rw [mul_neg_geom_sum]
    rw [Finset.sum_sub_distrib, hsh, hR, mul_zero, sub_zero]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub (by omega), hq0, Nat.cast_one, zero_sub]
  have h1c : IsUnit (1 - cK S om 1) :=
    IsUnit.of_mul_eq_one (-(∑ i ∈ Finset.range (qq S - 1), ∑ j ∈ Finset.range (i + 1),
      (cK S om 1) ^ j)) (by rw [mul_neg, key, neg_neg])
  have hneg : (-1 : BaseWittLevelRing S om 1) ^ qq S = -1 := by
    have := sub_pow_char_pow (p := p) (n := n) (0 : BaseWittLevelRing S om 1) 1
    rw [← hqf] at this
    simpa [zero_pow (by omega : qq S ≠ 0)] using this
  refine ⟨h3, ?_, ?_, hfr 1 (one_pow _), hfr _ hcbq, ?_, hcb1⟩
  · refine IsUnit.of_mul_eq_one ((cK S om 1) ^ (qq S - 2)) ?_
    rw [← pow_succ', show qq S - 2 + 1 = qq S - 1 by omega, hcb1]
  · have : cK S om 1 - 1 = -(1 - cK S om 1) := by ring
    rw [this]; exact h1c.neg
  · have h2 : (-1 : BaseWittLevelRing S om 1) ^ (qq S - 1) * (-1) = -1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hneg]
    linear_combination -h2

end Hzk
end G
end PadicSections
