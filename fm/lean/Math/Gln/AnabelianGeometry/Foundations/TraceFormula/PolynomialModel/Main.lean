import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.NormEstimate
import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.ContractionTrace
import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.PowerCongruence

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial KummerReductionSourceData PadicNormCongruence TeichmullerPowerSums WordOperatorPolynomial FrobeniusInvariantSum ContractTraceFormula FrobeniusPowerCongruence EvalNormFactor

namespace TraceIteration

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem cT_pow_card (X : Src K) (om : TeichmullerMapData X.k p) [Fintype X.k] :
    (cT X om) ^ (Fintype.card X.k) = cT X om := by
  apply Subtype.ext
  show (om.om (algebraMap X.k (AlgebraicClosure X.k) X.c)) ^ (Fintype.card X.k) =
    om.om (algebraMap X.k (AlgebraicClosure X.k) X.c)
  rw [← teichmuller_pow, ← map_pow, FiniteField.pow_card]

theorem prime_pow_eq_zero_polynomial_baseWittLevelRing (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) : ((p : (BaseWittLevelRing X om κ)[X])) ^ κ = 0 := by
  have h1 : ((p : BaseWittLevelRing X om κ)) ^ κ = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ κ})), ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  rw [← map_natCast (C : BaseWittLevelRing X om κ →+* (BaseWittLevelRing X om κ)[X]) p, ← map_pow, h1, map_zero]

theorem trace_step (X : Src K) (om : TeichmullerMapData X.k p) [Fintype X.k] (f : ℕ) (hf : 1 ≤ f)
    (hq : Fintype.card X.k = p ^ f) (κ : ℕ) (u : List (SiV X)) (m : ℕ)
    (hst : ∀ x ∈ (TargetPolynomialModel X om).L κ, ((TargetPolynomialModel X om).ModelWordOperator κ u ^ m) x ∈ (TargetPolynomialModel X om).L κ) :
    LinearMap.trace _ _ (((TargetPolynomialModel X om).ModelWordOperator κ u ^ m).restrict hst) =
      Ideal.Quotient.mk _ (∑ j ∈ Finset.range (3 * qq X ^ (κ - 1) + 1),
        (BranchPolynomialPow (cT X om) (qq X ^ (κ - 1))
          (fun w => xr (qq X) (fun d w => (d w).val) u w *
            ∑ j ∈ Finset.range m, (qq X ^ u.length) ^ j)).coeff
          (j * qq X ^ (u.length * m) - j)) := by
  have hqq : qq X = p ^ f := by rw [qq, Nat.card_eq_fintype_card, hq]
  have hq0 : qq X ≠ 0 := by rw [hqq]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hp : p.Prime := Fact.out
  have hz := prime_pow_eq_zero_polynomial_baseWittLevelRing X om κ
  have E1 : ((Polynomial.X ^ qq X - 1 : (BaseWittLevelRing X om κ)[X])) ^ (qq X ^ (κ - 1)) =
      (Polynomial.X - 1) ^ (qq X * qq X ^ (κ - 1)) := by
    have hd := sub_pow_congr p f hp (Polynomial.X : (BaseWittLevelRing X om κ)[X]) 1
    rw [one_pow] at hd
    have := pow_congr hf hz hd
    rw [← hqq, ← pow_mul] at this
    exact this.symm
  have Ec : ((Polynomial.X ^ qq X - C (cK X om κ) : (BaseWittLevelRing X om κ)[X])) ^ (qq X ^ (κ - 1)) =
      (Polynomial.X - C (cK X om κ)) ^ (qq X * qq X ^ (κ - 1)) := by
    have hd := sub_pow_congr p f hp (Polynomial.X : (BaseWittLevelRing X om κ)[X]) (C (cK X om κ))
    have hc : (C (cK X om κ)) ^ (p ^ f) = C (cK X om κ) := by
      rw [← map_pow, ← hqq]
      congr 1
      show (Ideal.Quotient.mk _ (cT X om)) ^ qq X = Ideal.Quotient.mk _ (cT X om)
      have hqq' : qq X = Fintype.card X.k := Nat.card_eq_fintype_card
      rw [← map_pow, hqq', cT_pow_card]
    rw [hc] at hd
    have := pow_congr hf hz hd
    rw [← hqq, ← pow_mul] at this
    exact this.symm
  have hqv : positiveFieldSize X = qq X := by unfold positiveFieldSize; omega
  have hT : ∀ (d : SiV X) (Y : (BaseWittLevelRing X om κ)[X]), (TargetPolynomialModel X om).T d κ Y =
      contract (qq X) (BranchPolynomialPow (cK X om κ) (qq X ^ (κ - 1)) (fun w => (d w).val) * Y) := by
    intro d Y
    show contract (positiveFieldSize X) (ThreePointPowerPolynomial X om κ d * Y) = _
    rw [hqv]; rfl
  have hw := word_pow hq0 E1 Ec hT u m
  have htr := trace_contract (N := 3 * qq X ^ (κ - 1)) (pow_ne_zero (u.length * m) hq0) _
    ((TargetPolynomialModel X om).ModelWordOperator κ u ^ m) hw hst
  refine htr.trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : BranchPolynomialPow (cK X om κ) (qq X ^ (κ - 1)) (fun w => xr (qq X) (fun d w => (d w).val) u w *
      ∑ j ∈ Finset.range m, (qq X ^ u.length) ^ j) =
      (BranchPolynomialPow (cT X om) (qq X ^ (κ - 1)) (fun w => xr (qq X) (fun d w => (d w).val) u w *
      ∑ j ∈ Finset.range m, (qq X ^ u.length) ^ j)).map (Ideal.Quotient.mk _) := by
    rw [map_Hp]; rfl
  rw [e, coeff_map]

end TraceIteration

theorem TgtTr_holds : TgtTr := by
  intro p _ K _ X hX om hom κ u hκ h1 h2 m hm hst
  obtain ⟨hfin, hchar, -⟩ := hX
  haveI := hchar
  letI : Fintype X.k := Fintype.ofFinite X.k
  obtain ⟨f, -, hf⟩ := FiniteField.card X.k p
  have hqq : qq X = Fintype.card X.k := Nat.card_eq_fintype_card
  have hn : 1 ≤ u.length := by
    rcases u with _ | ⟨d, u⟩
    · simp [xv] at h1
    · simp
  refine ⟨_, TraceIteration.trace_step X om f f.one_le hf κ u m hst, ?_⟩
  rw [xr_val_eq_xv X u]
  set tt : W0 X om := ∑ j ∈ Finset.range (3 * qq X ^ (κ - 1) + 1),
    (BranchPolynomialPow (cT X om) (qq X ^ (κ - 1))
      (fun w => xv X u w * ∑ j ∈ Finset.range m, (qq X ^ u.length) ^ j)).coeff
      (j * qq X ^ (u.length * m) - j) with htt
  have hW := norm_baseWittRing_le_one X om tt
  have hcoe : (tt : PadicAlgCl p) = ∑ j ∈ Finset.range (3 * Fintype.card X.k ^ (κ - 1) + 1),
      (BranchPolynomialPow (om.om (algebraMap X.k (AlgebraicClosure X.k) X.c)) (Fintype.card X.k ^ (κ - 1))
        (fun w => xv X u w * ∑ j ∈ Finset.range m, (Fintype.card X.k ^ u.length) ^ j)).coeff
          (j * (Fintype.card X.k ^ u.length) ^ m - j) := by
    rw [htt, AddSubmonoidClass.coe_finsetSum, ← hqq, ← pow_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show om.om (algebraMap X.k (AlgebraicClosure X.k) X.c) = (W0 X om).subtype (cT X om) from rfl,
      ← map_Hp, coeff_map]
    rfl
  have ha : ∀ w, xv X u w + 1 ≤ Fintype.card X.k ^ u.length := by
    intro w
    rw [← hqq, ← xr_val_eq_xv X u]
    exact xr_add_one_le_pow_length _ _ (fun d w => (d w).isLt) u w
  have key := norm_part om hom X.c f f.one_le hf u.length m κ hn hm hκ (xv X u) ha h1 h2
    (tt : PadicAlgCl p) hW hcoe
  rw [← hqq] at key
  exact key

end Hzk
end G
end PadicSections
