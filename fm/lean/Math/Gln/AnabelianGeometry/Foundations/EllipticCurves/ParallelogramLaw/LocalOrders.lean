import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ParallelogramLaw.AdditionCoordinates
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
namespace ParallelogramLocalOrders
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A LtL_E2_B LtL_E3_A LtL_E3_B LtL_E3_C LtL_E3_D LtL_E3_E LtL_E3_F LtL_E3_G LtL_E3_H ParallelogramDegreeNegation ParallelogramAdditionCoordinates
open WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K)

theorem val_sub' {Q : HPlace K L} {f g : L} {c d : K} (hf : Val Q f c) (hg : Val Q g d) : Val Q (f - g) (c - d) := by
  have := val_add Q hf (val_mul Q (val_cst Q (-1)) hg)
  rw [map_neg, map_one, neg_one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
  exact this

variable (hF : IsFunField K L) [IsAlgClosed K]
include hF

theorem par_ord (hE1 : E1) (ha : IsLegendreParameter a) {x1 y1 x2 y2 : L} (h1 : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x1 y1)
    (h2 : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x2 y2) (hu : IsNonconstantPoint a (.some x1 y1 h1 : PtL a L)) (hv : IsNonconstantPoint a (.some x2 y2 h2 : PtL a L))
    (hp : IsNonconstantPoint a ((.some x1 y1 h1 : PtL a L) + .some x2 y2 h2)) (hm : IsNonconstantPoint a ((.some x1 y1 h1 : PtL a L) - .some x2 y2 h2))
    (hdis : ∀ Q, vp a (.some x1 y1 h1 : PtL a L) Q = 0 → vp a (.some x2 y2 h2 : PtL a L) Q ≠ 0) (Q : HPlace K L) :
    x1 - x2 ≠ 0 ∧ ord Q (x1 - x2) = FibreDivisor₂ a ((.some x1 y1 h1 : PtL a L) + .some x2 y2 h2) 0 Q +
      FibreDivisor₂ a ((.some x1 y1 h1 : PtL a L) - .some x2 y2 h2) 0 Q - 2 * FibreDivisor₂ a (.some x1 y1 h1 : PtL a L) 0 Q -
      2 * FibreDivisor₂ a (.some x2 y2 h2 : PtL a L) 0 Q := by
  have hxy1 := LtL_E2_E.legendre_equation_of_nonsingular₂ h1
  have hxy2 := LtL_E2_E.legendre_equation_of_nonsingular₂ h2
  have hΔ : x1 - x2 ≠ 0 := by
    intro e
    have hx : x1 = x2 := sub_eq_zero.1 e
    subst hx
    have : (y1 - y2) * (y1 + y2) = 0 := by linear_combination hxy1 - hxy2
    rcases mul_eq_zero.1 this with hy | hy
    · apply ne_zero_of_nonconstant a hm
      rw [LegendreNegation.some_eq h1 h2 rfl (sub_eq_zero.1 hy), sub_self]
    · apply ne_zero_of_nonconstant a hp
      obtain ⟨h2', e2⟩ := neg_pt (algebraMap K L a) h2
      have : (Point.some x1 y1 h1 : PtL a L) = -(Point.some x1 y2 h2) := by
        rw [e2]; exact LegendreNegation.some_eq _ _ rfl (by linear_combination hy)
      rw [this, neg_add_cancel]
  refine ⟨hΔ, ?_⟩
  have hx12 : x1 ≠ x2 := sub_ne_zero.1 hΔ
  obtain ⟨xp, yp, hcop, hxp⟩ := add_coords a h1 h2 hx12
  obtain ⟨xm, ym, hcom, hxm⟩ := sub_coords a h1 h2 hx12
  have co1 : HasAffineCoordinates₂ ((.some x1 y1 h1 : PtL a L) - ct a 0) x1 y1 := by rw [ct_zero₂, sub_zero]; exact ⟨h1, rfl⟩
  have co2 : HasAffineCoordinates₂ ((.some x2 y2 h2 : PtL a L) - ct a 0) x2 y2 := by rw [ct_zero₂, sub_zero]; exact ⟨h2, rfl⟩
  have hnz : ∀ {x' y' : K} (hh : (LegendreAffineCurve a).Nonsingular x' y'), (Point.some x' y' hh : Pt a) ≠ 0 := fun _ e => by cases e
  rcases hq1 : vp a (.some x1 y1 h1 : PtL a L) Q with _ | ⟨s1, t1, hR1⟩
  · have hq1' : vp a (.some x1 y1 h1 : PtL a L) Q = 0 := hq1
    have hv0 := hdis Q hq1'
    have hx1 : x1 ∉ Q.1 := (pointValue_eq_zero_iff_pole hF ha h1 Q).1 hq1'
    have hx2 : x2 ∈ Q.1 := by
      by_contra hc; exact hv0 ((pointValue_eq_zero_iff_pole hF ha h2 Q).2 hc)
    rw [EP_eq_zero_of_vp_ne a hF ha hv hv0, EP_eq_zero_of_vp_ne a hF ha hp (by rw [pointValue_add a hF hE1 ha, hq1', zero_add]; exact hv0),
      EP_eq_zero_of_vp_ne a hF ha hm (by rw [pointValue_sub a hF hE1 ha, hq1', zero_sub]; exact neg_ne_zero.2 hv0), EP_eq_ord_of_vp_eq a hF ha hu hq1' co1]
    obtain ⟨hx10, -, -, hox1, -⟩ := pole_ord hF Q ha hxy1 hx1
    have hneg : ord Q x1 < 0 := by
      by_contra hc; exact hx1 (mem_of_ord hF Q hx10 (not_lt.1 hc))
    have e := ord_add_eq hF Q hx10 (y := -x2) (by
      by_cases h0 : x2 = 0
      · left; rw [h0, neg_zero]
      · right; rw [ord_neg hF]; have := (ValuationOrderLemmas.le_one_iff hF Q h0).1 hx2; omega)
    rw [← sub_eq_add_neg] at e
    rw [e.2]; omega
  have hq1' : vp a (.some x1 y1 h1 : PtL a L) Q = .some s1 t1 hR1 := hq1
  have hx1 : x1 ∈ Q.1 := by
    by_contra hc; rw [(pointValue_eq_zero_iff_pole hF ha h1 Q).2 hc] at hq1'; cases hq1'
  rcases hq2 : vp a (.some x2 y2 h2 : PtL a L) Q with _ | ⟨s2, t2, hR2⟩
  · have hq2' : vp a (.some x2 y2 h2 : PtL a L) Q = 0 := hq2
    have hx2 : x2 ∉ Q.1 := (pointValue_eq_zero_iff_pole hF ha h2 Q).1 hq2'
    rw [EP_eq_zero_of_vp_ne a hF ha hu (by rw [hq1']; exact hnz hR1), EP_eq_zero_of_vp_ne a hF ha hp (by rw [pointValue_add a hF hE1 ha, hq2', add_zero, hq1']; exact hnz hR1),
      EP_eq_zero_of_vp_ne a hF ha hm (by rw [pointValue_sub a hF hE1 ha, hq2', sub_zero, hq1']; exact hnz hR1), EP_eq_ord_of_vp_eq a hF ha hv hq2' co2]
    obtain ⟨hx20, -, -, hox2, -⟩ := pole_ord hF Q ha hxy2 hx2
    have hneg : ord Q x2 < 0 := by
      by_contra hc; exact hx2 (mem_of_ord hF Q hx20 (not_lt.1 hc))
    have e := ord_add_eq hF Q (neg_ne_zero.2 hx20) (y := x1) (by
      by_cases h0 : x1 = 0
      · left; exact h0
      · right; rw [ord_neg hF]; have := (ValuationOrderLemmas.le_one_iff hF Q h0).1 hx1; omega)
    rw [neg_add_eq_sub, ord_neg hF] at e
    rw [e.2]; omega
  have hq2' : vp a (.some x2 y2 h2 : PtL a L) Q = .some s2 t2 hR2 := hq2
  have hx2 : x2 ∈ Q.1 := by
    by_contra hc; rw [(pointValue_eq_zero_iff_pole hF ha h2 Q).2 hc] at hq2'; cases hq2'
  obtain ⟨hvx1, hvy1⟩ := val_of_vp_eq_some a h1 hR1 Q hq1'
  obtain ⟨hvx2, hvy2⟩ := val_of_vp_eq_some a h2 hR2 Q hq2'
  rw [EP_eq_zero_of_vp_ne a hF ha hu (by rw [hq1']; exact hnz hR1), EP_eq_zero_of_vp_ne a hF ha hv (by rw [hq2']; exact hnz hR2)]
  have hr : (1 + algebraMap K L a - x1 - x2) ∈ Q.1 :=
    Q.1.sub_mem (Q.1.sub_mem (Q.1.add_mem _ _ Q.1.one_mem (Q.2.1 a)) hx1) hx2
  have hvΔ := val_sub' hvx1 hvx2
  by_cases hs : s1 = s2
  · subst hs
    have hoΔ : 0 < ord Q (x1 - x2) := ord_pos_of_val hF Q hΔ (by rw [sub_self] at hvΔ; exact hvΔ)
    have hid : (y1 - y2) * (y1 + y2) = (x1 - x2) * (x1 ^ 2 + x1 * x2 + x2 ^ 2 - (1 + algebraMap K L a) * (x1 + x2) + algebraMap K L a) := by
      linear_combination hxy1 - hxy2
    set X1 : Q.1 := ⟨x1, hx1⟩
    set X2 : Q.1 := ⟨x2, hx2⟩
    set CA : Q.1 := ⟨algebraMap K L a, Q.2.1 a⟩
    set Gq : Q.1 := X1 ^ 2 + X1 * X2 + X2 ^ 2 - (1 + CA) * (X1 + X2) + CA
    have hX1 : rs hF Q X1 = s1 := residueValue_eq_of_value hF Q hvx1
    have hX2 : rs hF Q X2 = s1 := residueValue_eq_of_value hF Q hvx2
    have hG : rs hF Q Gq = 3 * s1 ^ 2 - 2 * (1 + a) * s1 + a := by
      simp only [Gq, map_add, map_sub, map_mul, map_pow, map_one, hX1, hX2]
      rw [show rs hF Q CA = a from rs_algebraMap₂ hF Q a]; ring
    have hvG : Val Q Gq.1 (3 * s1 ^ 2 - 2 * (1 + a) * s1 + a) := by rw [← hG]; exact val_rv₂ hF Q Gq
    have hGv : Gq.1 = x1 ^ 2 + x1 * x2 + x2 ^ 2 - (1 + algebraMap K L a) * (x1 + x2) + algebraMap K L a := rfl
    rw [← hGv] at hid
    have hGQ : Gq.1 ∈ Q.1 := Gq.2
    have hR2' : (LegendreAffineCurve a).Nonsingular s1 t2 := hR2
    by_cases ht1 : t1 = 0
    · have ht2 : t2 = 0 := by
        rcases y_sq a hR1 hR2' with e | e
        · rw [e, ht1]
        · rw [e, ht1, neg_zero]
      have hns := (LegendreNegation.legendre_nonsingular_iff a s1 t1).1 hR1
      have hfd : 3 * s1 ^ 2 - 2 * (1 + a) * s1 + a ≠ 0 := by
        rcases hns.2 with h3 | h3
        · exact h3
        · exact absurd (by rw [ht1, neg_zero]) h3
      obtain ⟨hG0, hoG⟩ := ord_unit hF Q hvG hfd
      have hprod0 : (y1 - y2) * (y1 + y2) ≠ 0 := by rw [hid]; exact mul_ne_zero hΔ hG0
      have hm0 : y1 - y2 ≠ 0 := left_ne_zero_of_mul hprod0
      have hp0 : y1 + y2 ≠ 0 := right_ne_zero_of_mul hprod0
      have hsum : ord Q (y1 - y2) + ord Q (y1 + y2) = ord Q (x1 - x2) := by
        rw [← ord_mul hF Q hm0 hp0, hid, ord_mul hF Q hΔ hG0, hoG, add_zero]
      have hom1 : 0 < ord Q (y1 - y2) := ord_pos_of_val hF Q hm0 (by have := val_sub' hvy1 hvy2; rwa [ht1, ht2, sub_zero] at this)
      have hop1 : 0 < ord Q (y1 + y2) := ord_pos_of_val hF Q hp0 (by have := val_add Q hvy1 hvy2; rwa [ht1, ht2, add_zero] at this)
      have hmp : ord Q ((y1 - y2) / (x1 - x2)) = ord Q (y1 - y2) - ord Q (x1 - x2) := by
        rw [div_eq_mul_inv, ord_mul hF Q hm0 (inv_ne_zero hΔ), ord_inv hF Q hΔ]; ring
      have hmm : ord Q ((y1 + y2) / (x1 - x2)) = ord Q (y1 + y2) - ord Q (x1 - x2) := by
        rw [div_eq_mul_inv, ord_mul hF Q hp0 (inv_ne_zero hΔ), ord_inv hF Q hΔ]; ring
      rw [(e0_m a hF ha hp hcop hxp Q hr).2 (not_mem_of_ord hF Q (div_ne_zero hm0 hΔ) (by omega)),
        (e0_m a hF ha hm hcom hxm Q hr).2 (not_mem_of_ord hF Q (div_ne_zero hp0 hΔ) (by omega)), hmp, hmm]
      omega
    · have h2t : (2 : K) * t1 ≠ 0 := mul_ne_zero ha.1 ht1
      rcases y_sq a hR1 hR2' with e | e
      · obtain ⟨hp0, hop⟩ := ord_unit hF Q (val_add Q hvy1 hvy2) (by rw [e, ← two_mul]; exact h2t)
        have hmm : ord Q ((y1 + y2) / (x1 - x2)) = - ord Q (x1 - x2) := by
          rw [div_eq_mul_inv, ord_mul hF Q hp0 (inv_ne_zero hΔ), ord_inv hF Q hΔ, hop]; ring
        have hmq : (y1 - y2) / (x1 - x2) = Gq.1 * (y1 + y2)⁻¹ := by
          rw [← div_eq_mul_inv, div_eq_div_iff hΔ hp0, hid]; ring
        have hinv : (y1 + y2)⁻¹ ∈ Q.1 := mem_of_ord hF Q (inv_ne_zero hp0) (by rw [ord_inv hF Q hp0, hop, neg_zero])
        rw [(e0_m a hF ha hp hcop hxp Q hr).1 (by rw [hmq]; exact Q.1.mul_mem _ _ hGQ hinv),
          (e0_m a hF ha hm hcom hxm Q hr).2 (not_mem_of_ord hF Q (div_ne_zero hp0 hΔ) (by omega)), hmm]
        omega
      · obtain ⟨hm0, hom⟩ := ord_unit hF Q (val_sub' hvy1 hvy2) (by rw [e, sub_neg_eq_add, ← two_mul]; exact h2t)
        have hmp : ord Q ((y1 - y2) / (x1 - x2)) = - ord Q (x1 - x2) := by
          rw [div_eq_mul_inv, ord_mul hF Q hm0 (inv_ne_zero hΔ), ord_inv hF Q hΔ, hom]; ring
        have hmq : (y1 + y2) / (x1 - x2) = Gq.1 * (y1 - y2)⁻¹ := by
          rw [← div_eq_mul_inv, div_eq_div_iff hΔ hm0]; linear_combination hid
        have hinv : (y1 - y2)⁻¹ ∈ Q.1 := mem_of_ord hF Q (inv_ne_zero hm0) (by rw [ord_inv hF Q hm0, hom, neg_zero])
        rw [(e0_m a hF ha hp hcop hxp Q hr).2 (not_mem_of_ord hF Q (div_ne_zero hm0 hΔ) (by omega)),
          (e0_m a hF ha hm hcom hxm Q hr).1 (by rw [hmq]; exact Q.1.mul_mem _ _ hGQ hinv), hmp]
        omega
  · obtain ⟨-, hoΔ⟩ := ord_unit hF Q hvΔ (sub_ne_zero.2 hs)
    have hpn : vp a ((.some x1 y1 h1 : PtL a L) + .some x2 y2 h2) Q ≠ 0 := by
      rw [pointValue_add a hF hE1 ha, hq1', hq2']
      intro e
      have e2 : (Point.some s2 t2 hR2 : Pt a) = -(Point.some s1 t1 hR1) := eq_neg_of_add_eq_zero_right e
      obtain ⟨hn, hne⟩ := neg_pt a hR1
      rw [hne] at e2
      simp only [Point.some.injEq] at e2
      exact hs e2.1.symm
    have hmn : vp a ((.some x1 y1 h1 : PtL a L) - .some x2 y2 h2) Q ≠ 0 := by
      rw [pointValue_sub a hF hE1 ha, hq1', hq2']
      intro e
      have e2 := sub_eq_zero.1 e
      simp only [Point.some.injEq] at e2
      exact hs e2.1
    rw [EP_eq_zero_of_vp_ne a hF ha hp hpn, EP_eq_zero_of_vp_ne a hF ha hm hmn, hoΔ]; ring

end ParallelogramLocalOrders
end PadicSections.G.LocalCurveModels
