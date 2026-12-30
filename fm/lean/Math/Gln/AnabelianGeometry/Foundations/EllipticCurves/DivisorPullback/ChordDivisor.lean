import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPullback.VerticalLineDivisor
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace LtL_E3_E
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A LtL_E3_A LtL_E3_B LtL_E3_C LtL_E3_D WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K)

theorem prod_id {x y : L} (hxy : y ^ 2 = x * (x - 1) * (x - algebraMap K L a)) (xs : Fin 3 → K) (m c : K)
    (hprod : ∏ i, (X - C (xs i)) = X * (X - 1) * (X - C a) - (C m * X + C c) ^ 2) :
    (y - algebraMap K L m * x - algebraMap K L c) * (-y - algebraMap K L m * x - algebraMap K L c) =
      -((x - algebraMap K L (xs 0)) * (x - algebraMap K L (xs 1)) * (x - algebraMap K L (xs 2))) := by
  have e := congrArg (aeval x) hprod
  rw [Fin.prod_univ_three] at e
  simp only [map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C, map_one] at e
  linear_combination e - hxy

variable (hF : IsFunField K L)
include hF

theorem vlt (Q : HPlace K L) {p q : L} (hp : p ≠ 0) (h : Q.1.valuation q < Q.1.valuation p) :
    p + q ≠ 0 ∧ ord Q (p + q) = ord Q p := by
  have hv : Q.1.valuation (p + q) = Q.1.valuation p := Valuation.map_add_eq_of_lt_left _ h
  have hpq : p + q ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv
    exact (ne_of_gt (zero_lt_iff.2 (by simpa using hp))) hv.symm
  obtain ⟨t, ht⟩ := exU hF Q
  exact ⟨hpq, ord_eq_of hF Q hpq ht (by rw [hv, ord_spec hF Q hp ht])⟩

theorem ord_neg_mul_mul (Q : HPlace K L) {p q r : L} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    ord Q (-(p * q * r)) = ord Q p + ord Q q + ord Q r := by
  rw [ord_neg hF, ord_mul hF Q (mul_ne_zero hp hq) hr, ord_mul hF Q hp hq]

end LtL_E3_E
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace LtL_E3_E
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A LtL_E3_A LtL_E3_B LtL_E3_C LtL_E3_D WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K)

theorem val_lin {Q : HPlace K L} {x y : L} {x1 y1 : K} (hvx : Val Q x x1) (hvy : Val Q y y1) (s m c : K) :
    Val Q (algebraMap K L s * y - algebraMap K L m * x - algebraMap K L c) (s * y1 - m * x1 - c) := by
  have := val_add Q (val_add Q (val_mul Q (val_cst Q s) hvy) (val_mul Q (val_cst Q (-m)) hvx)) (val_cst Q (-c))
  have e1 : algebraMap K L s * y - algebraMap K L m * x - algebraMap K L c =
      algebraMap K L s * y + algebraMap K L (-m) * x + algebraMap K L (-c) := by simp only [map_neg]; ring
  have e2 : s * y1 - m * x1 - c = s * y1 + (-m) * x1 + (-c) := by ring
  rw [e1, e2]; exact this

variable (hF : IsFunField K L) [IsAlgClosed K]
include hF

theorem c2 (hE1 : E1) (ha : IsLegendreParameter a) {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) (hu : IsNonconstantPoint a (.some x y h : PtL a L))
    (xs ys : Fin 3 → K) (hs : ∀ i, (LegendreAffineCurve a).Nonsingular (xs i) (ys i)) (m c : K) (hl : ∀ i, ys i = m * xs i + c)
    (hprod : ∏ i, (X - C (xs i)) = X * (X - 1) * (X - C a) - (C m * X + C c) ^ 2) (Q : HPlace K L) :
    y - algebraMap K L m * x - algebraMap K L c ≠ 0 ∧
    ord Q (y - algebraMap K L m * x - algebraMap K L c) = FibreDivisor₂ a (.some x y h : PtL a L) (.some (xs 0) (ys 0) (hs 0)) Q +
      FibreDivisor₂ a (.some x y h : PtL a L) (.some (xs 1) (ys 1) (hs 1)) Q + FibreDivisor₂ a (.some x y h : PtL a L) (.some (xs 2) (ys 2) (hs 2)) Q -
      3 * FibreDivisor₂ a (.some x y h : PtL a L) 0 Q := by
  have hxy := LtL_E2_E.legendre_equation_of_nonsingular₂ h
  have hpr := prod_id a hxy xs m c hprod
  have hxnc := coord_not_mem_range_of_nonconstant a hF ha hu ⟨h, rfl⟩
  have hxi : ∀ i, x - algebraMap K L (xs i) ≠ 0 := fun i e => hxnc ⟨xs i, (sub_eq_zero.1 e).symm⟩
  have hp0 : (x - algebraMap K L (xs 0)) * (x - algebraMap K L (xs 1)) * (x - algebraMap K L (xs 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hxi 0) (hxi 1)) (hxi 2)
  have hl0 : y - algebraMap K L m * x - algebraMap K L c ≠ 0 := fun e => hp0 (by rw [e, zero_mul] at hpr; exact (neg_eq_zero.1 hpr.symm))
  have hl1 : -y - algebraMap K L m * x - algebraMap K L c ≠ 0 := fun e => hp0 (by rw [e, mul_zero] at hpr; exact (neg_eq_zero.1 hpr.symm))
  refine ⟨hl0, ?_⟩
  have hsum : ord Q (y - algebraMap K L m * x - algebraMap K L c) + ord Q (-y - algebraMap K L m * x - algebraMap K L c) =
      ord Q (x - algebraMap K L (xs 0)) + ord Q (x - algebraMap K L (xs 1)) + ord Q (x - algebraMap K L (xs 2)) := by
    rw [← ord_mul hF Q hl0 hl1, hpr, ord_neg_mul_mul hF Q (hxi 0) (hxi 1) (hxi 2)]
  have hc1 := fun i => c1 a hF hE1 ha h hu (hs i) Q
  choose hPn hneg using fun i => neg_pt a (hs i)
  have hnz : ∀ {x' y' : K} (hh : (LegendreAffineCurve a).Nonsingular x' y'), (Point.some x' y' hh : Pt a) ≠ 0 := fun _ e => by cases e
  obtain ⟨-, hy0, -⟩ := coord_ne_zero_of_nonconstant a hF ha hu ⟨h, rfl⟩
  rcases hq : vp a (.some x y h : PtL a L) Q with _ | ⟨x1, y1, hR⟩
  · have hq0 : vp a (.some x y h : PtL a L) Q = 0 := hq
    have hx : x ∉ Q.1 := (pointValue_eq_zero_iff_pole hF ha h Q).1 hq0
    have hco : HasAffineCoordinates₂ ((.some x y h : PtL a L) - ct a 0) x y := by rw [ct_zero₂, sub_zero]; exact ⟨h, rfl⟩
    have hoff : ∀ i, FibreDivisor₂ a (.some x y h : PtL a L) (.some (xs i) (ys i) (hs i)) Q = 0 :=
      fun i => EP_eq_zero_of_vp_ne a hF ha hu (by rw [hq0]; exact (hnz (hs i)).symm)
    rw [hoff 0, hoff 1, hoff 2, EP_eq_ord_of_vp_eq a hF ha hu hq0 hco]
    obtain ⟨hx0, -, hpos, hox, hoy⟩ := pole_ord hF Q ha hxy hx
    have hvx1 : 1 < Q.1.valuation x := by
      by_contra hc; exact hx ((Q.1.valuation_le_one_iff _).1 (not_lt.1 hc))
    have hxy' : Q.1.valuation x < Q.1.valuation y := val_lt_of_ord_lt hF Q hy0 hx0 (by omega)
    have hb : Q.1.valuation (-(algebraMap K L m * x + algebraMap K L c)) < Q.1.valuation y := by
      rw [Valuation.map_neg]
      refine lt_of_le_of_lt ?_ hxy'
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul]; exact mul_le_of_le_one_left' ((Q.1.valuation_le_one_iff _).2 (Q.2.1 m))
      · exact le_trans ((Q.1.valuation_le_one_iff _).2 (Q.2.1 c)) hvx1.le
    have e := (vlt hF Q hy0 hb).2
    rw [show y + -(algebraMap K L m * x + algebraMap K L c) = y - algebraMap K L m * x - algebraMap K L c by ring] at e
    rw [e, hoy]; ring
  have hq' : vp a (.some x y h : PtL a L) Q = .some x1 y1 hR := hq
  obtain ⟨hvx, hvy⟩ := val_of_vp_eq_some a h hR Q hq'
  have h00 : FibreDivisor₂ a (.some x y h : PtL a L) 0 Q = 0 := EP_eq_zero_of_vp_ne a hF ha hu (by rw [hq']; exact hnz hR)
  rw [h00] at hc1 ⊢
  have hv0 := val_lin hvx hvy 1 m c
  rw [map_one, one_mul, one_mul] at hv0
  have hv1 := val_lin hvx hvy (-1) m c
  rw [map_neg, map_one, neg_one_mul, neg_one_mul] at hv1
  by_cases hr : y1 - m * x1 - c = 0
  · by_cases hy1 : y1 = 0
    ·
      have hRR : -(Point.some x1 y1 hR : Pt a) = .some x1 y1 hR := by
        obtain ⟨hR', e⟩ := neg_pt a hR
        rw [e]; exact LegendreNegation.some_eq _ _ rfl (by rw [hy1, neg_zero])
      have hsym : ∀ P : Pt a, FibreDivisor₂ a (.some x y h : PtL a L) (-P) Q = FibreDivisor₂ a (.some x y h : PtL a L) P Q := by
        intro P
        by_cases hP : P = .some x1 y1 hR
        · rw [hP, hRR]
        · rw [EP_eq_zero_of_vp_ne a hF ha hu (by
            rw [hq']; intro e; apply hP; rw [← neg_neg P, ← e, hRR]), EP_eq_zero_of_vp_ne a hF ha hu (by rw [hq']; exact fun e => hP e.symm)]
      have hl2 := (ll a hF hE1 ha h hu hR hq').2 hy1
      have hoy : 0 < ord Q y := ord_pos_of_val hF Q hy0 (by rw [← hy1]; exact hvy)
      have hmc : algebraMap K L m * x + algebraMap K L c = algebraMap K L m * (x - algebraMap K L x1) := by
        have : m * x1 + c = 0 := by rw [← hy1]; linear_combination -hr
        have e := congrArg (algebraMap K L) this
        rw [map_add, map_mul, map_zero] at e
        linear_combination e
      have hterm : -(algebraMap K L m * (x - algebraMap K L x1)) = 0 ∨ ord Q y < ord Q (-(algebraMap K L m * (x - algebraMap K L x1))) := by
        by_cases hm : m = 0
        · left; rw [hm, map_zero, zero_mul, neg_zero]
        · right
          have hx1' : x - algebraMap K L x1 ≠ 0 := fun e => hxnc ⟨x1, (sub_eq_zero.1 e).symm⟩
          rw [ord_neg hF, ord_mul hF Q ((_root_.map_ne_zero _).2 hm) hx1', ord_cst hF Q hm, hl2.2]; omega
      have e0 := (ord_add_eq hF Q hy0 hterm).2
      have e1 := (ord_add_eq hF Q (neg_ne_zero.2 hy0) (y := -(algebraMap K L m * (x - algebraMap K L x1))) (by
        rcases hterm with h' | h'
        · exact Or.inl h'
        · right; rw [ord_neg hF Q y]; exact h')).2
      rw [ord_neg hF Q y] at e1
      rw [show y + -(algebraMap K L m * (x - algebraMap K L x1)) = y - algebraMap K L m * x - algebraMap K L c by
        rw [← hmc]; ring] at e0
      rw [show -y + -(algebraMap K L m * (x - algebraMap K L x1)) = -y - algebraMap K L m * x - algebraMap K L c by
        rw [← hmc]; ring] at e1
      rw [hc1 0, hc1 1, hc1 2, hsym, hsym, hsym, e0, e1] at hsum
      rw [e0]; omega
    ·
      have h2 : -y1 - m * x1 - c ≠ 0 := by
        intro e; apply hy1
        have : (2 : K) * y1 = 0 := by linear_combination hr - e
        exact (mul_eq_zero.1 this).resolve_left ha.1
      have hu1 := (ord_unit hF Q hv1 h2).2
      have hoffn : ∀ i, FibreDivisor₂ a (.some x y h : PtL a L) (-(.some (xs i) (ys i) (hs i))) Q = 0 := by
        intro i
        rw [hneg i]
        apply EP_eq_zero_of_vp_ne a hF ha hu
        rw [hq']; intro e
        simp only [Point.some.injEq] at e
        apply hy1
        have : (2 : K) * y1 = 0 := by rw [e.1, e.2, hl i] at hr; rw [e.2, hl i]; linear_combination hr
        exact (mul_eq_zero.1 this).resolve_left ha.1
      rw [hc1 0, hc1 1, hc1 2, hoffn 0, hoffn 1, hoffn 2, hu1] at hsum
      omega
  · have hu0 := (ord_unit hF Q hv0 hr).2
    have hoff : ∀ i, FibreDivisor₂ a (.some x y h : PtL a L) (.some (xs i) (ys i) (hs i)) Q = 0 := by
      intro i
      apply EP_eq_zero_of_vp_ne a hF ha hu
      rw [hq']; intro e
      simp only [Point.some.injEq] at e
      apply hr; rw [e.1, e.2, hl i]; ring
    rw [hoff 0, hoff 1, hoff 2, hu0]; ring

end LtL_E3_E
end PadicSections.G.LocalCurveModels
