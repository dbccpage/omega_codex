import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPullback.LocalOrders
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace LtL_E3_D
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A LtL_E3_A LtL_E3_B LtL_E3_C WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K)

theorem val_sub_cst {Q : HPlace K L} {x : L} {x1 : K} (h : Val Q x x1) (x0 : K) : Val Q (x - algebraMap K L x0) (x1 - x0) := by
  have := val_add Q h (val_cst Q (-x0))
  rwa [map_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at this

theorem neg_pt {x0 y0 : K} (hP : (LegendreAffineCurve a).Nonsingular x0 y0) :
    ∃ hP' : (LegendreAffineCurve a).Nonsingular x0 (-y0), -(Point.some x0 y0 hP : Pt a) = .some x0 (-y0) hP' := by
  have h1 := ((LegendreAffineCurve a).nonsingular_neg x0 y0).2 hP
  rw [LegendreNegation.negY_eq] at h1
  refine ⟨h1, ?_⟩
  rw [Point.neg_some]
  exact LegendreNegation.some_eq _ _ rfl (LegendreNegation.negY_eq a x0 y0)

theorem y_sq {x0 y0 y1 : K} (hP : (LegendreAffineCurve a).Nonsingular x0 y0) (hR : (LegendreAffineCurve a).Nonsingular x0 y1) : y1 = y0 ∨ y1 = -y0 := by
  have e1 := LtL_E2_E.legendre_equation_of_nonsingular₂ hP
  have e2 := LtL_E2_E.legendre_equation_of_nonsingular₂ hR
  have : (y1 - y0) * (y1 + y0) = 0 := by linear_combination e2 - e1
  rcases mul_eq_zero.1 this with h | h
  · left; linear_combination h
  · right; linear_combination h

variable (hF : IsFunField K L) [IsAlgClosed K]
include hF

theorem c1 (hE1 : E1) (ha : IsLegendreParameter a) {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) (hu : IsNonconstantPoint a (.some x y h : PtL a L))
    {x0 y0 : K} (hP : (LegendreAffineCurve a).Nonsingular x0 y0) (Q : HPlace K L) :
    ord Q (x - algebraMap K L x0) = FibreDivisor₂ a (.some x y h : PtL a L) (.some x0 y0 hP) Q +
      FibreDivisor₂ a (.some x y h : PtL a L) (-(.some x0 y0 hP)) Q - 2 * FibreDivisor₂ a (.some x y h : PtL a L) 0 Q := by
  obtain ⟨hP', hneg⟩ := neg_pt a hP
  rw [hneg]
  have hnz : ∀ {x' y' : K} (hh : (LegendreAffineCurve a).Nonsingular x' y'), (Point.some x' y' hh : Pt a) ≠ 0 := fun _ e => by cases e
  rcases hq : vp a (.some x y h : PtL a L) Q with _ | ⟨x1, y1, hR⟩
  ·
    have hq0 : vp a (.some x y h : PtL a L) Q = 0 := hq
    have hx : x ∉ Q.1 := (pointValue_eq_zero_iff_pole hF ha h Q).1 hq0
    have hco : HasAffineCoordinates₂ ((.some x y h : PtL a L) - ct a 0) x y := by rw [ct_zero₂, sub_zero]; exact ⟨h, rfl⟩
    rw [EP_eq_ord_of_vp_eq a hF ha hu hq0 hco, EP_eq_zero_of_vp_ne a hF ha hu (by rw [hq0]; exact (hnz hP).symm),
      EP_eq_zero_of_vp_ne a hF ha hu (by rw [hq0]; exact (hnz hP').symm)]
    obtain ⟨hx0, -, -, hox, -⟩ := pole_ord hF Q ha (LtL_E2_E.legendre_equation_of_nonsingular₂ h) hx
    have hoxn : ord Q x < 0 := by
      by_contra hc; exact hx ((ValuationOrderLemmas.le_one_iff hF Q hx0).2 (not_lt.1 hc))
    have e := ord_add_eq hF Q hx0 (y := -algebraMap K L x0) (by
      by_cases hz : x0 = 0
      · left; rw [hz, map_zero, neg_zero]
      · right; rw [ord_neg hF, ord_cst hF Q hz]; exact hoxn)
    rw [← sub_eq_add_neg] at e
    rw [e.2, hox]; ring
  · have hq' : vp a (.some x y h : PtL a L) Q = .some x1 y1 hR := hq
    obtain ⟨hvx, hvy⟩ := val_of_vp_eq_some a h hR Q hq'
    have h00 : FibreDivisor₂ a (.some x y h : PtL a L) 0 Q = 0 := EP_eq_zero_of_vp_ne a hF ha hu (by rw [hq']; exact hnz hR)
    by_cases hx10 : x1 = x0
    · have hR0 : (LegendreAffineCurve a).Nonsingular x0 y1 := hx10 ▸ hR
      have hRe : (Point.some x1 y1 hR : Pt a) = .some x0 y1 hR0 := LegendreNegation.some_eq hR hR0 hx10 rfl
      rw [hRe] at hq'
      by_cases hy0 : y0 = 0
      · have hPP : (Point.some x0 (-y0) hP' : Pt a) = .some x0 y0 hP := LegendreNegation.some_eq _ _ rfl (by rw [hy0, neg_zero])
        have hRP : (Point.some x0 y1 hR0 : Pt a) = .some x0 y0 hP := by
          rcases y_sq a hP hR0 with hy | hy
          · exact LegendreNegation.some_eq _ _ rfl hy
          · exact LegendreNegation.some_eq _ _ rfl (by rw [hy, hy0, neg_zero])
        rw [hRP] at hq'
        rw [hPP, h00]
        obtain ⟨e1, e2⟩ := (ll a hF hE1 ha h hu hP hq').2 hy0
        rw [e1, e2]; ring
      · have h2 : y0 ≠ -y0 := by
          intro e; apply hy0
          have : (2 : K) * y0 = 0 := by linear_combination e
          exact (mul_eq_zero.1 this).resolve_left ha.1
        rcases y_sq a hP hR0 with hy | hy
        · have hRP : (Point.some x0 y1 hR0 : Pt a) = .some x0 y0 hP := LegendreNegation.some_eq _ _ rfl hy
          rw [hRP] at hq'
          have hoff : vp a (.some x y h : PtL a L) Q ≠ .some x0 (-y0) hP' := by
            rw [hq']; intro e; simp only [Point.some.injEq] at e; exact h2 e.2
          rw [EP_eq_zero_of_vp_ne a hF ha hu hoff, h00, (ll a hF hE1 ha h hu hP hq').1 hy0]; ring
        · have hRP : (Point.some x0 y1 hR0 : Pt a) = .some x0 (-y0) hP' := LegendreNegation.some_eq _ _ rfl hy
          rw [hRP] at hq'
          have hoff : vp a (.some x y h : PtL a L) Q ≠ .some x0 y0 hP := by
            rw [hq']; intro e; simp only [Point.some.injEq] at e; exact h2 e.2.symm
          rw [EP_eq_zero_of_vp_ne a hF ha hu hoff, h00, (ll a hF hE1 ha h hu hP' hq').1 (neg_ne_zero.2 hy0)]; ring
    · have hoffP : vp a (.some x y h : PtL a L) Q ≠ .some x0 y0 hP := by
        rw [hq']; intro e; simp only [Point.some.injEq] at e; exact hx10 e.1
      have hoffP' : vp a (.some x y h : PtL a L) Q ≠ .some x0 (-y0) hP' := by
        rw [hq']; intro e; simp only [Point.some.injEq] at e; exact hx10 e.1
      have hu0 := ord_unit hF Q (val_sub_cst hvx x0) (sub_ne_zero.2 hx10)
      rw [EP_eq_zero_of_vp_ne a hF ha hu hoffP, EP_eq_zero_of_vp_ne a hF ha hu hoffP', h00, hu0.2]; ring

end LtL_E3_D
end PadicSections.G.LocalCurveModels
