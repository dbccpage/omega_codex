import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ParallelogramLaw.DegreeNeg
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
namespace ParallelogramAdditionCoordinates
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A LtL_E2_B LtL_E3_A LtL_E3_B LtL_E3_C LtL_E3_D LtL_E3_E LtL_E3_F LtL_E3_G LtL_E3_H ParallelogramDegreeNegation WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K)

theorem add_coords {x1 y1 x2 y2 : L} (h1 : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x1 y1) (h2 : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x2 y2)
    (hx : x1 ≠ x2) : ∃ xw yw, HasAffineCoordinates₂ ((.some x1 y1 h1 : PtL a L) + .some x2 y2 h2) xw yw ∧
      xw = ((y1 - y2) / (x1 - x2)) ^ 2 + (1 + algebraMap K L a - x1 - x2) := by
  rw [Point.add_of_X_ne hx]
  refine ⟨_, _, ⟨_, rfl⟩, ?_⟩
  rw [slope_of_X_ne hx]
  simp only [addX, LegendreAffineCurve]
  ring

theorem sub_coords {x1 y1 x2 y2 : L} (h1 : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x1 y1) (h2 : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x2 y2)
    (hx : x1 ≠ x2) : ∃ xw yw, HasAffineCoordinates₂ ((.some x1 y1 h1 : PtL a L) - .some x2 y2 h2) xw yw ∧
      xw = ((y1 + y2) / (x1 - x2)) ^ 2 + (1 + algebraMap K L a - x1 - x2) := by
  obtain ⟨h2', e⟩ := neg_pt (algebraMap K L a) h2
  rw [sub_eq_add_neg, e]
  obtain ⟨xw, yw, hco, hxw⟩ := add_coords a h1 h2' hx
  refine ⟨xw, yw, hco, ?_⟩
  rw [hxw, sub_neg_eq_add]

variable (hF : IsFunField K L)
include hF

theorem mem_of_ord (Q : HPlace K L) {x : L} (hx : x ≠ 0) (h : 0 ≤ ord Q x) : x ∈ Q.1 :=
  (ValuationOrderLemmas.le_one_iff hF Q hx).2 h

theorem not_mem_of_ord (Q : HPlace K L) {x : L} (hx : x ≠ 0) (h : ord Q x < 0) : x ∉ Q.1 :=
  fun hm => absurd ((ValuationOrderLemmas.le_one_iff hF Q hx).1 hm) (not_le.2 h)

variable [IsAlgClosed K]

theorem e0_m (ha : IsLegendreParameter a) {w : PtL a L} (hw : IsNonconstantPoint a w) {xw yw : L} (hco : HasAffineCoordinates₂ w xw yw) {m r : L} (hx : xw = m ^ 2 + r)
    (Q : HPlace K L) (hr : r ∈ Q.1) : (m ∈ Q.1 → FibreDivisor₂ a w 0 Q = 0) ∧ (m ∉ Q.1 → FibreDivisor₂ a w 0 Q = -ord Q m) := by
  obtain ⟨h0, e0⟩ := hco
  subst e0
  constructor
  · intro hm
    apply EP_eq_zero_of_vp_ne a hF ha hw
    intro e
    have hxQ : xw ∈ Q.1 := by rw [hx]; exact Q.1.add_mem _ _ (Q.1.pow_mem hm 2) hr
    exact ((pointValue_eq_zero_iff_pole hF ha h0 Q).1 e) hxQ
  · intro hm
    have hm0 : m ≠ 0 := by rintro rfl; exact hm (zero_mem _)
    have hom : ord Q m < 0 := by
      by_contra hc; exact hm (mem_of_ord hF Q hm0 (not_lt.1 hc))
    have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
    have hom2 : ord Q (m ^ 2) = 2 * ord Q m := by rw [pow_two, ord_mul hF Q hm0 hm0]; ring
    have hor : r = 0 ∨ ord Q (m ^ 2) < ord Q r := by
      by_cases hr0 : r = 0
      · exact Or.inl hr0
      · right; rw [hom2]; have := (ValuationOrderLemmas.le_one_iff hF Q hr0).1 hr; omega
    obtain ⟨hxw0, hoxw⟩ := ord_add_eq hF Q hm2 hor
    rw [← hx, hom2] at hoxw
    rw [← hx] at hxw0
    have hxQ : xw ∉ Q.1 := not_mem_of_ord hF Q hxw0 (by omega)
    have hq0 : vp a (.some xw yw h0 : PtL a L) Q = 0 := (pointValue_eq_zero_iff_pole hF ha h0 Q).2 hxQ
    have hco0 : HasAffineCoordinates₂ ((.some xw yw h0 : PtL a L) - ct a 0) xw yw := by rw [ct_zero₂, sub_zero]; exact ⟨h0, rfl⟩
    rw [EP_eq_ord_of_vp_eq a hF ha hw hq0 hco0]
    obtain ⟨-, -, -, hox, -⟩ := pole_ord hF Q ha (LtL_E2_E.legendre_equation_of_nonsingular₂ h0) hxQ
    omega

end ParallelogramAdditionCoordinates
end PadicSections.G.LocalCurveModels
