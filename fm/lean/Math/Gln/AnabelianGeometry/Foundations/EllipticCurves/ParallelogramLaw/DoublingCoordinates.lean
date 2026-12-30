import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ParallelogramLaw.LocalOrders
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
namespace ParallelogramDoublingCoordinates
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A LtL_E2_B LtL_E3_A LtL_E3_B LtL_E3_C LtL_E3_D LtL_E3_E LtL_E3_F LtL_E3_G LtL_E3_H ParallelogramDegreeNegation ParallelogramAdditionCoordinates ParallelogramLocalOrders
open WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K)

theorem dbl_coords {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) (hy : y ≠ 0) (h2 : (2 : L) ≠ 0) :
    ∃ xw yw, HasAffineCoordinates₂ ((.some x y h : PtL a L) + .some x y h) xw yw ∧ xw = (x ^ 2 - algebraMap K L a) ^ 2 / (4 * y ^ 2) := by
  have hxy := LtL_E2_E.legendre_equation_of_nonsingular₂ h
  have hneg : y ≠ (LegendreAffineCurve (algebraMap K L a)).negY x y := by
    rw [LegendreNegation.negY_eq]; intro e; apply hy
    have : (2 : L) * y = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left h2
  rw [Point.add_of_Y_ne hneg]
  refine ⟨_, _, ⟨_, rfl⟩, ?_⟩
  rw [slope_of_Y_ne rfl hneg, LegendreNegation.negY_eq]
  simp only [addX, LegendreAffineCurve]
  have h2y : y - -y ≠ 0 := by rw [sub_neg_eq_add, ← two_mul]; exact mul_ne_zero h2 hy
  have h4 : 4 * y ^ 2 ≠ 0 := by
    have : (4 : L) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) (pow_ne_zero 2 hy)
  rw [eq_div_iff h4]
  set N := 3 * x ^ 2 + 2 * -(1 + algebraMap K L a) * x + algebraMap K L a - 0 * y with hN
  have key : ∀ s : L, s * (2 * y) = N → (s ^ 2 + 0 * s - -(1 + algebraMap K L a) - x - x) * (4 * y ^ 2) =
      (x ^ 2 - algebraMap K L a) ^ 2 := by
    intro s hs
    linear_combination (s * (2 * y) + N) * hs + (4 * (1 + algebraMap K L a - 2 * x)) * hxy
  apply key
  rw [show y - -y = 2 * y by ring]
  field_simp

end ParallelogramDoublingCoordinates
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
namespace ParallelogramDoublingCoordinates
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A LtL_E2_B LtL_E3_A LtL_E3_B LtL_E3_C LtL_E3_D LtL_E3_E LtL_E3_F LtL_E3_G LtL_E3_H ParallelogramDegreeNegation ParallelogramAdditionCoordinates ParallelogramLocalOrders
open WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K)

theorem mem_range_algebraMap_of_Co_ct (P : Pt a) {xw yw : L} (h : HasAffineCoordinates₂ (ct a P : PtL a L) xw yw) : xw ∈ Set.range (algebraMap K L) := by
  rcases P with _ | ⟨c, d, hcd⟩
  · obtain ⟨h0, e⟩ := h
    have e' : (ct a (0 : Pt a) : PtL a L) = .some xw yw h0 := e
    rw [ct_zero₂] at e'; cases e'
  · obtain ⟨h', e'⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap K L) (a := a) rfl hcd
    have hco : HasAffineCoordinates₂ (ct a (.some c d hcd) : PtL a L) (algebraMap K L c) (algebraMap K L d) := ⟨h', e'⟩
    exact ⟨c, (LtL_E3_B.co_eq (algebraMap K L a) hco h).1⟩

theorem two_ne (ha : IsLegendreParameter a) : (2 : L) ≠ 0 := by
  intro h; apply ha.1; apply (algebraMap K L).injective; rw [map_ofNat, h, map_zero]

variable (hF : IsFunField K L)
include hF

theorem ord_doubling_x_coordinate (ha : IsLegendreParameter a) {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) (hu : IsNonconstantPoint a (.some x y h : PtL a L))
    {xw : L} (hxw : xw = (x ^ 2 - algebraMap K L a) ^ 2 / (4 * y ^ 2)) (Q : HPlace K L) :
    x ^ 2 - algebraMap K L a ≠ 0 ∧ ord Q xw = 2 * ord Q (x ^ 2 - algebraMap K L a) - 2 * ord Q y := by
  have hxnc := coord_not_mem_range_of_nonconstant a hF ha hu ⟨h, rfl⟩
  obtain ⟨-, hy0, -⟩ := coord_ne_zero_of_nonconstant a hF ha hu ⟨h, rfl⟩
  have hN : x ^ 2 - algebraMap K L a ≠ 0 := by
    intro e; apply hxnc
    apply hF.2.2
    refine ⟨X ^ 2 - C a, X_pow_sub_C_ne_zero (by norm_num) a, ?_⟩
    simp [e]
  have h4 : (4 : L) = algebraMap K L 4 := by rw [map_ofNat]
  have h40 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero ha.1 ha.1
  have h4L : (4 : L) ≠ 0 := by rw [h4]; exact (_root_.map_ne_zero _).2 h40
  refine ⟨hN, ?_⟩
  rw [hxw, div_eq_mul_inv, ord_mul hF Q (pow_ne_zero 2 hN) (inv_ne_zero (mul_ne_zero h4L (pow_ne_zero 2 hy0))),
    ord_inv hF Q (mul_ne_zero h4L (pow_ne_zero 2 hy0)), ord_mul hF Q h4L (pow_ne_zero 2 hy0),
    show (x ^ 2 - algebraMap K L a) ^ 2 = (x ^ 2 - algebraMap K L a) * (x ^ 2 - algebraMap K L a) from pow_two _,
    show y ^ 2 = y * y from pow_two y, ord_mul hF Q hN hN, ord_mul hF Q hy0 hy0, h4, ord_cst hF Q h40]
  ring

theorem pole_calc (ha : IsLegendreParameter a) {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) (hu : IsNonconstantPoint a (.some x y h : PtL a L))
    {xw : L} (hxw : xw = (x ^ 2 - algebraMap K L a) ^ 2 / (4 * y ^ 2)) (Q : HPlace K L) (hx : x ∉ Q.1) :
    ord Q xw = -2 * ord Q (x / y) := by
  obtain ⟨hN, hxo⟩ := ord_doubling_x_coordinate a hF ha h hu hxw Q
  obtain ⟨hx0, -, hpos, hox, hoy⟩ := pole_ord hF Q ha (LtL_E2_E.legendre_equation_of_nonsingular₂ h) hx
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have hx2o : ord Q (x ^ 2) = 2 * ord Q x := by rw [pow_two, ord_mul hF Q hx0 hx0]; ring
  have e := ord_add_eq hF Q hx2 (y := -algebraMap K L a)
    (Or.inr (by rw [ord_neg hF, ord_cst hF Q ha.2.1, hx2o]; omega))
  rw [← sub_eq_add_neg] at e
  rw [hxo, e.2, hx2o]; omega

variable [IsAlgClosed K]

theorem e0_x (ha : IsLegendreParameter a) {w : PtL a L} (hw : IsNonconstantPoint a w) {xw yw : L} (hco : HasAffineCoordinates₂ w xw yw) (Q : HPlace K L) :
    (xw ∈ Q.1 → FibreDivisor₂ a w 0 Q = 0) ∧ (xw ∉ Q.1 → 2 * FibreDivisor₂ a w 0 Q = -ord Q xw) := by
  obtain ⟨h0, e0⟩ := hco
  subst e0
  constructor
  · intro hx
    apply EP_eq_zero_of_vp_ne a hF ha hw
    intro e; exact ((pointValue_eq_zero_iff_pole hF ha h0 Q).1 e) hx
  · intro hx
    have hq0 : vp a (.some xw yw h0 : PtL a L) Q = 0 := (pointValue_eq_zero_iff_pole hF ha h0 Q).2 hx
    have hco0 : HasAffineCoordinates₂ ((.some xw yw h0 : PtL a L) - ct a 0) xw yw := by rw [ct_zero₂, sub_zero]; exact ⟨h0, rfl⟩
    rw [EP_eq_ord_of_vp_eq a hF ha hw hq0 hco0]
    obtain ⟨-, -, -, hox, -⟩ := pole_ord hF Q ha (LtL_E2_E.legendre_equation_of_nonsingular₂ h0) hx
    omega

theorem isNonconstantPoint_double (ha : IsLegendreParameter a) {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) (hu : IsNonconstantPoint a (.some x y h : PtL a L)) :
    IsNonconstantPoint a ((.some x y h : PtL a L) + .some x y h) := by
  obtain ⟨-, hy0, -⟩ := coord_ne_zero_of_nonconstant a hF ha hu ⟨h, rfl⟩
  obtain ⟨xw, yw, hco, hxw⟩ := dbl_coords a h hy0 (two_ne a ha)
  obtain ⟨Qp, hQp⟩ := exists_pole hF (coord_not_mem_range_of_nonconstant a hF ha hu ⟨h, rfl⟩)
  have ho := pole_calc a hF ha h hu hxw Qp hQp
  obtain ⟨-, -, hpos, -, -⟩ := pole_ord hF Qp ha (LtL_E2_E.legendre_equation_of_nonsingular₂ h) hQp
  intro hn
  obtain ⟨P, hP⟩ := hn
  rw [← hP] at hco
  obtain ⟨c, hc⟩ := mem_range_algebraMap_of_Co_ct a P hco
  have : ord Qp xw = 0 := by
    by_cases hc0 : c = 0
    · exfalso
      obtain ⟨hN, -⟩ := ord_doubling_x_coordinate a hF ha h hu hxw Qp
      obtain ⟨-, hy0', -⟩ := coord_ne_zero_of_nonconstant a hF ha hu ⟨h, rfl⟩
      have : xw ≠ 0 := by
        rw [hxw]; exact div_ne_zero (pow_ne_zero 2 hN) (mul_ne_zero (by
          have : (4 : L) = 2 * 2 := by norm_num
          rw [this]; exact mul_ne_zero (two_ne a ha) (two_ne a ha)) (pow_ne_zero 2 hy0'))
      apply this; rw [← hc, hc0, map_zero]
    · rw [← hc]; exact ord_cst hF Qp hc0
  omega

end ParallelogramDoublingCoordinates
end PadicSections.G.LocalCurveModels
