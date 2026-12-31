import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ParallelogramLaw.DoublingCoordinates
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
namespace ParallelogramDegreeDoubling
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A LtL_E2_B LtL_E3_A LtL_E3_B LtL_E3_C LtL_E3_D LtL_E3_E LtL_E3_F LtL_E3_G LtL_E3_H ParallelogramDegreeNegation ParallelogramAdditionCoordinates ParallelogramLocalOrders ParallelogramDoublingCoordinates
open WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K) (hF : IsFunField K L) [IsAlgClosed K]
include hF

theorem dbl_pt (hE1 : E1) (ha : IsLegendreParameter a) {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) (hu : IsNonconstantPoint a (.some x y h : PtL a L))
    (hT0 : (LegendreAffineCurve a).Nonsingular 0 0) (hT1 : (LegendreAffineCurve a).Nonsingular 1 0) (hT2 : (LegendreAffineCurve a).Nonsingular a 0) (Q : HPlace K L) :
    FibreDivisor₂ a ((.some x y h : PtL a L) + .some x y h) 0 Q = FibreDivisor₂ a (.some x y h : PtL a L) 0 Q + FibreDivisor₂ a (.some x y h : PtL a L) (.some 0 0 hT0) Q +
      FibreDivisor₂ a (.some x y h : PtL a L) (.some 1 0 hT1) Q + FibreDivisor₂ a (.some x y h : PtL a L) (.some a 0 hT2) Q := by
  have hw := isNonconstantPoint_double a hF ha h hu
  obtain ⟨-, hy0, -⟩ := coord_ne_zero_of_nonconstant a hF ha hu ⟨h, rfl⟩
  obtain ⟨xw, yw, hco, hxw⟩ := dbl_coords a h hy0 (two_ne a ha)
  obtain ⟨hN, hxo⟩ := ord_doubling_x_coordinate a hF ha h hu hxw Q
  have h4L : (4 : L) ≠ 0 := by
    have : (4 : L) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero (two_ne a ha) (two_ne a ha)
  have hxw0 : xw ≠ 0 := by rw [hxw]; exact div_ne_zero (pow_ne_zero 2 hN) (mul_ne_zero h4L (pow_ne_zero 2 hy0))
  have e0 := e0_x a hF ha hw hco Q
  have hnz : ∀ {x' y' : K} (hh : (LegendreAffineCurve a).Nonsingular x' y'), (Point.some x' y' hh : Pt a) ≠ 0 := fun _ e => by cases e
  have co0 : HasAffineCoordinates₂ ((.some x y h : PtL a L) - ct a 0) x y := by rw [ct_zero₂, sub_zero]; exact ⟨h, rfl⟩
  rcases hq : vp a (.some x y h : PtL a L) Q with _ | ⟨s, t, hR⟩
  · have hq0 : vp a (.some x y h : PtL a L) Q = 0 := hq
    have hx : x ∉ Q.1 := (pointValue_eq_zero_iff_pole hF ha h Q).1 hq0
    have ho := pole_calc a hF ha h hu hxw Q hx
    obtain ⟨-, -, hpos, -, -⟩ := pole_ord hF Q ha (LtL_E2_E.legendre_equation_of_nonsingular₂ h) hx
    have hxQ : xw ∉ Q.1 := ParallelogramAdditionCoordinates.not_mem_of_ord hF Q hxw0 (by omega)
    have e2 := e0.2 hxQ
    rw [EP_eq_ord_of_vp_eq a hF ha hu hq0 co0, EP_eq_zero_of_vp_ne a hF ha hu (by rw [hq0]; exact (hnz hT0).symm),
      EP_eq_zero_of_vp_ne a hF ha hu (by rw [hq0]; exact (hnz hT1).symm), EP_eq_zero_of_vp_ne a hF ha hu (by rw [hq0]; exact (hnz hT2).symm)]
    omega
  have hq' : vp a (.some x y h : PtL a L) Q = .some s t hR := hq
  obtain ⟨hvx, hvy⟩ := val_of_vp_eq_some a h hR Q hq'
  rw [EP_eq_zero_of_vp_ne a hF ha hu (by rw [hq']; exact hnz hR)]
  have hvN : Val Q (x ^ 2 - algebraMap K L a) (s ^ 2 - a) := by
    have := ParallelogramLocalOrders.val_sub' (val_mul Q hvx hvx) (val_cst Q a)
    rwa [← pow_two, ← pow_two] at this
  by_cases ht : t = 0
  · have hf : s * (s - 1) * (s - a) = 0 := by have := LtL_E2_E.legendre_equation_of_nonsingular₂ hR; rw [ht] at this; linear_combination -this
    have hoy : 0 < ord Q y := ord_pos_of_val hF Q hy0 (by rw [← ht]; exact hvy)
    have key : ∀ (s0 : K) (hT : (LegendreAffineCurve a).Nonsingular s0 0), s = s0 → s0 ^ 2 - a ≠ 0 →
        FibreDivisor₂ a (.some x y h : PtL a L) (.some s0 0 hT) Q = ord Q y ∧ FibreDivisor₂ a ((.some x y h : PtL a L) + .some x y h) 0 Q = ord Q y := by
      intro s0 hT hs hs0
      have hRT : (Point.some s t hR : Pt a) = .some s0 0 hT := LegendreNegation.some_eq _ _ hs ht
      have hq2 : vp a (.some x y h : PtL a L) Q = .some s0 0 hT := by rw [hq', hRT]
      refine ⟨((ll a hF hE1 ha h hu hT hq2).2 rfl).1, ?_⟩
      obtain ⟨-, hoN⟩ := ord_unit hF Q hvN (by rw [hs]; exact hs0)
      have hxQ : xw ∉ Q.1 := ParallelogramAdditionCoordinates.not_mem_of_ord hF Q hxw0 (by rw [hxo, hoN]; omega)
      have e2 := e0.2 hxQ
      rw [hxo, hoN] at e2
      omega
    have off : ∀ (s0 : K) (hT : (LegendreAffineCurve a).Nonsingular s0 0), s ≠ s0 → FibreDivisor₂ a (.some x y h : PtL a L) (.some s0 0 hT) Q = 0 := by
      intro s0 hT hs
      apply EP_eq_zero_of_vp_ne a hF ha hu
      rw [hq']; intro e; simp only [Point.some.injEq] at e; exact hs e.1
    have h1a : (1 : K) ≠ a := fun e => ha.2.2 e.symm
    rcases mul_eq_zero.1 hf with hf | hf
    · rcases mul_eq_zero.1 hf with hf | hf
      · obtain ⟨k1, k2⟩ := key 0 hT0 hf (by rw [sub_ne_zero]; simpa using ha.2.1.symm)
        rw [k1, k2, off 1 hT1 (by rw [hf]; exact zero_ne_one), off a hT2 (by rw [hf]; exact ha.2.1.symm)]; ring
      · have hs1 : s = 1 := by linear_combination hf
        obtain ⟨k1, k2⟩ := key 1 hT1 hs1 (by rw [one_pow, sub_ne_zero]; exact h1a)
        rw [k1, k2, off 0 hT0 (by rw [hs1]; exact one_ne_zero), off a hT2 (by rw [hs1]; exact h1a)]; ring
    · have hsa : s = a := by linear_combination hf
      obtain ⟨k1, k2⟩ := key a hT2 hsa (by
        intro e
        have : a * (a - 1) = 0 := by linear_combination e
        rcases mul_eq_zero.1 this with h3 | h3
        · exact ha.2.1 h3
        · exact ha.2.2 (by linear_combination h3))
      rw [k1, k2, off 0 hT0 (by rw [hsa]; exact ha.2.1), off 1 hT1 (by rw [hsa]; exact fun e => h1a e.symm)]; ring
  · obtain ⟨-, hoy⟩ := ord_unit hF Q hvy ht
    have hNQ : x ^ 2 - algebraMap K L a ∈ Q.1 := val_mem Q hvN
    have hxQ : xw ∈ Q.1 := ParallelogramAdditionCoordinates.mem_of_ord hF Q hxw0 (by
      rw [hxo, hoy]; have := (ValuationOrderLemmas.le_one_iff hF Q hN).1 hNQ; omega)
    have off : ∀ (s0 : K) (hT : (LegendreAffineCurve a).Nonsingular s0 0), FibreDivisor₂ a (.some x y h : PtL a L) (.some s0 0 hT) Q = 0 := by
      intro s0 hT
      apply EP_eq_zero_of_vp_ne a hF ha hu
      rw [hq']; intro e; simp only [Point.some.injEq] at e; exact ht e.2
    rw [e0.1 hxQ, off, off, off]; ring

theorem dg_add_self (hCl : H.CollinearPoints) (hE1 : E1) (ha : IsLegendreParameter a) (u : PtL a L) : H.dg a (u + u) = 4 * H.dg a u := by
  by_cases hu : IsNonconstantPoint a u
  · rcases u with _ | ⟨x, y, h⟩
    · exact absurd rfl (ne_zero_of_nonconstant a hu)
    have hT0 : (LegendreAffineCurve a).Nonsingular 0 0 := LtL_E2_E.legendre_nonsingular_of_equation₃ ha (by ring)
    have hT1 : (LegendreAffineCurve a).Nonsingular 1 0 := LtL_E2_E.legendre_nonsingular_of_equation₃ ha (by ring)
    have hT2 : (LegendreAffineCurve a).Nonsingular a 0 := LtL_E2_E.legendre_nonsingular_of_equation₃ ha (by ring)
    have hw := isNonconstantPoint_double a hF ha h hu
    rw [degree_eq_deg_of_isNonconstantPoint a hw, degree_eq_deg_of_isNonconstantPoint a hu]
    have e : FibreDivisor₂ a ((.some x y h : PtL a L) + .some x y h) 0 = FibreDivisor₂ a (.some x y h : PtL a L) 0 +
        FibreDivisor₂ a (.some x y h : PtL a L) (.some 0 0 hT0) + FibreDivisor₂ a (.some x y h : PtL a L) (.some 1 0 hT1) +
        FibreDivisor₂ a (.some x y h : PtL a L) (.some a 0 hT2) := by
      ext Q; rw [dbl_pt a hF hE1 ha h hu hT0 hT1 hT2 Q]; simp only [Finsupp.add_apply]
    rw [e]
    show degHom K L _ = 4 * degHom K L _
    rw [map_add, map_add, map_add]
    show HDiv.deg _ + HDiv.deg _ + HDiv.deg _ + HDiv.deg _ = 4 * HDiv.deg _
    rw [deg_const a hF hCl hE1 ha h hu (.some 0 0 hT0), deg_const a hF hCl hE1 ha h hu (.some 1 0 hT1),
      deg_const a hF hCl hE1 ha h hu (.some a 0 hT2)]; ring
  · have hu2 : ¬ IsNonconstantPoint a (u + u) := by
      intro h2; apply hu; intro ⟨P, hP⟩; apply h2; exact ⟨P + P, by rw [ct_add₂, hP]⟩
    rw [dg_eq_zero_of_not_Nc a hu, dg_eq_zero_of_not_Nc a hu2, mul_zero]

end ParallelogramDegreeDoubling
end PadicSections.G.LocalCurveModels
