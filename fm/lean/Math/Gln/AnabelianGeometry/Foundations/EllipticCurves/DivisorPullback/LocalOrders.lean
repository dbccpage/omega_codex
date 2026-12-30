import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPullback.FibreDivisor
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace LtL_E3_C
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A LtL_E3_A LtL_E3_B WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K)

theorem val_of_vp_eq_some {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) {x0 y0 : K} (hP : (LegendreAffineCurve a).Nonsingular x0 y0)
    (Q : HPlace K L) (hq : vp a (.some x y h : PtL a L) Q = .some x0 y0 hP) : Val Q x x0 ∧ Val Q y y0 := by
  unfold vp im at hq
  split_ifs at hq with hex
  · obtain ⟨x', y', x1, y1, ⟨h0, e0⟩, s1, s2, ⟨h1, e1⟩⟩ := hex.choose_spec
    rw [e1] at hq
    simp only [Point.some.injEq] at e0 hq
    obtain ⟨rfl, rfl⟩ := e0
    obtain ⟨rfl, rfl⟩ := hq
    exact ⟨s1, s2⟩

theorem w_coords {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) {x0 y0 : K} (hP : (LegendreAffineCurve a).Nonsingular x0 y0)
    (hx : x ≠ algebraMap K L x0) : ∃ xw yw, HasAffineCoordinates₂ ((.some x y h : PtL a L) - ct a (.some x0 y0 hP)) xw yw ∧
      xw = ((y + algebraMap K L y0) / (x - algebraMap K L x0)) ^ 2 + (1 + algebraMap K L a) - x - algebraMap K L x0 := by
  obtain ⟨h', e'⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap K L) (a := a) rfl hP
  have ec : ct a (.some x0 y0 hP) = (.some _ _ h' : PtL a L) := e'
  rw [ec, sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hx]
  refine ⟨_, _, ⟨_, rfl⟩, ?_⟩
  rw [slope_of_X_ne hx, LegendreNegation.negY_eq]
  simp only [addX, LegendreAffineCurve]
  ring

variable (hF : IsFunField K L)
include hF

theorem ord_unit (Q : HPlace K L) {f : L} {c : K} (h : Val Q f c) (hc : c ≠ 0) : f ≠ 0 ∧ ord Q f = 0 := by
  have h1 := cst_one Q hc
  have hv : Q.1.valuation f = 1 := by
    have e : f = (f - algebraMap K L c) + algebraMap K L c := by ring
    rw [e, Valuation.map_add_eq_of_lt_right]
    · exact h1
    · rw [h1]; exact h
  have hf : f ≠ 0 := by rintro rfl; rw [map_zero] at hv; exact zero_ne_one hv
  obtain ⟨t, ht⟩ := exU hF Q
  exact ⟨hf, ord_eq_of hF Q hf ht (by rw [hv, zpow_zero])⟩

variable [IsAlgClosed K]

theorem ll (hE1 : E1) (ha : IsLegendreParameter a) {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) (hu : IsNonconstantPoint a (.some x y h : PtL a L))
    {x0 y0 : K} (hP : (LegendreAffineCurve a).Nonsingular x0 y0) {Q : HPlace K L} (hq : vp a (.some x y h : PtL a L) Q = .some x0 y0 hP) :
    (y0 ≠ 0 → FibreDivisor₂ a (.some x y h : PtL a L) (.some x0 y0 hP) Q = ord Q (x - algebraMap K L x0)) ∧
    (y0 = 0 → FibreDivisor₂ a (.some x y h : PtL a L) (.some x0 y0 hP) Q = ord Q y ∧ ord Q (x - algebraMap K L x0) = 2 * ord Q y) := by
  obtain ⟨hvx, hvy⟩ := val_of_vp_eq_some a h hP Q hq
  have hxQ : x ∈ Q.1 := val_mem Q hvx
  have hxnc := coord_not_mem_range_of_nonconstant a hF ha hu ⟨h, rfl⟩
  have hxne : x ≠ algebraMap K L x0 := fun e => hxnc ⟨x0, e.symm⟩
  have hx1 : x - algebraMap K L x0 ≠ 0 := sub_ne_zero.2 hxne
  obtain ⟨-, hy0, -⟩ := coord_ne_zero_of_nonconstant a hF ha hu ⟨h, rfl⟩
  have hox1 : 0 < ord Q (x - algebraMap K L x0) := by
    apply ord_pos_of_val hF Q hx1
    show Q.1.valuation (x - algebraMap K L x0 - algebraMap K L 0) < 1
    rw [map_zero, sub_zero]; exact hvx
  obtain ⟨xw, yw, hco, hxw⟩ := w_coords a h hP hxne
  have hpole := sub_pole a hF hE1 ha hu hq hco
  obtain ⟨-, -, -, hox, -⟩ := pole_ord hF Q ha (LtL_E2_E.legendre_equation_of_nonsingular₂ hco.1) hpole
  have hE := EP_eq_ord_of_vp_eq a hF ha hu hq hco
  have hrest : (1 + algebraMap K L a) - x - algebraMap K L x0 ∈ Q.1 :=
    Q.1.sub_mem (Q.1.sub_mem (Q.1.add_mem _ _ Q.1.one_mem (Q.2.1 a)) hxQ) (Q.2.1 x0)
  have key : ∀ m : L, m ≠ 0 → ord Q m < 0 → xw = m ^ 2 + ((1 + algebraMap K L a) - x - algebraMap K L x0) →
      ord Q xw = 2 * ord Q m := by
    intro m hm hom e
    have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
    have hom2 : ord Q (m ^ 2) = 2 * ord Q m := by rw [pow_two, ord_mul hF Q hm hm]; ring
    have hor : ((1 + algebraMap K L a) - x - algebraMap K L x0) = 0 ∨
        ord Q (m ^ 2) < ord Q ((1 + algebraMap K L a) - x - algebraMap K L x0) := by
      by_cases hr : ((1 + algebraMap K L a) - x - algebraMap K L x0) = 0
      · exact Or.inl hr
      · right; rw [hom2]
        have := (ValuationOrderLemmas.le_one_iff hF Q hr).1 hrest
        omega
    rw [e, (ord_add_eq hF Q hm2 hor).2, hom2]
  constructor
  · intro hy0'
    have h2 : (y0 + y0) ≠ 0 := by
      rw [← two_mul]; exact mul_ne_zero ha.1 hy0'
    obtain ⟨hyy, hoyy⟩ := ord_unit hF Q (val_add Q hvy (val_cst Q y0)) h2
    have hm : (y + algebraMap K L y0) / (x - algebraMap K L x0) ≠ 0 := div_ne_zero hyy hx1
    have hom : ord Q ((y + algebraMap K L y0) / (x - algebraMap K L x0)) = - ord Q (x - algebraMap K L x0) := by
      rw [div_eq_mul_inv, ord_mul hF Q hyy (inv_ne_zero hx1), ord_inv hF Q hx1, hoyy]; ring
    have := key _ hm (by rw [hom]; omega) (by rw [hxw]; ring)
    rw [hE]; omega
  · intro hy0'
    subst hy0'
    have hns := (LegendreNegation.legendre_nonsingular_iff a x0 0).1 hP
    have hfd : 3 * x0 ^ 2 - 2 * (1 + a) * x0 + a ≠ 0 := by
      rcases hns.2 with h3 | h3
      · exact h3
      · exact absurd (by ring) h3
    have hf0 : x0 * (x0 - 1) * (x0 - a) = 0 := by rw [← hns.1]; ring
    set X : Q.1 := ⟨x, hxQ⟩
    set C0 : Q.1 := ⟨algebraMap K L x0, Q.2.1 x0⟩
    set CA : Q.1 := ⟨algebraMap K L a, Q.2.1 a⟩
    set G : Q.1 := X ^ 2 + X * C0 + C0 ^ 2 - (1 + CA) * (X + C0) + CA
    have hX : rs hF Q X = x0 := residueValue_eq_of_value hF Q hvx
    have hG : rs hF Q G = 3 * x0 ^ 2 - 2 * (1 + a) * x0 + a := by
      simp only [G, map_add, map_sub, map_mul, map_pow, map_one, hX]
      rw [show rs hF Q C0 = x0 from rs_algebraMap₂ hF Q x0, show rs hF Q CA = a from rs_algebraMap₂ hF Q a]; ring
    have hvG : Val Q G.1 (3 * x0 ^ 2 - 2 * (1 + a) * x0 + a) := by rw [← hG]; exact val_rv₂ hF Q G
    obtain ⟨hG0, hoG⟩ := ord_unit hF Q hvG hfd
    have hGv : G.1 = x ^ 2 + x * algebraMap K L x0 + (algebraMap K L x0) ^ 2 - (1 + algebraMap K L a) * (x + algebraMap K L x0) + algebraMap K L a := rfl
    have hxy := LtL_E2_E.legendre_equation_of_nonsingular₂ h
    have hf0' : algebraMap K L x0 * (algebraMap K L x0 - 1) * (algebraMap K L x0 - algebraMap K L a) = 0 := by
      have := congrArg (algebraMap K L) hf0
      rw [map_mul, map_mul, map_sub, map_sub, map_one, map_zero] at this; exact this
    have hfac : y ^ 2 = (x - algebraMap K L x0) * G.1 := by
      rw [hGv]; linear_combination hxy + hf0'
    have ho2 : ord Q (x - algebraMap K L x0) = 2 * ord Q y := by
      have e := congrArg (ord Q) hfac
      rw [pow_two, ord_mul hF Q hy0 hy0, ord_mul hF Q hx1 hG0, hoG] at e
      omega
    have hoy : 0 < ord Q y := by
      apply ord_pos_of_val hF Q hy0; exact hvy
    have hm : (y + algebraMap K L 0) / (x - algebraMap K L x0) ≠ 0 := by
      rw [map_zero, add_zero]; exact div_ne_zero hy0 hx1
    have hom : ord Q ((y + algebraMap K L 0) / (x - algebraMap K L x0)) = - ord Q y := by
      rw [map_zero, add_zero, div_eq_mul_inv, ord_mul hF Q hy0 (inv_ne_zero hx1), ord_inv hF Q hx1]; omega
    have := key _ hm (by rw [hom]; omega) (by rw [hxw]; ring)
    refine ⟨?_, ho2⟩
    rw [hE]; omega

end LtL_E3_C
end PadicSections.G.LocalCurveModels
