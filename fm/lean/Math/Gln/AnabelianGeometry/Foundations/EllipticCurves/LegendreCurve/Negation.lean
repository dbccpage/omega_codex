import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LegendreNegation
open PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine

variable {K : Type} [Field K]

theorem negY_eq (a x y : K) : (LegendreAffineCurve a).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, LegendreAffineCurve]

theorem eqn_iff (a x y : K) : (LegendreAffineCurve a).Equation x y ↔ y ^ 2 = x * (x - 1) * (x - a) := by
  rw [equation_iff]; simp only [LegendreAffineCurve]
  constructor <;> intro h <;> linear_combination h

theorem legendre_nonsingular_iff (a x y : K) : (LegendreAffineCurve a).Nonsingular x y ↔ y ^ 2 = x * (x - 1) * (x - a) ∧
    (3 * x ^ 2 - 2 * (1 + a) * x + a ≠ 0 ∨ y ≠ -y) := by
  rw [nonsingular_iff, eqn_iff]; simp only [LegendreAffineCurve]
  constructor
  · rintro ⟨h, h'⟩; refine ⟨h, ?_⟩
    rcases h' with h' | h'
    · left; intro e; apply h'; linear_combination -e
    · right; intro e; apply h'; linear_combination e
  · rintro ⟨h, h'⟩; refine ⟨h, ?_⟩
    rcases h' with h' | h'
    · left; intro e; apply h'; linear_combination -e
    · right; intro e; apply h'; linear_combination e

theorem addPoly_eq (a x y l : K) : (LegendreAffineCurve a).addPolynomial x y l =
    (C l * (X - C x) + C y) ^ 2 - X * (X - 1) * (X - C a) := by
  rw [addPolynomial_eq]
  simp only [Cubic.toPoly, LegendreAffineCurve, map_add, map_mul, map_neg, map_sub, map_pow, map_one, map_zero,
    map_ofNat]
  ring

theorem some_eq {a : K} {x y x' y' : K} (h : (LegendreAffineCurve a).Nonsingular x y) (h' : (LegendreAffineCurve a).Nonsingular x' y')
    (ex : x = x') (ey : y = y') : Point.some x y h = Point.some x' y' h' := by
  subst ex; subst ey; rfl

theorem two_zero {a : K} {x y x' y' : K} (h : (LegendreAffineCurve a).Nonsingular x y) (h' : (LegendreAffineCurve a).Nonsingular x' y') :
    Point.some x y h + Point.some x' y' h' = (0 : Pt a) ↔ x = x' ∧ y = -y' := by
  rw [add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq, negY_eq]


theorem F_sub (a z : K) : (X * (X - 1) * (X - C a) : K[X]) - C (z * (z - 1) * (z - a)) =
    (X - C z) * (X ^ 2 + C z * X + C z ^ 2 - C (1 + a) * (X + C z) + C a) := by
  simp only [map_mul, map_sub, map_one, map_add]; ring

theorem fwd {a : K} {x0 y0 x1 y1 x2 y2 : K} (h0 : (LegendreAffineCurve a).Nonsingular x0 y0)
    (h1 : (LegendreAffineCurve a).Nonsingular x1 y1) (h2 : (LegendreAffineCurve a).Nonsingular x2 y2)
    (hs : Point.some x0 y0 h0 + Point.some x1 y1 h1 + Point.some x2 y2 h2 = (0 : Pt a)) :
    ∃ m c : K, (y0 = m * x0 + c ∧ y1 = m * x1 + c ∧ y2 = m * x2 + c) ∧
      (X - C x0) * (X - C x1) * (X - C x2) = X * (X - 1) * (X - C a) - (C m * X + C c) ^ 2 := by
  by_cases hv : x0 = x1 ∧ y0 = (LegendreAffineCurve a).negY x1 y1
  · rw [Point.add_of_Y_eq hv.1 hv.2, zero_add] at hs
    exact absurd hs (Point.some_ne_zero _)
  rw [Point.add_some hv, two_zero] at hs
  obtain ⟨hx2, hy2⟩ := hs
  set l := (LegendreAffineCurve a).slope x0 x1 y0 y1 with hl
  refine ⟨l, y0 - l * x0, ⟨by ring, ?_, ?_⟩, ?_⟩
  · by_cases hx : x0 = x1
    · have := Y_eq_of_Y_ne h0.1 h1.1 hx (fun e => hv ⟨hx, e⟩)
      subst hx; rw [← this]; ring
    · rw [hl, slope_of_X_ne hx]
      have : x0 - x1 ≠ 0 := sub_ne_zero.mpr hx
      field_simp; ring
  · have e : y2 = -(LegendreAffineCurve a).addY x0 x1 y0 l := by rw [hy2]; ring
    simp only [addY, negY_eq, negAddY, neg_neg] at e
    rw [hx2] at e
    linear_combination e
  · have hp := addPolynomial_slope h0.1 h1.1 hv
    rw [addPoly_eq, ← hl, hx2] at hp
    have e : (C l * (X - C x0) + C y0 : K[X]) = C l * X + C (y0 - l * x0) := by
      simp only [map_sub, map_mul]; ring
    rw [e] at hp
    linear_combination hp

theorem bwd {a : K} (ha : IsLegendreParameter a) {x0 y0 x1 y1 x2 y2 : K} (h0 : (LegendreAffineCurve a).Nonsingular x0 y0)
    (h1 : (LegendreAffineCurve a).Nonsingular x1 y1) (h2 : (LegendreAffineCurve a).Nonsingular x2 y2) (m c : K)
    (e0 : y0 = m * x0 + c) (e1 : y1 = m * x1 + c) (e2 : y2 = m * x2 + c)
    (hp : (X - C x0) * (X - C x1) * (X - C x2) = X * (X - 1) * (X - C a) - (C m * X + C c) ^ 2) :
    Point.some x0 y0 h0 + Point.some x1 y1 h1 + Point.some x2 y2 h2 = (0 : Pt a) := by
  have h2ne : (2 : K) ≠ 0 := ha.1
  have ne0 : ∀ z : K, (X - C z : K[X]) ≠ 0 := X_sub_C_ne_zero
  have hc : c = y0 - m * x0 := by linear_combination -e0
  subst hc
  simp only [map_sub, map_mul] at hp
  by_cases hv : x0 = x1 ∧ y0 = (LegendreAffineCurve a).negY x1 y1
  · exfalso
    obtain ⟨hx, hy⟩ := hv
    rw [negY_eq] at hy
    subst hx
    have hy0 : y0 = 0 := by
      have : 2 * y0 = 0 := by linear_combination hy - e1
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h2ne
      · exact h
    obtain ⟨hf, hq⟩ := (legendre_nonsingular_iff a x0 y0).mp h0
    rw [hy0] at hf hq
    have hq' : 3 * x0 ^ 2 - 2 * (1 + a) * x0 + a ≠ 0 := by
      rcases hq with hq | hq
      · exact hq
      · exact absurd (by ring) hq
    have hF := F_sub a x0
    rw [← hf, zero_pow two_ne_zero, map_zero, sub_zero] at hF
    rw [hy0, map_zero] at hp
    have key : (X - C x0) * (X ^ 2 + C x0 * X + C x0 ^ 2 - C (1 + a) * (X + C x0) + C a) =
        (X - C x0) * ((X - C x0) * (X - C x2 + C m ^ 2)) := by
      rw [← hF]; linear_combination -hp
    have k2 := congrArg (eval x0) (mul_left_cancel₀ (ne0 x0) key)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, sub_self, zero_mul] at k2
    exact hq' (by linear_combination k2)
  · rw [Point.add_some hv, two_zero]
    set l := (LegendreAffineCurve a).slope x0 x1 y0 y1 with hl
    have hp' := addPolynomial_slope h0.1 h1.1 hv
    rw [addPoly_eq, ← hl] at hp'
    have hlm : l = m := by
      by_cases hx : x0 = x1
      · have hyy := Y_eq_of_Y_ne h0.1 h1.1 hx (fun e => hv ⟨hx, e⟩)
        subst hx; subst hyy
        have hy0 : 2 * y0 ≠ 0 := by
          intro e; apply hv; refine ⟨rfl, ?_⟩; rw [negY_eq]; linear_combination e
        have key : (X - C x0) * ((X - C x0) * (C x2 - C ((LegendreAffineCurve a).addX x0 x0 l))) =
            (X - C x0) * ((C m - C l) * ((C m + C l) * (X - C x0) + 2 * C y0)) := by
          linear_combination hp' - hp
        have k2 := congrArg (eval x0) (mul_left_cancel₀ (ne0 x0) key)
        simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C, sub_self, zero_mul, eval_ofNat] at k2
        have : (m - l) * (2 * y0) = 0 := by linear_combination -k2
        rcases mul_eq_zero.mp this with h | h
        · linear_combination -h
        · exact absurd h hy0
      · rw [hl, slope_of_X_ne hx]
        have : x0 - x1 ≠ 0 := sub_ne_zero.mpr hx
        field_simp; linear_combination e0 - e1
    rw [hlm] at hp'
    have key : ((X - C x0) * (X - C x1)) * (X - C ((LegendreAffineCurve a).addX x0 x1 l)) =
        ((X - C x0) * (X - C x1)) * (X - C x2) := by
      rw [hlm]; linear_combination hp' - hp
    have k2 := mul_left_cancel₀ (mul_ne_zero (ne0 x0) (ne0 x1)) key
    have hA : (LegendreAffineCurve a).addX x0 x1 l = x2 := C_inj.mp (sub_right_injective k2)
    refine ⟨hA, ?_⟩
    simp only [addY, negY_eq, negAddY]
    rw [hA, hlm]
    linear_combination e2

theorem _root_.PadicSections.G.LocalCurveModels.H.Cl_holds : PadicSections.G.LocalCurveModels.H.CollinearPoints := by
  intro K _ a P x y ha hP
  obtain ⟨h0, e0⟩ := hP 0
  obtain ⟨h1, e1⟩ := hP 1
  obtain ⟨h2, e2⟩ := hP 2
  rw [Fin.sum_univ_three, Fin.prod_univ_three, e0, e1, e2]
  refine ⟨two_zero h0 h1, fun hs => ?_, fun ⟨m, c, hy, hp⟩ => bwd ha h0 h1 h2 m c (hy 0) (hy 1) (hy 2) hp⟩
  obtain ⟨m, c, ⟨a0, a1, a2⟩, hp⟩ := fwd h0 h1 h2 hs
  refine ⟨m, c, fun i => ?_, hp⟩
  fin_cases i
  · exact a0
  · exact a1
  · exact a2

end PadicSections.G.LegendreNegation
