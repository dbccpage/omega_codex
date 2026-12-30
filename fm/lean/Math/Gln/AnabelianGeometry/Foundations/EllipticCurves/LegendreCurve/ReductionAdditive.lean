import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.LineIntegrality
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LegendreReduction
open PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine

variable {K L : Type} [Field K] [Field L] {V : ValuationSubring K}

theorem tri (R : V →+* L) [IsLocalHom R] (a : V) (ha : IsLegendreParameter (R a)) {x0 y0 x1 y1 x2 y2 : K}
    (h0 : (LegendreAffineCurve (a : K)).Nonsingular x0 y0) (h1 : (LegendreAffineCurve (a : K)).Nonsingular x1 y1)
    (h2 : (LegendreAffineCurve (a : K)).Nonsingular x2 y2)
    (hs : Point.some x0 y0 h0 + Point.some x1 y1 h1 + Point.some x2 y2 h2 = (0 : Pt (a : K))) :
    red R a ha (Point.some x0 y0 h0) + red R a ha (Point.some x1 y1 h1) + red R a ha (Point.some x2 y2 h2) = 0 := by
  obtain ⟨m, c, ⟨l0, l1, l2⟩, hp⟩ := PadicSections.G.LegendreNegation.fwd h0 h1 h2 hs
  obtain ⟨e1, e2, e3⟩ := (coeffs _ _ _ _ _ _).mp hp
  have q0 := ((PadicSections.G.LegendreNegation.legendre_nonsingular_iff _ _ _).mp h0).1
  have q1 := ((PadicSections.G.LegendreNegation.legendre_nonsingular_iff _ _ _).mp h1).1
  have q2 := ((PadicSections.G.LegendreNegation.legendre_nonsingular_iff _ _ _).mp h2).1
  by_cases g0 : x0 ∈ V <;> by_cases g1 : x1 ∈ V <;> by_cases g2 : x2 ∈ V <;>
    simp only [red, dif_pos, dif_neg, g0, g1, g2, not_false_eq_true, add_zero, zero_add]
  · have hm : m ∈ V := by
      apply sq_mem
      have : m ^ 2 = x0 + x1 + x2 - 1 - a := by linear_combination -e1
      rw [this]
      exact V.sub_mem (V.sub_mem (V.add_mem _ _ (V.add_mem _ _ g0 g1) g2) V.one_mem) a.2
    have hc : c ∈ V := by
      have : c = y0 - m * x0 := by linear_combination -l0
      rw [this]; exact V.sub_mem (ymem g0 h0) (V.mul_mem _ _ hm g0)
    have r : ∀ {x y : K} (gx : x ∈ V) (gy : y ∈ V), y = m * x + c →
        R ⟨y, gy⟩ = R ⟨m, hm⟩ * R ⟨x, gx⟩ + R ⟨c, hc⟩ := by
      intro x y gx gy l
      have e : (⟨y, gy⟩ : V) = ⟨m, hm⟩ * ⟨x, gx⟩ + ⟨c, hc⟩ := Subtype.ext (by push_cast; exact l)
      have := congrArg R e
      simpa only [map_add, map_mul] using this
    have f1 : (⟨x0, g0⟩ : V) + ⟨x1, g1⟩ + ⟨x2, g2⟩ = 1 + a + ⟨m, hm⟩ ^ 2 := Subtype.ext (by push_cast; exact e1)
    have f2 : (⟨x0, g0⟩ : V) * ⟨x1, g1⟩ + ⟨x0, g0⟩ * ⟨x2, g2⟩ + ⟨x1, g1⟩ * ⟨x2, g2⟩ = a - 2 * ⟨m, hm⟩ * ⟨c, hc⟩ :=
      Subtype.ext (by push_cast; exact e2)
    have f3 : (⟨x0, g0⟩ : V) * ⟨x1, g1⟩ * ⟨x2, g2⟩ = ⟨c, hc⟩ ^ 2 := Subtype.ext (by push_cast; exact e3)
    have k1 := congrArg R f1
    have k2 := congrArg R f2
    have k3 := congrArg R f3
    simp only [map_add, map_mul, map_pow, map_one, map_sub, map_ofNat] at k1 k2 k3
    exact PadicSections.G.LegendreNegation.bwd ha _ _ _ (R ⟨m, hm⟩) (R ⟨c, hc⟩) (r g0 _ l0) (r g1 _ l1) (r g2 _ l2)
      ((coeffs _ _ _ _ _ _).mpr ⟨k1, k2, k3⟩)
  · obtain ⟨u1, u2⟩ := two_good R a g0 g1 g2 (ymem g0 h0) (ymem g1 h1) l0 l1 l2 q2 e1 e2
    exact (PadicSections.G.LegendreNegation.two_zero _ _).mpr ⟨u1, u2⟩
  · obtain ⟨u1, u2⟩ := two_good R a g0 g2 g1 (ymem g0 h0) (ymem g2 h2) l0 l2 l1 q1
      (by linear_combination e1) (by linear_combination e2)
    exact (PadicSections.G.LegendreNegation.two_zero _ _).mpr ⟨u1, u2⟩
  · exact (one_good R a g0 (ymem g0 h0) g1 g2 l0 l1 l2 q1 q2 e1).elim
  · obtain ⟨u1, u2⟩ := two_good R a g1 g2 g0 (ymem g1 h1) (ymem g2 h2) l1 l2 l0 q0
      (by linear_combination e1) (by linear_combination e2)
    exact (PadicSections.G.LegendreNegation.two_zero _ _).mpr ⟨u1, u2⟩
  · exact (one_good R a g1 (ymem g1 h1) g0 g2 l1 l0 l2 q0 q2 (by linear_combination e1)).elim
  · exact (one_good R a g2 (ymem g2 h2) g0 g1 l2 l0 l1 q0 q1 (by linear_combination e1)).elim

end PadicSections.G.LegendreReduction
