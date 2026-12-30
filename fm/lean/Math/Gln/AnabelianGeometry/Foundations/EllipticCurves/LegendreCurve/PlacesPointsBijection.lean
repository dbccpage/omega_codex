import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.ChartAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.InfinitelyManyPlaces
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LegendreFunctionField
open PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine
open PadicSections.B

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem valueAtPlace_zero {a : K} (Q : HPlace K L) : PadicSections.G.LocalCurveModels.vp a (0 : PtL a L) Q = 0 := by
  unfold PadicSections.G.LocalCurveModels.vp; exact PadicSections.G.LegendreSpecialization.im_of_zero _

theorem valueAtPlace_sub_const [IsAlgClosed K] (hF : IsFunField K L) {a : K} (ha : IsLegendreParameter a) (Q : HPlace K L) (u : PtL a L) (P : Pt a) :
    PadicSections.G.LocalCurveModels.vp a (u - PadicSections.G.LocalCurveModels.ct a P) Q = PadicSections.G.LocalCurveModels.vp a u Q - P := by
  have h1 := valueAtPlace_add hF ha Q (u - PadicSections.G.LocalCurveModels.ct a P) (PadicSections.G.LocalCurveModels.ct a P)
  rw [sub_add_cancel, valueAtPlace_const ha] at h1
  rw [h1]; abel

theorem valueAtPlace_some_eq_zero_iff [IsAlgClosed K] (hF : IsFunField K L) {a : K} (ha : IsLegendreParameter a) (Q : HPlace K L) {x y : L}
    (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) : PadicSections.G.LocalCurveModels.vp a (Point.some x y h) Q = 0 ↔ x ∉ Q.1 := by
  constructor
  · intro h0 hx
    have hy : y ∈ Q.1 := by
      apply PadicSections.G.LegendreReduction.sq_mem
      rw [((PadicSections.G.LegendreNegation.legendre_nonsingular_iff _ _ _).mp h).1]
      exact mul_mem (mul_mem hx (sub_mem hx (one_mem _))) (sub_mem hx (Q.2.1 a))
    exact PadicSections.G.LegendreSpecialization.vp_some_ne_zero hF ha h Q hx hy h0
  · exact vp_some_eq_zero_of_not_mem Q h

theorem pole_ex [IsAlgClosed K] {x : L} (hx : Transcendental K x) : ∃ Q : HPlace K L, x ∉ Q.1 := by
  have hx' : Transcendental K x⁻¹ := fun h => hx (IsAlgebraic.inv_iff.mp h)
  obtain ⟨Q, hQ⟩ := PadicSections.G.exists_place_valuation_sub_constant_lt_one hx' 0
  refine ⟨Q, ?_⟩
  rw [map_zero, sub_zero, PadicSections.G.LegendreSpecialization.lt_one_iff, inv_inv] at hQ
  rcases hQ with h | h
  · exact absurd h (inv_ne_zero (fun h0 => hx (by rw [h0]; exact isAlgebraic_zero)))
  · exact h

theorem valueAtPlace_bijective_of_generic [IsAlgClosed K] (hSP : ArtinSchreierPicard.SmoothPlanePointProposition) {a : K} (ha : IsLegendreParameter a) {u : PtL a L} (hG : PadicSections.G.LocalCurveModels.H.IsGenericLegendrePoint a u) :
    PadicSections.G.LocalCurveModels.IsNonconstantPoint a u ∧ Function.Bijective (PadicSections.G.LocalCurveModels.vp a u) ∧
      ∀ Q, PadicSections.G.LocalCurveModels.IsPointPullback a u (PadicSections.G.LocalCurveModels.vp a u Q) (Finsupp.single Q 1) := by
  have hF := hG.1
  have tr : ∀ P : Pt a, ∃ x y h, u - PadicSections.G.LocalCurveModels.ct a P = Point.some x y h ∧ PadicSections.G.LocalCurveModels.H.IsGenericLegendrePoint a (u - PadicSections.G.LocalCurveModels.ct a P) := by
    intro P
    obtain ⟨g, hne⟩ := generic_sub_const_and_ne_zero ha hG P
    obtain ⟨x, y, h, e⟩ := PadicSections.G.LegendreReduction.ex_some _ hne
    exact ⟨x, y, h, e, g⟩
  have inj : Function.Injective (PadicSections.G.LocalCurveModels.vp a u) := by
    intro Q1 Q2 e
    obtain ⟨x, y, h, e1, g⟩ := tr (PadicSections.G.LocalCurveModels.vp a u Q1)
    have z1 : PadicSections.G.LocalCurveModels.vp a (u - PadicSections.G.LocalCurveModels.ct a (PadicSections.G.LocalCurveModels.vp a u Q1)) Q1 = 0 := by rw [valueAtPlace_sub_const hF ha, sub_self]
    have z2 : PadicSections.G.LocalCurveModels.vp a (u - PadicSections.G.LocalCurveModels.ct a (PadicSections.G.LocalCurveModels.vp a u Q1)) Q2 = 0 := by rw [valueAtPlace_sub_const hF ha, e, sub_self]
    rw [e1, valueAtPlace_some_eq_zero_iff hF ha] at z1 z2
    exact ((inf_chart hSP g ⟨h, e1⟩ Q1 z1).2 Q2 z2).symm
  refine ⟨Nc_of_Gn ha hG, ⟨inj, fun P => ?_⟩, fun Q Q' => ⟨fun hne => ?_, fun heq x y t hc ht => ?_⟩⟩
  · obtain ⟨x, y, h, e1, g⟩ := tr P
    obtain ⟨Q, hQ⟩ := pole_ex (transcendental_coord_of_generic g ⟨h, e1⟩)
    refine ⟨Q, ?_⟩
    have := (valueAtPlace_some_eq_zero_iff hF ha Q h).mpr hQ
    rw [← e1, valueAtPlace_sub_const hF ha, sub_eq_zero] at this
    exact this
  · rw [Finsupp.single_apply, if_neg]
    rintro rfl; exact hne rfl
  · obtain rfl := inj heq
    rw [Finsupp.single_eq_same, zpow_one]
    obtain ⟨g, _⟩ := generic_sub_const_and_ne_zero ha hG (PadicSections.G.LocalCurveModels.vp a u Q')
    have hz : PadicSections.G.LocalCurveModels.vp a (u - PadicSections.G.LocalCurveModels.ct a (PadicSections.G.LocalCurveModels.vp a u Q')) Q' = 0 := by rw [valueAtPlace_sub_const hF ha, sub_self]
    obtain ⟨h, e⟩ := hc
    rw [e, valueAtPlace_some_eq_zero_iff hF ha] at hz
    exact PadicSections.G.LocalCurveModels.ZeroSetFiniteness.unif_eq (inf_chart hSP g ⟨h, e⟩ Q' hz).1 ht

end PadicSections.G.LegendreFunctionField
