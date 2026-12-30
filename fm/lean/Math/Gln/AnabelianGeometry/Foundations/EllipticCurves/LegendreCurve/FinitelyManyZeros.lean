import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.SpecializationFunctorial
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LegendreSpecialization
open PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine
open PadicSections.B

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem vp_some_ne_zero [IsAlgClosed K] (hF : IsFunField K L) {a : K} (ha : IsLegendreParameter a) {x y : L}
    (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) (Q : HPlace K L) (hx : x ∈ Q.1) (hy : y ∈ Q.1) :
    PadicSections.G.LocalCurveModels.vp a (Point.some x y h) Q ≠ 0 := by
  have q := ((PadicSections.G.LegendreNegation.legendre_nonsingular_iff _ _ _).mp h).1
  obtain ⟨c, hc⟩ := PadicSections.G.LocalCurveModels.ZeroSetFiniteness.val_ex hF Q hx
  obtain ⟨d, hd⟩ := PadicSections.G.LocalCurveModels.ZeroSetFiniteness.val_ex hF Q hy
  have h1 := PadicSections.G.LocalCurveModels.APEv.val_const Q 1
  have hA := PadicSections.G.LocalCurveModels.APEv.val_const Q a
  have hv := PadicSections.G.LocalCurveModels.APEv.val_sub (PadicSections.G.LocalCurveModels.APEv.val_mul hd hd)
    (PadicSections.G.LocalCurveModels.APEv.val_mul (PadicSections.G.LocalCurveModels.APEv.val_mul hc (PadicSections.G.LocalCurveModels.APEv.val_sub hc h1)) (PadicSections.G.LocalCurveModels.APEv.val_sub hc hA))
  have hz : y * y - x * (x - algebraMap K L 1) * (x - algebraMap K L a) = algebraMap K L 0 := by
    rw [map_one, map_zero]; linear_combination q
  rw [hz] at hv
  have e0 := PadicSections.G.LocalCurveModels.APEv.val_unique hv (PadicSections.G.LocalCurveModels.APEv.val_const Q 0)
  have eq' : d ^ 2 = c * (c - 1) * (c - a) := by linear_combination e0
  have hn := PadicSections.G.LegendreReduction.legendre_nonsingular_of_equation₄ ha eq'
  unfold PadicSections.G.LocalCurveModels.vp
  rw [im_some _ h hn hc hd (fun c' hc' => PadicSections.G.LocalCurveModels.APEv.val_unique hc' hc)
    (fun c' hc' => PadicSections.G.LocalCurveModels.APEv.val_unique hc' hd)]
  exact Point.some_ne_zero hn

theorem part1 [IsAlgClosed K] (hF : IsFunField K L) {a : K} (ha : IsLegendreParameter a) (u : PtL a L) :
    {Q : HPlace K L | PadicSections.G.LocalCurveModels.vp a u Q = 0}.Infinite → u = 0 := by
  intro hinf
  by_contra hu
  obtain ⟨x, y, h, rfl⟩ := PadicSections.G.LegendreReduction.ex_some u hu
  apply hinf
  refine ((PadicSections.G.LocalCurveModels.APEv.pole_fin hF x).union (PadicSections.G.LocalCurveModels.APEv.pole_fin hF y)).subset ?_
  intro Q hQ
  simp only [Set.mem_ofPred_eq] at hQ
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
  exact vp_some_ne_zero hF ha h Q hn.1 hn.2 hQ

end PadicSections.G.LegendreSpecialization
