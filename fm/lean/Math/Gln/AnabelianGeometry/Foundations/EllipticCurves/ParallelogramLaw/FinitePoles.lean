import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ParallelogramLaw.DegreeDoubling
import Gln.AnabelianGeometry.Foundations.Curves.PoleOrders.PoleDivisorDegree
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
namespace ParallelogramFinitePoles
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A LtL_E2_B LtL_E3_A LtL_E3_B LtL_E3_C LtL_E3_D LtL_E3_E LtL_E3_F LtL_E3_G LtL_E3_H
open ParallelogramDegreeNegation ParallelogramAdditionCoordinates ParallelogramLocalOrders ParallelogramDoublingCoordinates ParallelogramDegreeDoubling WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K)

theorem pts_inf [IsAlgClosed K] (ha : IsLegendreParameter a) : Infinite (Pt a) := by
  have hex : ∀ x0 : K, ∃ y0 : K, y0 ^ 2 = x0 * (x0 - 1) * (x0 - a) := fun x0 => IsAlgClosed.exists_pow_nat_eq _ two_pos
  choose g hg using hex
  refine Infinite.of_injective (fun x0 => (.some x0 (g x0) (LtL_E2_E.legendre_nonsingular_of_equation₃ ha (hg x0)) : Pt a)) ?_
  intro x0 x1 e
  simp only [Point.some.injEq] at e
  exact e.1

variable (hF : IsFunField K L) [IsAlgClosed K]
include hF

theorem par_deg (hE1 : E1) (ha : IsLegendreParameter a) {x1 y1 x2 y2 : L} (h1 : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x1 y1)
    (h2 : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x2 y2) (hu : IsNonconstantPoint a (.some x1 y1 h1 : PtL a L)) (hv : IsNonconstantPoint a (.some x2 y2 h2 : PtL a L))
    (hp : IsNonconstantPoint a ((.some x1 y1 h1 : PtL a L) + .some x2 y2 h2)) (hm : IsNonconstantPoint a ((.some x1 y1 h1 : PtL a L) - .some x2 y2 h2))
    (hdis : ∀ Q, vp a (.some x1 y1 h1 : PtL a L) Q = 0 → vp a (.some x2 y2 h2 : PtL a L) Q ≠ 0) :
    H.dg a ((.some x1 y1 h1 : PtL a L) + .some x2 y2 h2) + H.dg a ((.some x1 y1 h1 : PtL a L) - .some x2 y2 h2) =
      2 * H.dg a (.some x1 y1 h1 : PtL a L) + 2 * H.dg a (.some x2 y2 h2 : PtL a L) := by
  obtain ⟨Q0⟩ : Nonempty (HPlace K L) := @Infinite.nonempty _ (PadicSections.V.CBaseT_base K L hF).2.2.2.2.1
  have hΔ := (par_ord a hF hE1 ha h1 h2 hu hv hp hm hdis Q0).1
  have hD : IsDivOf K L (x1 - x2) (FibreDivisor₂ a ((.some x1 y1 h1 : PtL a L) + .some x2 y2 h2) 0 +
      FibreDivisor₂ a ((.some x1 y1 h1 : PtL a L) - .some x2 y2 h2) 0 - 2 • FibreDivisor₂ a (.some x1 y1 h1 : PtL a L) 0 -
      2 • FibreDivisor₂ a (.some x2 y2 h2 : PtL a L) 0) := by
    refine (isDivOf_iff hF hΔ _).2 fun Q => ?_
    rw [(par_ord a hF hE1 ha h1 h2 hu hv hp hm hdis Q).2, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  have h0 := ZarhinThetaJacobians.principalDivisorDegreeZero_holds₃ K L hF _ ⟨_, hΔ, hD⟩
  have e : ∀ D : HDiv K L, HDiv.deg D = degHom K L D := fun _ => rfl
  rw [e, map_sub, map_sub, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h0
  rw [degree_eq_deg_of_isNonconstantPoint a hp, degree_eq_deg_of_isNonconstantPoint a hm, degree_eq_deg_of_isNonconstantPoint a hu, degree_eq_deg_of_isNonconstantPoint a hv, e, e, e, e]
  push_cast at h0
  linarith

theorem poles_fin {x : L} (hx : x ≠ 0) : {Q : HPlace K L | x ∉ Q.1}.Finite := by
  refine (ZeroSetFiniteness.finite_valuation_ne_one₂ hF hx).subset ?_
  intro Q hQ h1
  apply hQ
  rw [← Q.1.valuation_le_one_iff]
  exact le_of_eq h1

end ParallelogramFinitePoles
end PadicSections.G.LocalCurveModels
