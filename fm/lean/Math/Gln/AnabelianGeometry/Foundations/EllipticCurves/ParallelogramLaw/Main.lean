import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ParallelogramLaw.FinitePoles
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
namespace DegreeParallelogramProof
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A LtL_E2_B LtL_E3_A LtL_E3_B LtL_E3_C LtL_E3_D LtL_E3_E LtL_E3_F LtL_E3_G LtL_E3_H
open ParallelogramDegreeNegation ParallelogramAdditionCoordinates ParallelogramLocalOrders ParallelogramDoublingCoordinates ParallelogramDegreeDoubling ParallelogramFinitePoles WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K)

theorem exists_eq_ct_of_not_isNonconstantPoint {w : PtL a L} (hw : ¬ IsNonconstantPoint a w) : ∃ c, w = ct a c := by
  unfold IsNonconstantPoint at hw; rw [not_not] at hw
  obtain ⟨c, hc⟩ := hw; exact ⟨c, hc.symm⟩

theorem dg_ct_eq_zero (c : Pt a) : H.dg a (ct a c : PtL a L) = 0 := dg_eq_zero_of_not_Nc a (fun h => h ⟨c, rfl⟩)

variable (hF : IsFunField K L) [IsAlgClosed K]
include hF

theorem pg1 (hCl : H.CollinearPoints) (hE1 : E1) (ha : IsLegendreParameter a) (u v : PtL a L) :
    H.dg a (u + v) + H.dg a (u - v) = 2 * H.dg a u + 2 * H.dg a v := by
  by_cases hu : IsNonconstantPoint a u
  swap
  · obtain ⟨c, rfl⟩ := exists_eq_ct_of_not_isNonconstantPoint a hu
    have e1 : (ct a c : PtL a L) + v = v + ct a c := add_comm _ _
    have e2 : (ct a c : PtL a L) - v = -(v + ct a (-c)) := by rw [constantPoint_neg]; abel
    rw [e1, e2, point_degree_neg a hF hE1 ha, degree_add_constantPoint a hF hCl hE1 ha v c, degree_add_constantPoint a hF hCl hE1 ha v (-c), dg_ct_eq_zero]; ring
  by_cases hv : IsNonconstantPoint a v
  swap
  · obtain ⟨c, rfl⟩ := exists_eq_ct_of_not_isNonconstantPoint a hv
    have e2 : u - (ct a c : PtL a L) = u + ct a (-c) := by rw [constantPoint_neg, sub_eq_add_neg]
    rw [e2, degree_add_constantPoint a hF hCl hE1 ha u c, degree_add_constantPoint a hF hCl hE1 ha u (-c), dg_ct_eq_zero]; ring
  by_cases hp : IsNonconstantPoint a (u + v)
  swap
  · obtain ⟨c, hc⟩ := exists_eq_ct_of_not_isNonconstantPoint a hp
    have hu' : u = -v + ct a c := by rw [← hc]; abel
    rw [hc, dg_ct_eq_zero, hu']
    have e : -v + ct a c - v = -(v + v) + ct a c := by abel
    rw [e, degree_add_constantPoint a hF hCl hE1 ha (-(v + v)) c, point_degree_neg a hF hE1 ha, dg_add_self a hF hCl hE1 ha,
      degree_add_constantPoint a hF hCl hE1 ha (-v) c, point_degree_neg a hF hE1 ha]; ring
  by_cases hm : IsNonconstantPoint a (u - v)
  swap
  · obtain ⟨c, hc⟩ := exists_eq_ct_of_not_isNonconstantPoint a hm
    have hu' : u = v + ct a c := by rw [← hc]; abel
    rw [hc, dg_ct_eq_zero, hu']
    have e : v + ct a c + v = (v + v) + ct a c := by abel
    rw [e, degree_add_constantPoint a hF hCl hE1 ha (v + v) c, dg_add_self a hF hCl hE1 ha, degree_add_constantPoint a hF hCl hE1 ha v c]; ring
  rcases u with _ | ⟨x1, y1, h1⟩
  · exact absurd rfl (ne_zero_of_nonconstant a hu)
  obtain ⟨hx10, -, -⟩ := coord_ne_zero_of_nonconstant a hF ha hu ⟨h1, rfl⟩
  have hS := poles_fin hF hx10
  have hFs := hS.image (fun Q => -vp a v Q)
  have := pts_inf a ha
  obtain ⟨c, hc⟩ := hFs.infinite_compl.nonempty
  have hv' : IsNonconstantPoint a (v + ct a c) := (Nc_add_ct_iff a v c).2 hv
  obtain ⟨x2, y2, h2, hv'e⟩ := co_ex a (ne_zero_of_nonconstant a hv')
  have hp' : IsNonconstantPoint a ((.some x1 y1 h1 : PtL a L) + (v + ct a c)) := by rw [← add_assoc]; exact (Nc_add_ct_iff a _ c).2 hp
  have e3 : (.some x1 y1 h1 : PtL a L) - (v + ct a c) = ((.some x1 y1 h1 : PtL a L) - v) + ct a (-c) := by rw [constantPoint_neg]; abel
  have hm' : IsNonconstantPoint a ((.some x1 y1 h1 : PtL a L) - (v + ct a c)) := by rw [e3]; exact (Nc_add_ct_iff a _ _).2 hm
  have hdis : ∀ Q, vp a (.some x1 y1 h1 : PtL a L) Q = 0 → vp a (v + ct a c) Q ≠ 0 := by
    intro Q hQ e
    have hx : x1 ∉ Q.1 := (pointValue_eq_zero_iff_pole hF ha h1 Q).1 hQ
    apply hc
    refine ⟨Q, hx, ?_⟩
    rw [pointValue_add a hF hE1 ha, pointValue_constPoint] at e
    exact neg_eq_of_add_eq_zero_right e
  rw [hv'e] at hv' hp' hm' hdis
  have key := par_deg a hF hE1 ha h1 h2 hu hv' hp' hm' hdis
  rw [← hv'e, ← add_assoc, degree_add_constantPoint a hF hCl hE1 ha (_ + v) c, e3, degree_add_constantPoint a hF hCl hE1 ha (_ - v) (-c),
    degree_add_constantPoint a hF hCl hE1 ha v c] at key
  exact key

end DegreeParallelogramProof
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
namespace DegreeParallelogramProof
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A LtL_E2_B LtL_E3_A LtL_E3_B LtL_E3_C LtL_E3_D LtL_E3_E LtL_E3_F LtL_E3_G LtL_E3_H
open ParallelogramDegreeNegation ParallelogramAdditionCoordinates ParallelogramLocalOrders ParallelogramDoublingCoordinates ParallelogramDegreeDoubling ParallelogramFinitePoles WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K) (hF : IsFunField K L) [IsAlgClosed K]
include hF

theorem pg2 (hE1 : E1) (ha : IsLegendreParameter a) {u : PtL a L} (hu : IsNonconstantPoint a u) : 0 < H.dg a u := by
  have hdeg := (PadicSections.V.CBaseT_base K L hF).2.2.2.2.2.1
  rcases u with _ | ⟨x, y, h⟩
  · exact absurd rfl (ne_zero_of_nonconstant a hu)
  obtain ⟨Qp, hQp⟩ := exists_pole hF (coord_not_mem_range_of_nonconstant a hF ha hu ⟨h, rfl⟩)
  have hq0 : vp a (.some x y h : PtL a L) Qp = 0 := (pointValue_eq_zero_iff_pole hF ha h Qp).2 hQp
  rw [degree_eq_deg_of_isNonconstantPoint a hu]
  exact deg_pos hdeg (EP_nonneg a hF hE1 ha hu 0) (fibreDivisor_pos_of_pointValue_eq a hF hE1 ha hu hq0)

theorem pg3 (ha : IsLegendreParameter a) (u : PtL a L) (x y : L) (hco : HasAffineCoordinates₂ u x y) :
    2 * H.dg a u = Module.finrank (IntermediateField.adjoin K {x}) L := by
  have hB := PadicSections.V.CBaseT_base K L hF
  have hdeg := hB.2.2.2.2.2.1
  by_cases hu : IsNonconstantPoint a u
  · obtain ⟨h, rfl⟩ := hco
    have hxnc := coord_not_mem_range_of_nonconstant a hF ha hu ⟨h, rfl⟩
    have htr : Transcendental K x := fun halg => hxnc (hF.2.2 x halg)
    obtain ⟨hx0, -, -⟩ := coord_ne_zero_of_nonconstant a hF ha hu ⟨h, rfl⟩
    obtain ⟨D, hD⟩ := hB.2.2.1 x hx0
    have hfr := degreeEqPoleDivisorDegree_holds K L hF x D htr hD
    have co0 : HasAffineCoordinates₂ ((.some x y h : PtL a L) - ct a 0) x y := by rw [ct_zero₂, sub_zero]; exact ⟨h, rfl⟩
    have hDV : ∀ V, D V = ord V x := (isDivOf_iff hF hx0 D).1 hD
    have hpt : ∀ V, max (-(D V)) 0 = 2 * FibreDivisor₂ a (.some x y h : PtL a L) 0 V := by
      intro V
      by_cases hxV : x ∈ V.1
      · have h0 := (ValuationOrderLemmas.le_one_iff hF V hx0).1 hxV
        rw [EP_eq_zero_of_vp_ne a hF ha hu (fun e => ((pointValue_eq_zero_iff_pole hF ha h V).1 e) hxV), hDV, max_eq_right (by omega)]; ring
      · have hq0 : vp a (.some x y h : PtL a L) V = 0 := (pointValue_eq_zero_iff_pole hF ha h V).2 hxV
        obtain ⟨-, -, hpos, hox, -⟩ := pole_ord hF V ha (LtL_E2_E.legendre_equation_of_nonsingular₂ h) hxV
        rw [EP_eq_ord_of_vp_eq a hF ha hu hq0 co0, hDV, hox, max_eq_left (by omega)]; ring
    have hsub : (FibreDivisor₂ a (.some x y h : PtL a L) 0).support ⊆ D.support := by
      intro V hV
      rw [Finsupp.mem_support_iff] at hV ⊢
      have hq0 : vp a (.some x y h : PtL a L) V = 0 := by by_contra hc; exact hV (EP_eq_zero_of_vp_ne a hF ha hu hc)
      have hxV : x ∉ V.1 := (pointValue_eq_zero_iff_pole hF ha h V).1 hq0
      obtain ⟨-, -, hpos, hox, -⟩ := pole_ord hF V ha (LtL_E2_E.legendre_equation_of_nonsingular₂ h) hxV
      rw [hDV, hox]; omega
    have hz : ∀ V ∈ D.support, V ∉ (FibreDivisor₂ a (.some x y h : PtL a L) 0).support → FibreDivisor₂ a (.some x y h : PtL a L) 0 V = 0 :=
      fun V _ hV => Finsupp.notMem_support_iff.1 hV
    rw [hfr, Finset.sum_congr rfl (fun V _ => hpt V), ← Finset.mul_sum, degree_eq_deg_of_isNonconstantPoint a hu, deg_sum hdeg, Finset.sum_subset hsub hz]
  · rw [dg_eq_zero_of_not_Nc a hu, mul_zero]
    obtain ⟨P, rfl⟩ := exists_eq_ct_of_not_isNonconstantPoint a hu
    obtain ⟨c, hc⟩ := ParallelogramDoublingCoordinates.mem_range_algebraMap_of_Co_ct a P hco
    have hbot : IntermediateField.adjoin K {x} = ⊥ :=
      IntermediateField.adjoin_simple_eq_bot_iff.2 (IntermediateField.mem_bot.2 ⟨c, hc⟩)
    have hnf : ¬ Module.Finite K L := by
      intro hfin
      obtain ⟨t, htr, -⟩ := hF.2.1
      exact htr (Algebra.IsIntegral.isIntegral t).isAlgebraic
    have h0 : Module.finrank (IntermediateField.adjoin K {x}) L = 0 := by
      rw [hbot, IntermediateField.finrank_bot']
      exact Module.finrank_of_not_finite hnf
    rw [h0]; rfl

end DegreeParallelogramProof

theorem degree_parallelogram_law_of (hCl : H.CollinearPoints) (hE1 : E1) : H.DegreeParallelogramLaw := by
  intro K L _ _ _ _ a hF ha u v
  exact ⟨DegreeParallelogramProof.pg1 a hF hCl hE1 ha u v, fun hu => DegreeParallelogramProof.pg2 a hF hE1 ha hu, fun x y hco => DegreeParallelogramProof.pg3 a hF ha u x y hco⟩

end PadicSections.G.LocalCurveModels
