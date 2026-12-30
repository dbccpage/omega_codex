import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPullback.Main
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
namespace ParallelogramDegreeNegation
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A LtL_E2_B LtL_E3_A LtL_E3_B LtL_E3_C LtL_E3_D LtL_E3_E LtL_E3_F LtL_E3_G LtL_E3_H WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K)

theorem degree_eq_deg_of_isNonconstantPoint {u : PtL a L} (hu : IsNonconstantPoint a u) : H.dg a u = HDiv.deg (FibreDivisor₂ a u 0) := by
  unfold H.dg; rw [if_pos hu]; rfl

theorem dg_eq_zero_of_not_Nc {u : PtL a L} (hu : ¬ IsNonconstantPoint a u) : H.dg a u = 0 := by
  unfold H.dg; rw [if_neg hu]

theorem constantPoint_neg (c : Pt a) : (ct a (-c) : PtL a L) = -ct a c := by
  have h := ct_add₂ (L := L) (a := a) (-c) c
  rw [neg_add_cancel, ct_zero₂] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem Nc_add_ct_iff (u : PtL a L) (c : Pt a) : IsNonconstantPoint a (u + ct a c) ↔ IsNonconstantPoint a u := by
  constructor
  · intro h ⟨P, hP⟩; apply h; exact ⟨P + c, by rw [ct_add₂, hP]⟩
  · intro h ⟨P, hP⟩; apply h; exact ⟨P - c, by rw [sub_eq_add_neg, ct_add₂, constantPoint_neg, hP, add_neg_cancel_right]⟩

theorem Nc_neg_iff (u : PtL a L) : IsNonconstantPoint a (-u) ↔ IsNonconstantPoint a u := by
  constructor
  · intro h ⟨P, hP⟩; apply h; exact ⟨-P, by rw [constantPoint_neg, hP]⟩
  · intro h ⟨P, hP⟩; apply h; exact ⟨-P, by rw [constantPoint_neg, hP, neg_neg]⟩

variable (hF : IsFunField K L) [IsAlgClosed K]
include hF

theorem EP_add_ct_zero (hE1 : E1) (ha : IsLegendreParameter a) {u : PtL a L} (hu : IsNonconstantPoint a u) (c : Pt a) :
    FibreDivisor₂ a (u + ct a c) 0 = FibreDivisor₂ a u (-c) := by
  have hu' : IsNonconstantPoint a (u + ct a c) := (Nc_add_ct_iff a u c).2 hu
  symm
  apply eq_fibreDivisor_of_isPointPullback a hF ha hu' 0
  intro Q
  have hv : vp a (u + ct a c) Q = vp a u Q + c := by rw [pointValue_add a hF hE1 ha, pointValue_constPoint]
  have hw : u + ct a c - ct a 0 = u - ct a (-c) := by rw [ct_zero₂, sub_zero, constantPoint_neg, sub_neg_eq_add]
  constructor
  · intro hne
    apply EP_eq_zero_of_vp_ne a hF ha hu
    intro e; apply hne; rw [hv, e, neg_add_cancel]
  · intro heq x y t hco ht
    rw [hw] at hco
    have e : vp a u Q = -c := by rw [hv] at heq; exact eq_neg_of_add_eq_zero_left heq
    exact ((isPointPullback_fibreDivisor a hF ha hu (-c)) Q).2 e x y t hco ht

theorem degree_add_constantPoint (hCl : H.CollinearPoints) (hE1 : E1) (ha : IsLegendreParameter a) (u : PtL a L) (c : Pt a) : H.dg a (u + ct a c) = H.dg a u := by
  by_cases hu : IsNonconstantPoint a u
  · rw [degree_eq_deg_of_isNonconstantPoint a ((Nc_add_ct_iff a u c).2 hu), degree_eq_deg_of_isNonconstantPoint a hu, EP_add_ct_zero a hF hE1 ha hu c]
    rcases u with _ | ⟨x, y, h⟩
    · exact absurd rfl (ne_zero_of_nonconstant a hu)
    · exact deg_const a hF hCl hE1 ha h hu (-c)
  · rw [dg_eq_zero_of_not_Nc a hu, dg_eq_zero_of_not_Nc a (fun h => hu ((Nc_add_ct_iff a u c).1 h))]

theorem EP_neg_zero (hE1 : E1) (ha : IsLegendreParameter a) {u : PtL a L} (hu : IsNonconstantPoint a u) : FibreDivisor₂ a (-u) 0 = FibreDivisor₂ a u 0 := by
  have hu' : IsNonconstantPoint a (-u) := (Nc_neg_iff a u).2 hu
  symm
  apply eq_fibreDivisor_of_isPointPullback a hF ha hu' 0
  intro Q
  have hv : vp a (-u) Q = -vp a u Q := by
    have := pointValue_sub a hF hE1 ha Q 0 u
    rwa [zero_sub, pointValue_zero₂, zero_sub] at this
  constructor
  · intro hne
    apply EP_eq_zero_of_vp_ne a hF ha hu
    intro e; apply hne; rw [hv, e, neg_zero]
  · intro heq x y t hco ht
    have e : vp a u Q = 0 := by rw [hv, neg_eq_zero] at heq; exact heq
    rw [ct_zero₂, sub_zero] at hco
    obtain ⟨h0, e0⟩ := hco
    have hn : (-(.some x y h0 : PtL a L)) = u := by rw [← e0, neg_neg]
    obtain ⟨h1, e1⟩ := neg_pt (algebraMap K L a) h0
    rw [e1] at hn
    have hco' : HasAffineCoordinates₂ (u - ct a 0) x (-y) := by rw [ct_zero₂, sub_zero, ← hn]; exact ⟨h1, rfl⟩
    have := ((isPointPullback_fibreDivisor a hF ha hu 0) Q).2 e x (-y) t hco' ht
    rw [div_neg, Valuation.map_neg] at this
    exact this

theorem point_degree_neg (hE1 : E1) (ha : IsLegendreParameter a) (u : PtL a L) : H.dg a (-u) = H.dg a u := by
  by_cases hu : IsNonconstantPoint a u
  · rw [degree_eq_deg_of_isNonconstantPoint a ((Nc_neg_iff a u).2 hu), degree_eq_deg_of_isNonconstantPoint a hu, EP_neg_zero a hF hE1 ha hu]
  · rw [dg_eq_zero_of_not_Nc a hu, dg_eq_zero_of_not_Nc a (fun h => hu ((Nc_neg_iff a u).1 h))]

end ParallelogramDegreeNegation
end PadicSections.G.LocalCurveModels
