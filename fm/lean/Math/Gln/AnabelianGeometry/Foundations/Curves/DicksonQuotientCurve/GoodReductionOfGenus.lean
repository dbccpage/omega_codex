import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.DegreeGenusStatement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.GaussRingGoodReduction
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.Equivariance
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.GoodReductionLemmas
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.Transcendence

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B PadicSections.V

theorem dicksonGoodReduction_of_degree_of_genus (hD : DicksonCurveDegreeTwo) (hG : DicksonCurveGenusTen) : QuotientCurveGoodReduction := by
  intro F _ _ _ hF c d hd C _ _ wC yC σC hC w hw hzz e he t₀ ht₀ C₀ _ _ w₀ y₀ exists_place_above₆
  let _ : Algebra (IsLocalRing.ResidueField w) C₀ :=
    ((algebraMap (AlgebraicClosure F) C₀).comp e.toRingHom).toAlgebra
  have : CharP (RatFuncClosure F) 2 := charP_of_injective_algebraMap (algebraMap F (RatFuncClosure F)).injective 2
  have : CharP (AlgebraicClosure F) 2 :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2
  have : IsAlgClosed (IsLocalRing.ResidueField w) :=
    IsAlgClosed.of_ringEquiv (AlgebraicClosure F) (IsLocalRing.ResidueField w) e.symm
  have : CharP (IsLocalRing.ResidueField w) 2 :=
    charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective 2
  have htw : HE.ratFuncVariableInClosure (F := F) ∈ w := by rw [← w.valuation_le_one_iff]; exact not_lt.1 hzz
  have hcw := algebraMap_finiteField_mem_valuationSubring w c
  have hdw := algebraMap_finiteField_mem_valuationSubring w d
  set aK : RatFuncClosure F := algebraMap F (RatFuncClosure F) c + algebraMap F (RatFuncClosure F) d * HE.ratFuncVariableInClosure (F := F) with haK
  have haw : aK ∈ w := add_mem hcw (mul_mem hdw htw)
  set aw : w := ⟨aK, haw⟩ with hawdef
  obtain ⟨hCf0, -, hCeq, hCgen, hσc, hσwy⟩ := hC
  obtain ⟨hC₀f, -, hC₀eq, hC₀gen⟩ := exists_place_above₆
  obtain ⟨htr, hgn⟩ := transcendence_and_constant_transfer.2 (IsLocalRing.ResidueField w) (AlgebraicClosure F) C₀
    e w₀ y₀
  have hz₀T' : Transcendental (AlgebraicClosure F) w₀ :=
    transcendental_of_sq_add_eq_aeval (DicksonPolyRec _ 21) hC₀f (by rw [hC₀eq, eval_dicksonPolyRec_algebraMap]) hC₀gen
  have hz₀T : Transcendental (IsLocalRing.ResidueField w) w₀ := htr hz₀T'
  have hgen₀ := hgn hC₀gen
  have hres_a : algebraMap (IsLocalRing.ResidueField w) C₀ (IsLocalRing.residue w aw) =
      algebraMap (AlgebraicClosure F) C₀ (algebraMap F (AlgebraicClosure F) c +
        algebraMap F (AlgebraicClosure F) d * t₀) := by
    change algebraMap _ C₀ (e (IsLocalRing.residue w aw)) = _
    have h1 : aw = (⟨_, hcw⟩ : w) + ⟨_, hdw⟩ * ⟨_, htw⟩ := rfl
    rw [h1, map_add, map_mul, map_add, map_mul, he c hcw, he d hdw, ht₀ htw]
  have hC₀eq' : y₀ ^ 2 + y₀ = (DicksonPolyRec (algebraMap (IsLocalRing.ResidueField w) C₀
      (IsLocalRing.residue w aw)) 21).eval w₀ := by
    rw [hres_a]; exact hC₀eq
  have hzT : Transcendental (RatFuncClosure F) wC :=
    transcendental_of_sq_add_eq_aeval (DicksonPolyRec aK 21) hCf0 (by rw [hCeq, eval_dicksonPolyRec_algebraMap]) hCgen
  obtain ⟨hYF, hYg⟩ := hG (RatFuncClosure F) aK C wC yC hzT hCeq hCgen
  obtain ⟨hY₀F, hY₀g⟩ := hG (IsLocalRing.ResidueField w) (IsLocalRing.residue w aw) C₀ w₀ y₀
    hz₀T hC₀eq' hgen₀
  have hYd := hD (RatFuncClosure F) aK C wC yC hzT hCeq hCgen
  have hY₀d := hD (IsLocalRing.ResidueField w) (IsLocalRing.residue w aw) C₀ w₀ y₀ hz₀T hC₀eq'
    hgen₀
  obtain ⟨hm, hn⟩ := X_sq_add_X_sub_C_monic_natDegree (R := Polynomial w) (DicksonPolyRec aw 21)
  have H : IsGaussReductionData w 2 (X ^ 2 + X - Polynomial.C (DicksonPolyRec aw 21)) wC yC w₀ y₀ := by
    refine ⟨by norm_num, hm, hn, ?_, ?_, hzT, hYd, hCgen, hz₀T, hY₀d, hgen₀⟩
    · show BivariateEval _ _ _ _ = 0
      rw [bivariateEval_dicksonEquation, sub_eq_zero]; exact hCeq
    · show BivariateEval _ _ _ _ = 0
      rw [bivariateEval_dicksonEquation, sub_eq_zero]; exact hC₀eq'
  obtain ⟨G, nd, hA, hred, hzA, hyA, hz, hy⟩ := gaussRing_good_reduction H 10 hYF hY₀F hYg hY₀g
  refine ⟨G, nd, hzA, hyA, hz, hy, ?_⟩
  intro g hgw s hs1 hs2 hsc a ha
  rw [hA] at ha
  obtain ⟨hm', hr⟩ := gaussRing_residue_equivariant H (σC g).toRingHom
    (g : RatFuncClosure F ≃ₐ[RatFunc F] RatFuncClosure F).toRingEquiv.toRingHom (fun c hc => (hgw c).2 hc)
    (fun c => hσc g c) s.toRingHom (fun c hc => hsc c hc ((hgw c).2 hc)) (Polynomial.C X) X
    (by rw [bivariateEval_C_X]; exact (hσwy g).1)
    (by rw [bivariateEval_X]; exact (hσwy g).2)
    (by rw [bivariateEval_C_X]; exact hs1)
    (by rw [bivariateEval_X]; exact hs2)
    a ha
  refine ⟨by rw [hA]; exact hm', ?_⟩
  rw [show (σC g) a = (σC g).toRingHom a from rfl, hred _ hm', hred _ ha]
  exact hr

end G
end PadicSections
