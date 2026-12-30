import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.IntegralPolynomials
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open scoped IntermediateField.algebraAdjoinAdjoin

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem mem_It_of_Nm_of_forall_place (h0 : M0) (M : GaussModel b F) {a : F} (hN : M.IsIntegralOnAllComponents a)
    (hP : ∀ P : HPlace Ω F, M.t ∈ P.1 → a ∈ P.1) : a ∈ IntegralOverChart b M.t := by
  obtain ⟨i0⟩ := nonempty_fin_n_of_M0 M h0
  have hom := isIntegral_adjoin_of_forall_place_mem M hP
  have hgs := isIntegral_gauss_ring_of_regular M i0 hN hP
  haveI : IsIntegrallyClosed (Algebra.adjoin Ω {M.t}) :=
    IsIntegrallyClosed.of_equiv (Polynomial.algEquivOfTranscendental Ω M.t M.ff.2.1).toRingEquiv
  have hK1 := minpoly.isIntegrallyClosed_eq_field_fractions' (R := Algebra.adjoin Ω {M.t}) Ω⟮M.t⟯ hom
  let R : ValuationSubring Ω⟮M.t⟯ := (M.V i0).comap (algebraMap Ω⟮M.t⟯ F)
  letI : Algebra R F := ((algebraMap Ω⟮M.t⟯ F).comp (algebraMap R Ω⟮M.t⟯)).toAlgebra
  haveI : IsScalarTower R Ω⟮M.t⟯ F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hR : IsIntegral R a := by
    refine isIntegral_of_range_algebraMap_subset ?_ hgs
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    have : x ∈ (algebraMap R F).range := by
      refine (Subring.closure_le (t := (algebraMap R F).range)).2 ?_ hx
      rintro y ⟨hyK, hyV⟩
      exact ⟨⟨⟨y, hyK⟩, ValuationSubring.mem_comap.2 hyV⟩, rfl⟩
    exact this
  have hK2 := minpoly.isIntegrallyClosed_eq_field_fractions' (R := R) Ω⟮M.t⟯ hR
  have hint : IsIntegral Ω⟮M.t⟯ a := hom.tower_top
  show IsIntegral (Subring.closure (insert M.t (algebraMap Ω F '' (b.O : Set Ω)))) a
  refine isIntegral_of_monic_coeff_mem_range₂ (p := (minpoly Ω⟮M.t⟯ a).map (algebraMap Ω⟮M.t⟯ F)) ((minpoly.monic hint).map _)
    (fun n => ?_) (by rw [Polynomial.eval_map_algebraMap, minpoly.aeval])
  rw [Polynomial.coeff_map]
  have hz1 : algebraMap Ω⟮M.t⟯ F ((minpoly Ω⟮M.t⟯ a).coeff n) ∈ Algebra.adjoin Ω {M.t} := by
    rw [hK1, Polynomial.coeff_map, ← IsScalarTower.algebraMap_apply]
    exact ((minpoly (Algebra.adjoin Ω {M.t}) a).coeff n).2
  have hz2 : algebraMap Ω⟮M.t⟯ F ((minpoly Ω⟮M.t⟯ a).coeff n) ∈ M.V i0 := by
    rw [hK2, Polynomial.coeff_map]
    exact ValuationSubring.mem_comap.1 ((minpoly R a).coeff n).2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz1
  obtain ⟨q, hq⟩ := hz1
  refine ⟨⟨_, ?_⟩, rfl⟩
  have := aeval_mem_closure_of_mem_prolongation M i0 q (by rw [show (aeval M.t) q = _ from hq]; exact hz2)
  rwa [show (aeval M.t) q = _ from hq] at this

theorem chartIntegralityCriterion_holds (h0 : M0) : ChartIntegralityCriterion := fun _ _ _ _ _ _ _ _ _ _ M _ =>
  ⟨regular_of_mem_integralOverChart M, fun h => mem_It_of_Nm_of_forall_place h0 M h.1 h.2⟩

end
end PadicSections.G.LocalCurveModels
