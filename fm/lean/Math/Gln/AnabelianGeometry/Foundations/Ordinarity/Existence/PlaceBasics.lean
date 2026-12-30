import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.FiniteFibres
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem placeHasUniformizer_of_base (h : PadicSections.V.CurveBasicProperties.{u}) : PlaceHasUniformizer₂.{u} := by
  intro k F _ _ _ _ hF V
  exact (h k F hF).2.1 V

theorem functionZerosFinite_of_base (h : PadicSections.V.CurveBasicProperties.{u}) : FunctionZerosFinite.{u} := by
  intro k F _ _ _ _ hF f hf
  obtain ⟨D, hD⟩ := (h k F hF).2.2.1 f hf
  refine D.support.finite_toSet.subset ?_
  intro V hV
  simp only [Set.mem_ofPred_eq] at hV
  obtain ⟨t, ht⟩ := (h k F hF).2.1 V
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  rw [hD V t ht, h0, zpow_zero] at hV
  exact lt_irrefl _ hV

theorem placeResidueFieldConstant_of_base (h : PadicSections.V.CurveBasicProperties.{u}) : PlaceResidueFieldConstant.{u} := by
  intro k F _ _ _ _ hF V z hz
  have hdeg : V.deg = 1 := (h k F hF).2.2.2.2.2.1 V
  unfold HPlace.deg at hdeg
  have h1 : (1 : F) ∈ V.ring := V.1.one_mem
  have hne : (Submodule.Quotient.mk ⟨1, h1⟩ : V.ring ⧸ (V.max).comap V.ring.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    change ¬ V.1.valuation (1 : F) < 1
    rw [map_one]
    exact lt_irrefl _
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hdeg
    (Submodule.Quotient.mk ⟨z, hz⟩)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  change V.1.valuation (c • (1 : F) - z) < 1 at hc
  rw [← Algebra.algebraMap_eq_smul_one, Valuation.map_sub_swap] at hc
  exact hc

end O
end PadicSections
