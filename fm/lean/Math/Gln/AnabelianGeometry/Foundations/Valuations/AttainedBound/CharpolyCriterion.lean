import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.IntegralOverGauss
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.FormsStatements
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ExtensionStatement
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.ValueFiniteness
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ExtensionExists

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem grdNineAFormsChar_of (hE : ExistsRingOverGaussValuation) : MemGaussRingIffCharpolyCoeff := by
  intro k₁ L _ _ _ p O z hS _ y
  obtain ⟨W₀, hW₀⟩ := hE k₁ L p O z hS
  letI : Algebra (W₀.comap (algebraMap (IntermediateField.adjoin k₁ {z}) L)) L :=
    ((algebraMap (IntermediateField.adjoin k₁ {z}) L).comp
      (algebraMap (W₀.comap (algebraMap (IntermediateField.adjoin k₁ {z}) L))
        (IntermediateField.adjoin k₁ {z}))).toAlgebra
  haveI : IsScalarTower (W₀.comap (algebraMap (IntermediateField.adjoin k₁ {z}) L))
      (IntermediateField.adjoin k₁ {z}) L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  constructor
  · intro hy i W hW
    have hint := grdNineACharB_int O z W₀ hW₀ _ rfl y hy
    have hc := grdNineACharA_coefInt (K := IntermediateField.adjoin k₁ {z}) y hint i
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hc
    have h0 : (((LinearMap.charpoly (Algebra.lmul (IntermediateField.adjoin k₁ {z}) L y)).coeff i :
        IntermediateField.adjoin k₁ {z}) : L) ∈ W₀ := by
      rw [← hr]; exact r.2
    exact mem_of_mem_of_gauss_of_mem_adjoin O z W₀ W hW₀ hW _ (Subtype.prop _) h0
  · intro h W hW
    have hCH := Algebra.aeval_self_charpoly_lmul (R := IntermediateField.adjoin k₁ {z}) y
    have hl : (LinearMap.charpoly (Algebra.lmul (IntermediateField.adjoin k₁ {z}) L y)).map
        (algebraMap (IntermediateField.adjoin k₁ {z}) L) ∈ Polynomial.lifts W.subtype :=
      (lifts_iff_coeff_lifts _).2 (fun n => ⟨⟨_, h n W hW⟩, by simp [coeff_map]⟩)
    obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hl ((LinearMap.charpoly_monic _).map _)
    have hint : IsIntegral W y := ⟨q, hqm, by
      rw [← eval_map]
      have e : q.map (algebraMap W L) = q.map W.subtype := rfl
      rw [e, hq, eval_map, ← aeval_def, hCH]⟩
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hw]
    exact w.2

theorem GrdNineAFormsChar_holds : MemGaussRingIffCharpolyCoeff := grdNineAFormsChar_of GrdGaussEx_holds

end G
end PadicSections
