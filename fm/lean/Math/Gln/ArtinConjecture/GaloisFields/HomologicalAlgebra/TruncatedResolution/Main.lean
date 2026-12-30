import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.StabiliserFiniteness
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.TruncatedResolution.BarCochains
set_option autoImplicit false
open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
open ArtinGaloisProofs.HomComplexMatrixModel IntegralDuality IntegralDuality.IntegralCochainIdentification

theorem ArtinGalois.Fam.l5Hom2_holds : ArtinGalois.Fam.L5Hom2 := by
  unfold ArtinGalois.Fam.L5Hom2
  intro Γ _ Fr nn hcd R M _ _ _ ρ
  have hex := exists_differential_inner_inverse Fr nn hcd
  refine ⟨homCochainComplex ρ (truncatedComplex Fr nn), fun k hk => ?_, fun k => ?_, ⟨?_⟩⟩
  · have hs : Subsingleton (TruncatedResolutionTerm Fr nn k ⟶ intRep₂ ρ) := by
      constructor
      intro a b
      refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))
      have hx : x = 0 := Subtype.ext (mem_gt Fr nn hk _ x.2)
      rw [hx, map_zero, map_zero]
    haveI : Subsingleton ((homCochainComplex ρ (truncatedComplex Fr nn)).X k) := hs
    exact ModuleCat.isZero_of_subsingleton _
  · refine ⟨(freeHomLinearEquiv ρ (Fin (Fr.m k))).toLinearMap ∘ₗ pre ρ (rT Fr nn hex k),
      pre ρ (iT Fr nn k) ∘ₗ (freeHomLinearEquiv ρ (Fin (Fr.m k))).symm.toLinearMap, ?_⟩
    apply LinearMap.ext
    intro f
    change iT Fr nn k ≫ (freeHomLinearEquiv ρ (Fin (Fr.m k))).symm (freeHomLinearEquiv ρ (Fin (Fr.m k)) (rT Fr nn hex k ≫ f)) = f
    rw [LinearEquiv.symm_apply_apply, ← Category.assoc, iT_comp_rT_eq_id, Category.id_comp]
  · exact (HomotopyEquiv.ofIso (isoBar ρ)).trans
      (homComplexHomotopyEquiv ρ (ProjectiveResolution.homotopyEquiv (resT Fr nn hex) (Rep.barResolution ℤ Γ)))
