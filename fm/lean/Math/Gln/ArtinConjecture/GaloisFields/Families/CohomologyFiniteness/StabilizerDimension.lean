import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.HomologyViaResolution
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.GeometricDatumPullback
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.TorsionCoefficients
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.TensorResolution
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.CongruenceGeometricDatum
set_option autoImplicit false
open CategoryTheory
noncomputable section
namespace ArtinGaloisProofs.ArithmeticGroupFiniteComplex
section pt
variable {Γ Y S : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S]

theorem pt_geo {𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y} {n : ℕ} (X : IntegralDuality.HoroballGeometricDatum S 𝒮 n) (σ0 : S) :
    Nonempty (IntegralDuality.HoroballGeometricDatum PUnit (IntegralDuality.ProjectionToPlacesOverL.familyRestrictSubgroup (MulAction.stabilizer Γ σ0) 𝒮) n) := by
  classical
  have hfin : ∀ σ : S, ∃ F : Set (Γ × PUnit), F.Finite ∧ ∀ (γ : Γ) (σ' : PUnit), σ0 = γ • σ →
      ∃ δ : MulAction.stabilizer Γ σ0, ((δ : Γ) * γ, δ • σ') ∈ F := by
    intro σ
    by_cases h : ∃ γ0 : Γ, σ0 = γ0 • σ
    · obtain ⟨γ0, h0⟩ := h
      refine ⟨{(γ0, PUnit.unit)}, Set.finite_singleton _, fun γ σ' hγ => ?_⟩
      have hδ : γ0 * γ⁻¹ ∈ MulAction.stabilizer Γ σ0 := by
        rw [MulAction.mem_stabilizer_iff, mul_smul]
        conv_lhs => rw [hγ]
        rw [inv_smul_smul, ← h0]
      exact ⟨⟨_, hδ⟩, by simp⟩
    · exact ⟨∅, Set.finite_empty, fun γ σ' hγ => absurd ⟨γ, hγ⟩ h⟩
  obtain ⟨X', -, -⟩ := IntegralDuality.geometricDatum_pullback_holds Γ (MulAction.stabilizer Γ σ0) Y Y S PUnit 𝒮 (IntegralDuality.ProjectionToPlacesOverL.familyRestrictSubgroup _ 𝒮) n X
    (MulAction.stabilizer Γ σ0).subtype id (fun _ => σ0) Subtype.val_injective Function.bijective_id
    (fun γ y => rfl) (fun γ _ => (MulAction.mem_stabilizer_iff.1 γ.2).symm)
    (fun A => by simp [IntegralDuality.ProjectionToPlacesOverL.familyRestrictSubgroup]) inferInstance hfin
  exact ⟨X'⟩

theorem pt_fin {𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y} {n : ℕ} (X : IntegralDuality.HoroballGeometricDatum S 𝒮 n) (σ0 : S) :
    Nonempty (IntegralDuality.FiniteFreeGroupRingResolution (MulAction.stabilizer Γ σ0) PUnit) ∧ ∀ (Λ N : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N]
      (ρ : Representation Λ (MulAction.stabilizer Γ σ0) N) (j : ℕ), n < j →
      Subsingleton (groupCohomology (Rep.of ρ) j) := by
  obtain ⟨X'⟩ := pt_geo X σ0
  refine ⟨IntegralDuality.fpRes IntegralDuality.Top.dual IntegralDuality.piH IntegralDuality.mapLaw X', fun Λ N _ _ _ ρ j hj => ?_⟩
  have h := (IntegralDuality.cdLe_of_mapLaw_homT_cohFin IntegralDuality.Top.dual IntegralDuality.piH IntegralDuality.mapLaw IntegralDuality.groupHomology_finsupp_equiv_kerIm IntegralDuality.cohFin X' Λ N ρ j hj).1
  let e : N ≃ₗ[Λ] (PUnit → N) := (LinearEquiv.funUnique PUnit Λ N).symm
  have he : ∀ g, e.toLinearMap ∘ₗ ρ g = (ArithmeticGroupCohomology.funRho PUnit (Rep.of ρ)) g ∘ₗ e.toLinearMap := by
    intro g; ext x u
    simp [e, ArithmeticGroupCohomology.funRho]
  let iso : Rep.of ρ ≅ ArithmeticGroupCohomology.funRep PUnit (Rep.of ρ) := Rep.mkIso (Representation.Equiv.mk e he)
  let iso2 := (groupCohomology.functor Λ (MulAction.stabilizer Γ σ0) j).mapIso iso
  have h2 : Subsingleton ((groupCohomology.functor Λ (MulAction.stabilizer Γ σ0) j).obj
      (ArithmeticGroupCohomology.funRep PUnit (Rep.of ρ))) := h
  exact iso2.toLinearEquiv.injective.subsingleton
end pt
end ArtinGaloisProofs.ArithmeticGroupFiniteComplex
