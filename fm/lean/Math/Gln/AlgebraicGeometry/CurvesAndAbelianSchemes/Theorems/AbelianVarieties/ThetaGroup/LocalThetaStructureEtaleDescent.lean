import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.AdaptedFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackIdentity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackCancel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackComposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_thetaTypeLocally_of_isPullback_of_faithfullyFlat_etale

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem solution
    {g N n : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)]
    {S : Type} [CommRing S] (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S'] [Algebra.Etale S S']
    (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S')
    (h : PolarisedAbelianScheme.IsPullback (algebraMap S S') u u') (hu' : PolarisedAbelianScheme.ThetaTypeLocally δ S' u') :
    PolarisedAbelianScheme.ThetaTypeLocally δ S u := by
  intro R _ _ ζ hζ hζ'
  letI algS' : Algebra S' (R ⊗[S] S') := Algebra.TensorProduct.rightAlgebra
  have hζ₁ : (algebraMap R (R ⊗[S] S') ζ) ^ (N + 1) = 1 := by rw [← map_pow, hζ, map_one]
  have hζ₁' : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - (algebraMap R (R ⊗[S] S') ζ) ^ j) := by
    intro j hj hj'
    have h1 := (hζ' j hj hj').map (algebraMap R (R ⊗[S] S'))
    rwa [map_sub, map_one, map_pow] at h1
  obtain ⟨R', _, _, hff, het, X', e, hX', had⟩ := hu' (R ⊗[S] S') (algebraMap R (R ⊗[S] S') ζ) hζ₁ hζ₁'
  haveI := hff
  haveI := het
  letI algRR' : Algebra R R' := ((algebraMap (R ⊗[S] S') R').comp (algebraMap R (R ⊗[S] S'))).toAlgebra
  haveI : IsScalarTower R (R ⊗[S] S') R' :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := R ⊗[S] S') (A := R') (fun _ => rfl)
  refine ⟨R', inferInstance, inferInstance, Module.FaithfullyFlat.trans R (R ⊗[S] S') R',
    Algebra.Etale.comp R (R ⊗[S] S') R', X', e, ?_, had⟩
  have h2 := PolarisedAbelianScheme.IsPullback.trans (algebraMap S S')
    ((algebraMap (R ⊗[S] S') R').comp (algebraMap S' (R ⊗[S] S'))) u u' X'.toPolarisedAbelianScheme h hX'
  refine PolarisedAbelianScheme.IsPullback.congr_and_id.1 _ _ _ _ ?_ h2
  refine RingHom.ext fun s => ?_
  simp only [RingHom.comp_apply]
  change algebraMap (R ⊗[S] S') R' ((1 : R) ⊗ₜ[S] algebraMap S S' s) =
    algebraMap (R ⊗[S] S') R' (algebraMap R (R ⊗[S] S') (algebraMap S R s))
  congr 1
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']
end S_AlgebraicGeometry_PolarisedAbelianScheme_thetaTypeLocally_of_isPullback_of_faithfullyFlat_etale
end FermatProofs
end
section

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.PolarisedAbelianScheme.thetaTypeLocally_of_isPullback_of_faithfullyFlat_etale
    {g N n : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)]
    {S : Type} [CommRing S] (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S'] [Algebra.Etale S S']
    (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S')
    (h : PolarisedAbelianScheme.IsPullback (algebraMap S S') u u') (hu' : PolarisedAbelianScheme.ThetaTypeLocally δ S' u') :
    PolarisedAbelianScheme.ThetaTypeLocally δ S u := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_thetaTypeLocally_of_isPullback_of_faithfullyFlat_etale.solution
end
