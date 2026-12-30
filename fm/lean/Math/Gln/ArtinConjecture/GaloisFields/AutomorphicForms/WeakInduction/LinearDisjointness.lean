import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.CoprimeDiscriminants
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate

open DworkFamily.St (Fld)

theorem fd_of_le {E F : Fld} [NumberField F] (h : E ≤ F) : FiniteDimensional ℚ E :=
  Module.Finite.of_injective ((IntermediateField.inclusion h).toRingHom.toRatAlgHom.toLinearMap)
    (IntermediateField.inclusion h).toRingHom.injective

theorem inf_bot (K₀ k' : Fld) [NumberField K₀] [NumberField k'] (hc : IsCoprime (discr K₀) (discr k')) :
    K₀ ⊓ k' = ⊥ := by
  haveI : FiniteDimensional ℚ ↥(K₀ ⊓ k') := fd_of_le (inf_le_right : K₀ ⊓ k' ≤ k')
  haveI : NumberField ↥(K₀ ⊓ k') := ⟨⟩
  have d1 : discr ↥(K₀ ⊓ k') ∣ discr K₀ := by
    letI := ArtinGalois.alg (inf_le_left : K₀ ⊓ k' ≤ K₀); exact NumberField.discr_dvd_discr _ _
  have d2 : discr ↥(K₀ ⊓ k') ∣ discr k' := by
    letI := ArtinGalois.alg (inf_le_right : K₀ ⊓ k' ≤ k'); exact NumberField.discr_dvd_discr _ _
  have hu : IsUnit (discr ↥(K₀ ⊓ k')) := hc.isUnit_of_dvd' d1 d2
  have h1 : Module.finrank ℚ ↥(K₀ ⊓ k') = 1 := by
    by_contra hne
    have hlt : 1 < Module.finrank ℚ ↥(K₀ ⊓ k') := by
      have := Module.finrank_pos (R := ℚ) (M := ↥(K₀ ⊓ k')); omega
    have h2 := NumberField.abs_discr_gt_two hlt
    rw [Int.isUnit_iff_abs_eq.mp hu] at h2
    norm_num at h2
  exact IntermediateField.finrank_eq_one_iff.1 (by convert h1)

theorem ld (K₀ k' : Fld) [NumberField K₀] [NumberField k'] (hG : IsGalois ℚ k')
    (hc : IsCoprime (discr K₀) (discr k')) : k'.LinearDisjoint K₀ := by
  haveI hk : @IsGalois ℚ _ k' _ k'.algebra' := by convert hG; skip
  haveI : @FiniteDimensional ℚ k' _ _ (@Algebra.toModule _ _ _ _ k'.algebra') := by
    convert (inferInstance : FiniteDimensional ℚ k')
  haveI : @FiniteDimensional ℚ K₀ _ _ (@Algebra.toModule _ _ _ _ K₀.algebra') := by
    convert (inferInstance : FiniteDimensional ℚ K₀)
  exact IntermediateField.LinearDisjoint.of_inf_eq_bot (by rw [inf_comm]; exact inf_bot K₀ k' hc)

end ArtinGaloisProofs.WeakInductionTransitivity
