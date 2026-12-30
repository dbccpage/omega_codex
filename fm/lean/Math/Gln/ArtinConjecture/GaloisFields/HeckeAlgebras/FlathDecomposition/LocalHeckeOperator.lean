import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.Flath
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.GlobalOperatorExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.DoubleCosetSum
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ModerateGrowth.GelfandEigenvalues
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicSpaces.VanishingStability
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.FlathFixedSpaces
open ArtinGalois.HarmonicCochainModel ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem mem_iInf_ker_sub_one_iff {G Y : Type} [Group G] [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ G Y)
    (K : Subgroup G) (v : Y) : v ∈ (⨅ g ∈ K, LinearMap.ker (ρ g - 1) : Submodule ℂ Y) ↔ ∀ g ∈ K, ρ g v = v := by
  simp [Submodule.mem_iInf, sub_eq_zero]

theorem orbit_sum_fixed {G Y : Type} [Group G] [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ G Y)
    (K : Subgroup G) (t : G) (hf : (MulAction.orbit K (t : G ⧸ K)).Finite) (v : Y) (hv : ∀ k ∈ K, ρ k v = v)
    (g : G) (hg : g ∈ K) :
    ρ g (∑ h ∈ hf.toFinset, ρ (Quotient.out h) v) = ∑ h ∈ hf.toFinset, ρ (Quotient.out h) v := by
  rw [map_sum]
  set k0 : K := ⟨g, hg⟩
  have key : ∀ h : G ⧸ K, ρ g (ρ (Quotient.out h) v) = ρ (Quotient.out (k0 • h)) v := by
    intro h
    have hmk : ((Quotient.out (k0 • h) : G) : G ⧸ K) = ((g * Quotient.out h : G) : G ⧸ K) := by
      rw [QuotientGroup.out_eq', show g * Quotient.out h = g • Quotient.out h from rfl,
        ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
      rfl
    have hk := QuotientGroup.eq.1 hmk
    have he : g * Quotient.out h = Quotient.out (k0 • h) * ((Quotient.out (k0 • h))⁻¹ * (g * Quotient.out h)) := by
      group
    rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply, hv _ hk]
  refine Finset.sum_nbij' (fun h => k0 • h) (fun h => k0⁻¹ • h) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Set.Finite.mem_toFinset] at ha ⊢
    obtain ⟨k, rfl⟩ := ha
    exact ⟨k0 * k, mul_smul _ _ _⟩
  · intro a ha
    rw [Set.Finite.mem_toFinset] at ha ⊢
    obtain ⟨k, rfl⟩ := ha
    exact ⟨k0⁻¹ * k, mul_smul _ _ _⟩
  · intro a _; exact inv_smul_smul k0 a
  · intro a _; exact smul_inv_smul k0 a
  · intro a _; exact key a

theorem localHeckeResCorIdentity_ex {G Y : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [AddCommGroup Y] [Module ℂ Y]
    (ρ : Representation ℂ G Y) (K : Subgroup G) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (t : G) :
    ∃ T : (⨅ g ∈ K, LinearMap.ker (ρ g - 1) : Submodule ℂ Y) →ₗ[ℂ] (⨅ g ∈ K, LinearMap.ker (ρ g - 1) : Submodule ℂ Y),
      ∀ v, ((T v) : Y) = ∑ᶠ h ∈ MulAction.orbit K (t : G ⧸ K), ρ (Quotient.out h) v := by
  have hf := ArtinGaloisProofs.GlobalHeckeOperator.orbit_finite_loc K ho hc t
  let F : Submodule ℂ Y := ⨅ g ∈ K, LinearMap.ker (ρ g - 1)
  have hmem : ∀ v : F, (∑ h ∈ hf.toFinset, ρ (Quotient.out h) (v : Y)) ∈ F := by
    intro v
    rw [mem_iInf_ker_sub_one_iff]
    intro g hg
    exact orbit_sum_fixed ρ K t hf v ((mem_iInf_ker_sub_one_iff ρ K v).1 v.2) g hg
  refine ⟨{ toFun := fun v => ⟨_, hmem v⟩, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro a b; ext; simp [Finset.sum_add_distrib]
  · intro c a; ext; simp [Finset.smul_sum]
  · intro v
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [finsum_mem_eq_finite_toFinset_sum _ hf]

end ArtinGaloisProofs.FlathFixedSpaces
