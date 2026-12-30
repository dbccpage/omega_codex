import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.CompletionDefs
import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.Noetherian
import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.FlatOfDenseSubring
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.LocalCompletionFlat

theorem unit_iff {T : Type} [CommRing T] [IsNoetherianRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (a : T) :
    IsUnit (ArtinGalois.ReciprocityTheoremAssembly.toHat 𝔭 a) ↔ a ∉ 𝔭 := by
  have : IsNoetherianRing (Localization.AtPrime 𝔭) :=
    IsLocalization.isNoetherianRing 𝔭.primeCompl _ inferInstance
  have e : ArtinGalois.ReciprocityTheoremAssembly.toHat 𝔭 a = algebraMap (Localization.AtPrime 𝔭) (ArtinGalois.ReciprocityTheoremAssembly.Hat 𝔭)
      (algebraMap T (Localization.AtPrime 𝔭) a) := by
    simp [ArtinGalois.ReciprocityTheoremAssembly.toHat, ArtinGalois.ReciprocityTheoremAssembly.Hat, AdicCompletion.algebraMap_apply]
  rw [e, isUnit_map_iff]
  exact IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔭 a

theorem approx {A : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (t : ℕ)
    (r : AdicCompletion (maximalIdeal A) A) :
    ∃ a, r - algebraMap A _ a ∈ maximalIdeal (AdicCompletion (maximalIdeal A) A) ^ t := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (maximalIdeal A) A t r)
  refine ⟨a, ?_⟩
  have hk : r - algebraMap A _ a ∈ (maximalIdeal A ^ t • ⊤ : Submodule A (AdicCompletion (maximalIdeal A) A)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (maximalIdeal A).fg_of_isNoetherianRing,
      LinearMap.mem_ker, map_sub, AdicCompletion.algebraMap_apply, AdicCompletion.eval_of]
    exact sub_eq_zero.2 ha.symm
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow,
    ← AdicCompletion.maximalIdeal_eq_map] at hk
  exact hk

end ArtinGaloisProofs.LocalCompletionFlat

namespace ArtinGalois.ReciprocityTheoremAssembly

theorem hatFlat_holds : HatFlat := by
  intro S T _ _ _ _ f hf 𝔮 _ 𝔭 _ F hF
  have : IsNoetherianRing (Localization.AtPrime 𝔮) :=
    IsLocalization.isNoetherianRing 𝔮.primeCompl _ inferInstance
  have : IsNoetherianRing (Localization.AtPrime 𝔭) :=
    IsLocalization.isNoetherianRing 𝔭.primeCompl _ inferInstance
  have : IsNoetherianRing (Hat 𝔮) := ArtinGaloisProofs.LocalCompletionFlat.isNoetherianRing_completion _
  have : IsNoetherianRing (Hat 𝔭) := ArtinGaloisProofs.LocalCompletionFlat.isNoetherianRing_completion _
  obtain ⟨hloc, hcomm⟩ := hF
  have := hloc
  have h𝔮 : 𝔮 = 𝔭.comap f := by
    ext a
    rw [Ideal.mem_comap, ← not_iff_not, ← ArtinGaloisProofs.LocalCompletionFlat.unit_iff, ← ArtinGaloisProofs.LocalCompletionFlat.unit_iff,
      ← hcomm, isUnit_map_iff F]
  let φ := Localization.localRingHom 𝔮 𝔭 f h𝔮
  have hφ : φ.Flat := RingHom.Flat.localRingHom hf 𝔭 𝔮 h𝔮
  have hB : (algebraMap (Localization.AtPrime 𝔭) (Hat 𝔭)).Flat :=
    RingHom.flat_algebraMap_iff.2 inferInstance
  have hGeq : F.comp (algebraMap (Localization.AtPrime 𝔮) (Hat 𝔮)) =
      (algebraMap (Localization.AtPrime 𝔭) (Hat 𝔭)).comp φ := by
    refine IsLocalization.ringHom_ext 𝔮.primeCompl (RingHom.ext fun a => ?_)
    have h1 := hcomm a
    simp only [toHat, Hat, AdicCompletion.algebraMap_apply] at h1
    simp only [RingHom.comp_apply, AdicCompletion.algebraMap_apply, φ,
      Localization.localRingHom_to_map]
    simpa [AdicCompletion.algebraMap_apply] using h1
  have hG : (F.comp (algebraMap (Localization.AtPrime 𝔮) (Hat 𝔮))).Flat := by
    rw [hGeq]; exact RingHom.Flat.comp hφ hB
  have hFl : F.Flat := ArtinGaloisProofs.LocalCompletionFlat.flat_main (algebraMap _ _) F
    AdicCompletion.maximalIdeal_eq_map.symm (ArtinGaloisProofs.LocalCompletionFlat.approx) hG
  let _ := F.toAlgebra
  have : Module.Flat (Hat 𝔮) (Hat 𝔭) := hFl
  have : IsLocalHom (algebraMap (Hat 𝔮) (Hat 𝔭)) := hloc
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

end ArtinGalois.ReciprocityTheoremAssembly
