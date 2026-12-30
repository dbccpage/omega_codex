import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.InducedModel
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeriesSupport.PrincipalSeriesStability
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinGaloisProofs.FullInducedIsomorphism
open ArtinGalois.PrincipalSeriesJacquet

theorem comp_one {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n)
    (hg : σ.Generic) (hN : (r x n σ).N = 0) (C : Fin n → (x.Kˣ →* ℂˣ)) (U : Fin n → LocalCorrespondence.WD x 1)
    (hS : LocalCorrespondence.WD.IsSum U 0 (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ))) (hU : ∀ k, ChU a (U k) (C k)) : Comp C 1 fun _ => σ := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  obtain ⟨e, he⟩ := iso_ind hL σ hg hN C U hS hU M
  let Φ : PS C →ₗ[ℂ] σ.V := e.toLinearMap ∘ₗ toInd M C
  have hinj : Function.Injective Φ := fun f f' h => toInd_inj M C (e.injective h)
  have hsurj : Function.Surjective Φ := e.surjective.comp (toInd_surj M C)
  obtain ⟨P, hP⟩ := (PS C).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hT : ∀ f (hf : f ∈ PS C), Φ (P f) = Φ ⟨f, hf⟩ := fun f hf => congrArg Φ (LinearMap.congr_fun hP ⟨f, hf⟩)
  have hst : Stab (PS C) := fun g f hf => pSStab_holds x n C g f hf
  refine ⟨![⊥, PS C], rfl, rfl, fun k => ?_⟩
  have hk : k = 0 := Subsingleton.elim _ _
  subst hk
  refine ⟨bot_le, fun g f hf => ?_, hst, Φ ∘ₗ P, Set.eq_univ_of_forall fun y => ?_, fun f hf => ?_, fun g f hf => ?_⟩
  · show rr g f ∈ (⊥ : Submodule ℂ (GL (Fin n) x.K → ℂ))
    rw [show f = 0 from hf, map_zero]
    exact Submodule.zero_mem _
  · obtain ⟨⟨f, hf⟩, rfl⟩ := hsurj y
    exact ⟨f, hf, hT f hf⟩
  · show Φ (P f) = 0 ↔ f ∈ (⊥ : Submodule ℂ (GL (Fin n) x.K → ℂ))
    rw [hT f hf, Submodule.mem_bot]
    exact ⟨fun h => congrArg Subtype.val (hinj (h.trans (map_zero Φ).symm)),
      fun h => (congrArg Φ (Subtype.ext h : (⟨f, hf⟩ : PS C) = 0)).trans (map_zero Φ)⟩
  · show Φ (P (rr g f)) = σ.π g (Φ (P f))
    rw [hT _ (hst g f hf), hT f hf]
    obtain ⟨g, rfl⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := M.c) g
    refine Eq.trans (congrArg e ?_) (he g (toInd M C ⟨f, hf⟩))
    refine Subtype.ext (funext fun y => ?_)
    show f (AutomorphicRepresentationsGL.Ld.gm M.c y * AutomorphicRepresentationsGL.Ld.gm M.c g) • base M C = f (AutomorphicRepresentationsGL.Ld.gm M.c (y * g)) • base M C
    rw [map_mul]

end ArtinGaloisProofs.FullInducedIsomorphism

namespace ArtinGalois.PrincipalSeriesJacquet

theorem genericMonodromyZeroIsPrincipalSeries_holds : ArtinGalois.PrincipalSeriesJacquet.GenericMonodromyZeroIsPrincipalSeries := by
  unfold ArtinGalois.PrincipalSeriesJacquet.GenericMonodromyZeroIsPrincipalSeries
  intro a ε r hL x n σ hg hN C hU
  obtain ⟨U, hS, hC⟩ := hU
  exact ArtinGaloisProofs.FullInducedIsomorphism.comp_one hL σ hg hN C U hS hC

end ArtinGalois.PrincipalSeriesJacquet
end
