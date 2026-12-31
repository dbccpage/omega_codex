import Gln.ArtinConjecture.AllFieldsProofs.FiniteFreeResolutions.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RRegular3

open TensorProduct ArtinAllFieldsProofs.HomStack

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem free_of_free_tensor [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] (h : Module.Free B (B ⊗[A] M)) :
    Module.Free A M := by
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : Module.Flat A M := Module.Flat.of_flat_tensorProduct A M B
  exact Module.free_of_flat_of_isLocalRing

noncomputable def tensorKerEquiv [Module.Flat A B] {N M : Type} [AddCommGroup N] [Module A N]
    [AddCommGroup M] [Module A M] (f : N →ₗ[A] M) :
    (B ⊗[A] LinearMap.ker f) ≃ₗ[B] LinearMap.ker (f.baseChange B) := by
  have hinj : Function.Injective ((LinearMap.ker f).subtype.baseChange B) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  have hex : Function.Exact ((LinearMap.ker f).subtype.baseChange B) (f.baseChange B) := by
    rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_exact B (LinearMap.exact_subtype_ker_map f)
  have hker : LinearMap.ker (f.baseChange B) = LinearMap.range ((LinearMap.ker f).subtype.baseChange B) :=
    LinearMap.exact_iff.mp hex
  exact (LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hker.symm)


theorem finiteFreeResolution_of_tensor [IsNoetherianRing A] [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)]
    [Module.Flat A B]
    (hS : ∀ {n : ℕ} {M : Type} [AddCommGroup M] [Module B M] {r : ℕ} (f : (Fin r → B) →ₗ[B] M),
      Function.Surjective f → HasFiniteFreeResolution₂ B M (n + 1) → HasFiniteFreeResolution₂ B (LinearMap.ker f) n) :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
      HasFiniteFreeResolution₂ B (B ⊗[A] M) n → HasFiniteFreeResolution₂ A M n
  | 0, M, _, _, _, h => ⟨inferInstance, free_of_free_tensor M h.2⟩
  | n + 1, M, _, _, _, h => by
    obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' A M
    let e : B ⊗[A] (Fin r → A) ≃ₗ[B] (Fin r → B) := TensorProduct.piScalarRight A B B (Fin r)
    let bf := f.baseChange B
    let g : (Fin r → B) →ₗ[B] B ⊗[A] M := bf ∘ₗ e.symm.toLinearMap
    have hbf : Function.Surjective bf := by
      rw [LinearMap.baseChange_eq_ltensor]; exact LinearMap.lTensor_surjective B hf
    have hg : Function.Surjective g := hbf.comp e.symm.surjective
    have h1 : HasFiniteFreeResolution₂ B (LinearMap.ker g) n := hS g hg h
    have hk : LinearMap.ker g = (LinearMap.ker bf).map e.toLinearMap := by
      simp only [g, LinearMap.ker_comp]
      exact Submodule.comap_equiv_eq_map_symm e.symm (LinearMap.ker bf)
    let i : LinearMap.ker g ≃ₗ[B] B ⊗[A] LinearMap.ker f :=
      (LinearEquiv.ofEq _ _ hk).trans ((e.submoduleMap (LinearMap.ker bf)).symm.trans
        (tensorKerEquiv (B := B) f).symm)
    have h2 : HasFiniteFreeResolution₂ B (B ⊗[A] LinearMap.ker f) n := HasFiniteFreeResolution₂.of_linearEquiv i h1
    exact ⟨inferInstance, r, f, hf, finiteFreeResolution_of_tensor hS n (LinearMap.ker f) h2⟩

end ArtinAllFieldsProofs.RRegular3
