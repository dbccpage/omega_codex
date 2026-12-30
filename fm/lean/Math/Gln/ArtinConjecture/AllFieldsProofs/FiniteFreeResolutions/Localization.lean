import Gln.ArtinConjecture.AllFieldsProofs.FiniteFreeResolutions.Defs
set_option autoImplicit false

namespace ArtinAllFieldsProofs.HomStack

variable {A : Type} [CommRing A] (S : Submonoid A) (Rₛ : Type) [CommRing Rₛ] [Algebra A Rₛ] [IsLocalization S Rₛ]

private noncomputable def piLoc (r : ℕ) : (Fin r → A) →ₗ[A] (Fin r → Rₛ) :=
  LinearMap.pi fun i => Algebra.linearMap A Rₛ ∘ₗ LinearMap.proj i

private instance piLoc_isLocalizedModule (r : ℕ) : IsLocalizedModule S (piLoc Rₛ r) := by
  unfold piLoc
  exact IsLocalizedModule.pi S (fun _ : Fin r => Algebra.linearMap A Rₛ)

theorem HasFiniteFreeResolution₂.of_isLocalizedModule : ∀ (n : ℕ) {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M']
    [Module A M'] [Module Rₛ M'] [IsScalarTower A Rₛ M'] (ℓ : M →ₗ[A] M') [IsLocalizedModule S ℓ],
    HasFiniteFreeResolution₂ A M n → HasFiniteFreeResolution₂ Rₛ M' n
  | 0, M, M', _, _, _, _, _, _, ℓ, _, h => by
    obtain ⟨hf, hfr⟩ := h
    have := hf; have := hfr
    refine ⟨Module.Finite.of_isLocalizedModule S ℓ, ?_⟩
    let b := Module.Free.chooseBasis A M
    have : Fintype (Module.Free.ChooseBasisIndex A M) := Fintype.ofFinite _
    let k := Fintype.card (Module.Free.ChooseBasisIndex A M)
    let e : M ≃ₗ[A] (Fin k → A) :=
      b.equivFun.trans (LinearEquiv.funCongrLeft A A (Fintype.equivFin _).symm)
    let g : M' →ₗ[Rₛ] (Fin k → Rₛ) :=
      IsLocalizedModule.mapExtendScalars S ℓ (piLoc Rₛ k) Rₛ e.toLinearMap
    let g' : (Fin k → Rₛ) →ₗ[Rₛ] M' :=
      IsLocalizedModule.mapExtendScalars S (piLoc Rₛ k) ℓ Rₛ e.symm.toLinearMap
    have h1 : Function.Injective g := by
      have := IsLocalizedModule.map_injective S ℓ (piLoc Rₛ k) e.toLinearMap e.injective
      exact this
    have h2 : Function.Surjective g := by
      have := IsLocalizedModule.map_surjective S ℓ (piLoc Rₛ k) e.toLinearMap e.surjective
      exact this
    exact Module.Free.of_equiv (LinearEquiv.ofBijective g ⟨h1, h2⟩).symm
  | n + 1, M, M', _, _, _, _, _, _, ℓ, _, h => by
    obtain ⟨hf, r, f, hs, hk⟩ := h
    have := hf
    let f' : (Fin r → Rₛ) →ₗ[Rₛ] M' := IsLocalizedModule.mapExtendScalars S (piLoc Rₛ r) ℓ Rₛ f
    have hsurj : Function.Surjective f' :=
      IsLocalizedModule.map_surjective S (piLoc Rₛ r) ℓ f hs
    refine ⟨Module.Finite.of_isLocalizedModule S ℓ, r, f', hsurj, ?_⟩
    have hker : LinearMap.ker f' = Submodule.localized' Rₛ S (piLoc Rₛ r) (LinearMap.ker f) := by
      apply Submodule.restrictScalars_injective A
      exact LinearMap.ker_localizedMap_eq_localized'_ker Rₛ S (piLoc Rₛ r) ℓ f
    have hIH := HasFiniteFreeResolution₂.of_isLocalizedModule n
      (Submodule.toLocalized' Rₛ S (piLoc Rₛ r) (LinearMap.ker f)) hk
    rw [hker]
    exact hIH

theorem HasFiniteFreeResolution₂.localization {A : Type} [CommRing A] (S : Submonoid A) {M : Type} [AddCommGroup M] [Module A M]
    {n : ℕ} (h : HasFiniteFreeResolution₂ A M n) : HasFiniteFreeResolution₂ (Localization S) (LocalizedModule S M) n :=
  HasFiniteFreeResolution₂.of_isLocalizedModule S (Localization S) n (LocalizedModule.mkLinearMap S M) h

end ArtinAllFieldsProofs.HomStack
