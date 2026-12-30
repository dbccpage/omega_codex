import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.AuslanderBuchsbaum.FiniteFreeResolution
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RRegular2

variable {R : Type} [CommRing R] [Nontrivial R]

theorem stablyFree_of_finiteFreeResolution : ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module R M],
    HasFiniteFreeResolution₃ R M n → Module.Projective R M →
    ∃ a b : ℕ, Nonempty ((M × (Fin a → R)) ≃ₗ[R] (Fin b → R))
  | 0, M, _, _, h, _ => by
    obtain ⟨_, _⟩ := HasFiniteFreeResolution₃.zero_iff.mp h
    exact ⟨0, Module.finrank R M, ⟨LinearEquiv.prodUnique ≪≫ₗ (Module.finBasis R M).equivFun⟩⟩
  | n + 1, M, _, _, h, hP => by
    obtain ⟨r, f, hf, hK⟩ := (HasFiniteFreeResolution₃.succ_iff n).mp h
    obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
    have hfs : ∀ m, f (s m) = m := fun m => LinearMap.congr_fun hs m
    let K := LinearMap.ker f
    let ρ : (Fin r → R) →ₗ[R] K :=
      LinearMap.codRestrict K (LinearMap.id - s ∘ₗ f) (fun v =>
        LinearMap.mem_ker.mpr (by simp [hfs]))
    have hρ : ∀ k : K, ρ k = k := by
      intro k
      apply Subtype.ext
      simp [ρ, LinearMap.mem_ker.mp k.2]
    have hKP : Module.Projective R K :=
      Module.Projective.of_split K.subtype ρ (LinearMap.ext fun k => hρ k)
    obtain ⟨a, b, ⟨e⟩⟩ := stablyFree_of_finiteFreeResolution n K hK hKP
    let σ : (M × K) ≃ₗ[R] (Fin r → R) := LinearEquiv.ofLinearMap
      (LinearMap.coprod s K.subtype) (LinearMap.prod f ρ)
      (by
        apply LinearMap.ext; intro v
        simp [ρ])
      (by
        apply LinearMap.ext; rintro ⟨m, k⟩
        have hk : f k = 0 := LinearMap.mem_ker.mp k.2
        ext
        · simp [hfs, hk]
        · simp [ρ, hfs, hk])
    refine ⟨b, r + a, ⟨?_⟩⟩
    exact (LinearEquiv.prodCongr (LinearEquiv.refl R M) e.symm) ≪≫ₗ
      (LinearEquiv.prodAssoc R M K (Fin a → R)).symm ≪≫ₗ
      (LinearEquiv.prodCongr σ (LinearEquiv.refl R (Fin a → R))) ≪≫ₗ
      (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin a) R R).symm ≪≫ₗ
      (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)

end ArtinAllFieldsProofs.RRegular2
