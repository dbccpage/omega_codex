import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralProjection.MemberSpace
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralProjection

section indep
variable {G ι U : Type*} [Fintype ι] (V : ι → Submodule ℂ (G → ℂ))

def IndepP : Prop := ∀ v : ι → G → ℂ, (∀ τ, v τ ∈ V τ) → (∑ τ, v τ) = 0 → ∀ τ, v τ = 0

theorem inv_of {V : ι → Submodule ℂ (G → ℂ)} (hI : IndepP V) (ψ ψ' : ι → G → ℂ) (h1 : ∀ τ, ψ τ ∈ V τ)
    (h2 : ∀ τ, ψ' τ ∈ V τ) (hs : ∑ τ, ψ' τ = ∑ τ, ψ τ) : ∀ τ, ψ' τ = ψ τ := by
  intro τ
  have := hI (fun τ => ψ' τ - ψ τ) (fun τ => (V τ).sub_mem (h2 τ) (h1 τ)) (by
    rw [Finset.sum_sub_distrib, hs, sub_self]) τ
  exact sub_eq_zero.1 this

theorem fin_of {V : ι → Submodule ℂ (G → ℂ)} (hI : IndepP V) (ψ : U → ι → G → ℂ) (h1 : ∀ u τ, ψ u τ ∈ V τ)
    (hθ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun u => ∑ τ, ψ u τ))) (τ : ι) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun u => ψ u τ)) := by
  set Vθ := Submodule.span ℂ (Set.range fun u => ∑ τ, ψ u τ)
  let P : Submodule ℂ (ι → G → ℂ) := Submodule.pi Set.univ V
  let Sg : (ι → G → ℂ) →ₗ[ℂ] (G → ℂ) := ∑ τ, LinearMap.proj τ
  have hSg : ∀ x, Sg x = ∑ τ, x τ := fun x => by simp [Sg]
  let M : Submodule ℂ (ι → G → ℂ) := P ⊓ Vθ.comap Sg
  let f : M →ₗ[ℂ] Vθ := (Sg.domRestrict M).codRestrict Vθ (fun x => x.2.2)
  have hf : Function.Injective f := by
    intro x y hxy
    have e : Sg x.1 = Sg y.1 := congrArg Subtype.val hxy
    rw [hSg, hSg] at e
    apply Subtype.ext
    funext τ
    have hx : ∀ τ, x.1 τ ∈ V τ := fun τ => x.2.1 τ (Set.mem_univ _)
    have hy : ∀ τ, y.1 τ ∈ V τ := fun τ => y.2.1 τ (Set.mem_univ _)
    exact inv_of hI (y.1) (x.1) hy hx e τ
  have hM : FiniteDimensional ℂ M := Module.Finite.of_injective f hf
  have hle : Submodule.span ℂ (Set.range fun u => ψ u τ) ≤ M.map (LinearMap.proj τ) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    refine ⟨fun τ' => ψ u τ', ⟨fun τ' _ => h1 u τ', ?_⟩, rfl⟩
    show Sg (fun τ' => ψ u τ') ∈ Vθ
    rw [hSg]
    exact Submodule.subset_span ⟨u, rfl⟩
  exact Submodule.finiteDimensional_of_le hle
end indep

end ArtinGaloisProofs.HeckeSpectralProjection
