import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralProjection.MemberSpace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralProjection.IndependentSubspaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralProjection
open NumberField DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW

section tr
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} {ι : Type} [Fintype ι]

theorem inv_tr (hT : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) (f ψ : ι → RamanujanSelberg.G k N → ℂ) (hfs : ∀ τ, ArtinGalois.Aut.Sph (f τ))
    (hψ : ∀ τ, ψ τ ∈ ArtinGalois.Aut.SatakeSpan (f τ)) (hInd : IndepP fun τ => ArtinGalois.Aut.SatakeSpan (f τ)) (θ : RamanujanSelberg.G k N → ℂ)
    (hsum : ∀ x, θ x = ∑ τ, ψ τ x) (h : RamanujanSelberg.G k N) (hθ : ∀ y, θ (y * h) = θ y) (τ : ι) (y : RamanujanSelberg.G k N) :
    ψ τ (y * h) = ψ τ y := by
  have hm : ∀ τ, (fun x => ψ τ (x * h)) ∈ ArtinGalois.Aut.SatakeSpan (f τ) := fun τ => rightTranslate_mem_formSpace hT (hfs τ) (hψ τ) h
  have e := inv_of hInd ψ (fun τ x => ψ τ (x * h)) hψ hm (by
    funext x
    rw [Finset.sum_apply, Finset.sum_apply, ← hsum, ← hsum, hθ]) τ
  exact congrFun e y

theorem kFinite_component_of_kFinite_sum (hT : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) (f ψ : ι → RamanujanSelberg.G k N → ℂ) (hfs : ∀ τ, ArtinGalois.Aut.Sph (f τ))
    (hψ : ∀ τ, ψ τ ∈ ArtinGalois.Aut.SatakeSpan (f τ)) (hInd : IndepP fun τ => ArtinGalois.Aut.SatakeSpan (f τ)) (θ : RamanujanSelberg.G k N → ℂ)
    (hsum : ∀ x, θ x = ∑ τ, ψ τ x) (hK : ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.IsArchimedeanKFinite θ) (τ : ι) : ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.IsArchimedeanKFinite (ψ τ) := by
  intro w
  have eS : ∀ F : RamanujanSelberg.G k N → ℂ, {f' : RamanujanSelberg.G k N → ℂ | ∃ u : GL (Fin N) ℂ,
      (u : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ ∧ f' = fun x => F (x * ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂ w u)} =
      Set.range (fun u : {u : GL (Fin N) ℂ // (u : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ} =>
        fun x => F (x * ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂ w u.1)) := by
    intro F
    ext f'
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u.1, u.2, rfl⟩
  have hθK := hK w
  have hm : ∀ (u : GL (Fin N) ℂ) τ, (fun x => ψ τ (x * ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂ w u)) ∈ ArtinGalois.Aut.SatakeSpan (f τ) := by
    intro u τ
    have h2 := rightTranslate_mem_formSpace hT (hfs τ) (hψ τ) (ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂ w u)
    exact h2
  rw [eS] at hθK ⊢
  have e : (fun u : {u : GL (Fin N) ℂ // (u : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ} =>
      ∑ τ, fun x => ψ τ (x * ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂ w u.1)) = fun u => fun x => θ (x * ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂ w u.1) := by
    funext u x
    rw [Finset.sum_apply, hsum]
  have hθ' : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun u : {u : GL (Fin N) ℂ //
      (u : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ} =>
      ∑ τ, fun x => ψ τ (x * ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂ w u.1))) := by
    rw [e]
    exact hθK
  have H := fin_of hInd (fun (u : {u : GL (Fin N) ℂ // (u : Matrix (Fin N) (Fin N) ℂ) ∈
    Matrix.unitaryGroup (Fin N) ℂ}) τ x => ψ τ (x * ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂ w u.1)) (fun u τ => hm u.1 τ) (by
      beta_reduce
      exact hθ') τ
  beta_reduce at H
  exact H
end tr

end ArtinGaloisProofs.HeckeSpectralProjection
