import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.HarmonicProjection
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix
noncomputable section
namespace ArtinGaloisProofs.CuspFormSpaceLeftInvariant
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

theorem left_invariant_of_mem_span {F : Type} [Field F] [NumberField F] {n : ℕ} (φ : RamanujanSelberg.G F n → ℂ) (ψ : RamanujanSelberg.G F n → ℂ)
    (hψ : ψ ∈ SatakeSpan φ) (γ : GL (Fin n) F) (g : RamanujanSelberg.G F n) :
    ψ (Matrix.GeneralLinearGroup.map (algebraMap F (RamanujanSelberg.Ad F)) γ * g) = ψ g := by
  induction hψ using Submodule.span_induction with
  | mem x hx => exact hx.2.1.inv γ g
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

end ArtinGaloisProofs.CuspFormSpaceLeftInvariant

namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

theorem harmInv_holds : ArtinGalois.HarmonicFormComparison.HarmInv := by
  intro B D j V _ _ ρi U φ i ω h hω γ
  apply Subtype.ext
  change RationalLeftTranslation D (V := V) i γ ω = ω
  ext X x
  simp only [RationalLeftTranslation, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compAlternatingMap_apply, LinearMap.funLeft_apply]
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero]
  have h1 := ArtinGaloisProofs.CuspFormSpaceLeftInvariant.left_invariant_of_mem_span _ _ (hω.2.1 X ℓ) γ⁻¹ x
  simpa [rationalPointsToAdelic, map_inv] using h1

theorem harmPOf_holds : ArtinGalois.HarmonicFormComparison.HarmPOf := by
  intro hSm hCl hInv hInj hIm
  unfold HarmonicCochainsAreClosedForms
  intro hP B D j wt V _ _ σ ρi hwt hext U Uw S f A hn hlev hsph hreg hsat hge d hd i hi
  refine ⟨hSm hP D j wt σ ρi hwt hext U Uw S f A hn hlev hsph hreg hsat hge i hi,
    fun ω h hω => ⟨hCl hP D j wt σ ρi hwt hext U Uw S f A hn hlev hsph hreg hsat hge d hd i hi ω h hω,
      hInv D j ρi U _ i ω h hω⟩,
    fun cl h1 h2 h3 h4 => ⟨hInj hP D j wt σ ρi hwt hext U Uw S f A hn hlev hsph hreg hsat hge d hd i hi cl h1 h2 h3 h4,
      hIm hP D j wt σ ρi hwt hext U Uw S f A hn hlev hsph hreg hsat hge d hd i hi cl h1 h2 h3 h4⟩⟩

end ArtinGalois.HarmonicFormComparison
