import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinCharacters.LocalCompatibility
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ClassFieldTheoryCharacters
set_option linter.unusedSectionVars false
variable {F : DworkFamily.St.Fld} [NumberField F]

theorem part1 (hL2 : ArtinGalois.LocalGlobalInputs.Lent2) (hLent : ArtinGalois.AutomorphicParameterComparison.Lent) (ρ : DworkFamily.St.AbsGaloisRat → GL (Fin 1) ℂ)
    (hρ : ArtinGalois.Aut.ArtinRep F ρ) : ∃ f : RamanujanSelberg.Form F, f.n = 1 ∧ ArtinGalois.Aut.Sph f.φ ∧ ArtinGalois.Par.IsArtinParameterOf F ρ f := by
  obtain ⟨η, ha, hu⟩ := eta_ex hρ
  obtain ⟨a0, ε0, r0, hL0⟩ := hLent.fn.1.1.2.2.1
  obtain ⟨ρ0, hk0⟩ := (hL2.liftC a0 ε0 r0 hL0 F F (RingEquiv.refl F) 1).2 one_pos η.cusp
  obtain ⟨hcf, hs0, φ0, hφV, hφ0, hsat0⟩ := (hLent.ck.1.2.1 F).1 1 ρ0 hk0.cusp (hk0.uni.2 hu)
  refine ⟨⟨1, one_pos, φ0, hcf φ0 hφV hφ0⟩, rfl, hs0.mono fun v ⟨a, h⟩ => ⟨a, hsat0 v a h⟩, ?_⟩
  intro a ε r hL
  obtain ⟨ρX, hk⟩ := (hL2.liftC a ε r hL F F (RingEquiv.refl F) 1).2 one_pos η.cusp
  have tr : ∀ v b, ρX.HasSatakeParameters v b ↔ ρ0.HasSatakeParameters v b := fun v b => (hk.sat v b).trans (hk0.sat v b).symm
  obtain ⟨A, hA, h, ψ, hr, hx⟩ := core hLent hL hρ ha ρX hk (hs0.mono fun v ⟨b, hb⟩ => ⟨b, (tr v b).2 hb⟩)
  exact ⟨A, hA, h, ρX, ψ, ⟨hk.cusp, hk.uni.2 hu, hs0.mono fun v ⟨b, hb⟩ => ⟨b, hsat0 v b hb, (tr v b).2 hb⟩⟩, hr, hx⟩

end ArtinGaloisProofs.ClassFieldTheoryCharacters
