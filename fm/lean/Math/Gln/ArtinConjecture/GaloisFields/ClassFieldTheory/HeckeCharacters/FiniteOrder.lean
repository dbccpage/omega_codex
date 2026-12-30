import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.FiniteOrderRepresentation
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.Defs
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.F8B_hk3
open NumberField
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open LocalCorrespondence (lf)
open ArtinGalois.Fam.F8B_hk3 (CharacterMatchesFormLocally ArtinReciprocityForward ArtinReciprocityBackward WDl WDp)

theorem belongs_of {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (χ : RamanujanSelberg.G K 1 → ℂ)
    (h : RamanujanSelberg.IsCuspForm χ) (ρ : Rep p 1) (η : Gal K →* ℂˣ) (hS : ArtinGalois.Aut.Sph χ) (hρ : DworkFamily.St.IsRep K ρ)
    (hf : ∃ m, 0 < m ∧ ∀ g ∈ Gal K, ρ g ^ m = 1)
    (hη : ∀ g (hg : g ∈ Gal K), ((η ⟨g, hg⟩ : ℂˣ) : ℂ) = ι ((ρ g).val 0 0)) (hL : CharacterMatchesFormLocally χ η)
    (hl : WDl) (hp : WDp) : ArtinGalois.Aut.Belongs ι ⟨1, one_pos, χ, h⟩ ρ := by
  refine ⟨hS, hρ, rank_one_semisimple K ρ, ?_⟩
  intro a ε r hIsL v σ i hLoc hi
  obtain ⟨hN, hv⟩ := hL a ε r hIsL v σ i hLoc hi
  have key : ∀ w g, g ∈ Gal K → RegularReciprocity.St.IsWeilGroupImage i w g → (r _ _ σ).ρ w 0 0 = ι ((ρ g).val 0 0) :=
    fun w g hg himg => by rw [hv w g hg himg, hη g hg]
  exact ⟨fun hpv => hl p ι K ρ v i _ hρ hf hi hN key hpv, fun hpv => hp p ι K ρ v i _ hρ hf hi hN key hpv⟩

end ArtinGaloisProofs.F8B_hk3

open ArtinGaloisProofs.F8B_hk3 in
theorem ArtinGalois.Fam.F8B_hk3.n_join_holds : ArtinGalois.Fam.F8B_hk3.N_join := by
  unfold ArtinGalois.Fam.F8B_hk3.N_join
  intro hF hB hl hp hLLC
  unfold ArtinGalois.Fam.ArtinReciprocityTotallyComplex
  intro B K _ _
  refine ⟨fun ρ hρ hf => ?_, fun χ h hS hE => ?_⟩
  · obtain ⟨χ, hc, hS, hE, hL⟩ := hF hLLC K (etaOf B.iC K ρ hρ) (etaOf_ker_open B.iC K ρ hρ hf)
    exact ⟨χ, hc, belongs_of B.iC K χ hc ρ _ hS hρ hf (etaOf_val B.iC K ρ hρ) hL hl hp, hE⟩
  · obtain ⟨η, hk, hm, hL⟩ := hB hLLC K χ h hS hE
    exact ⟨rhoOf B.iC η, rhoOf_fin B.iC η hm, belongs_of B.iC K χ h (rhoOf B.iC η) η hS (rhoOf_rep B.iC η hk)
      (rhoOf_fin B.iC η hm) (fun g hg => (rhoOf_val B.iC η g hg).symm) hL hl hp⟩
