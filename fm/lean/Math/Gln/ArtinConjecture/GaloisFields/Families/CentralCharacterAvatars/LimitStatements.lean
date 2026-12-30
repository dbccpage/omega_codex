import Gln.ArtinConjecture.GaloisFields.Statements.Families.CentralCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.F8c_lim
open ArtinGalois.Fam ArtinGalois.Fam.F8_cen
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)

def AvatarsBoundedOrder : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → Frob → AllF fun B D _ _ _ 𝓕 =>
  ∀ χ x Fs (ρ : ℕ → Rep B.p 1), 𝓕.Appr χ x Fs → (∀ᶠ n in NatHyperfilter₂, IsCentralCharacterAvatar B (Fs n) (ρ n)) →
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ n in NatHyperfilter₂, ∀ g ∈ Gal D.K, ρ n g ^ M = 1

def AvatarsRamificationBound : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → Frob → AllF fun B D _ _ _ 𝓕 =>
  ∀ χ x Fs (ρ : ℕ → Rep B.p 1), 𝓕.Appr χ x Fs → (∀ᶠ n in NatHyperfilter₂, IsCentralCharacterAvatar B (Fs n) (ρ n)) →
    (∀ᶠ n in NatHyperfilter₂, ∀ v : ArtinSoluble.QPlace, (∀ s ∈ D.S0, ¬ Lies v.ideal s) → (∀ i, ¬ Lies v.ideal (D.q i n)) →
      ∀ g ∈ v.I, g ∈ Gal D.K → ρ n g = 1) ∧
    ∃ b : ℕ, ∀ᶠ n in NatHyperfilter₂, ∃ T : Finset ℕ, T.card ≤ b ∧ ∀ v : ArtinSoluble.QPlace, v.char ∉ T →
      ∀ g ∈ v.I, g ∈ Gal D.K ∧ ρ n g = 1

def AvatarsCongruentOne : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → Frob → AllF fun B D _ _ _ 𝓕 =>
  ∀ χ x Fs (ρ : ℕ → Rep B.p 1), 𝓕.Appr χ x Fs → (∀ᶠ n in NatHyperfilter₂, IsCentralCharacterAvatar B (Fs n) (ρ n)) →
    ∃ N : Subgroup AbsGaloisRat, N.Normal ∧ IsOpen (N : Set AbsGaloisRat) ∧ N ≤ Gal D.K ∧
      ∀ᶠ n in NatHyperfilter₂, ∀ g ∈ N, ‖(ρ n g).val 0 0 - 1‖ < 1

def N_join : Prop := AvatarsBoundedOrder → AvatarsRamificationBound → AvatarsCongruentOne → ArtinGalois.Fam.F8_cen.N_Lim
end ArtinGalois.Fam.F8c_lim
