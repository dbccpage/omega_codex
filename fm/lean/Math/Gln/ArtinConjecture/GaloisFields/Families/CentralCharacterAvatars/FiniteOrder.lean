import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacterAvatars.Uniqueness
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.AvatarFiniteOrder
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open ArtinGalois.Fam

theorem main [CanP] (hI : AutomorphicInputs) (aS : WeightRingProperties) : AllF fun B D _ _ _ 𝓕 =>
    ∀ χ x Fs (ρ : ℕ → Rep B.p 1), 𝓕.Appr χ x Fs → (∀ᶠ n in NatHyperfilter₂, IsCentralCharacterAvatar B (Fs n) (ρ n)) →
      ∀ᶠ n in NatHyperfilter₂, ∃ m : ℕ, 0 < m ∧ ∀ g ∈ Gal D.K, ρ n g ^ m = 1 := by
  intro B D c 𝔊 φ0 𝓕 χ x Fs ρ hA hρ
  obtain ⟨⟨-, hμ, -⟩, ⟨g, hg, -⟩, -⟩ := id hA
  filter_upwards [hg, hρ] with n hn hρn
  obtain ⟨ρ', hρ', m, hm, hfin⟩ := ex_fin hI aS c hμ hn.1
  have hCu : IsAlmostSphericalCuspForm (Fs n) := ⟨hn.1.1, ArtinGaloisProofs.F8F_rec.sph_of_form hn.1⟩
  exact ⟨m, hm, fun a ha => by rw [cen_uniq hI hCu hρn hρ' ha]; exact hfin a ha⟩

end ArtinGaloisProofs.AvatarFiniteOrder

theorem ArtinGalois.Fam.AvatarFiniteOrderLimit.pAv_holds : ArtinGalois.Fam.AvatarFiniteOrderLimit.PAv := by
  unfold ArtinGalois.Fam.AvatarFiniteOrderLimit.PAv
  intro _ _ hI _ aS _
  exact ArtinGaloisProofs.AvatarFiniteOrder.main hI aS
