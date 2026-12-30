import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacterAvatars.LimitStatements
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacterAvatars.TrivialOnInertia
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.InducedEulerFactor
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.AvatarRamification
open Filter NumberField IsDedekindDomain
open ArtinGalois.Fam ArtinGalois.Fam.F8_cen
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine Rep)
open ArtinSoluble.Main.LayerFamilies (pl)

theorem char_eq_of_place_eq {k : Fld} [NumberField k] {u v : ArtinSoluble.QPlace} (h : pl k u = pl k v) : u.char = v.char :=
  ArtinSoluble.QPlace.char_eq_of_mem v.char_prime (ArtinSoluble.Main.LayerFamilies.natCast_mem_place_iff.1 (h ▸ ArtinSoluble.Main.LayerFamilies.natCast_mem_place_iff.2 v.char_mem))

end ArtinGaloisProofs.AvatarRamification

open Filter NumberField IsDedekindDomain ArtinGalois.Fam ArtinGalois.Fam.F8_cen in
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine Rep) in
open ArtinSoluble.Main.LayerFamilies (pl) in
open scoped Classical in
theorem ArtinGalois.Fam.F8c_lim.pRam_holds : ArtinGalois.Fam.F8c_lim.AvatarsRamificationBound := by
  intro _ _ hI _ _ _ _ B D c 𝔊 φ0 𝓕 χ x Fs ρ hA hρ
  obtain ⟨-, ⟨f, hf, -⟩, -⟩ := hA
  have key : ∀ᶠ n in NatHyperfilter₂, ∀ v : ArtinSoluble.QPlace, pl D.F v ∉ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n : Set (RamanujanSelberg.Pl D.F)) →
      ∀ g ∈ v.I, g ∈ Gal D.K → ρ n g = 1 := by
    filter_upwards [hf, hρ] with n hn hr v hv g hg hgK
    obtain ⟨⟨hcu, -, -, hunr, -⟩, -⟩ := hn
    have hin : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (pl D.K v) := fun h => hv (ArtinSoluble.Main.LayerFamilies.in_place_iff_place_mem.1 h)
    refine ArtinGaloisProofs.AvatarRamification.centralCharacterAvatar_eq_one_on_inertia hI hcu hr (fun hp => hv (Or.inl (D.hS0 _ ?_))) (hunr _ hin) v.isMaximal rfl g ⟨hg, hgK⟩
    exact ArtinSoluble.Main.LayerFamilies.natCast_mem_place_iff.2 (ArtinSoluble.Main.LayerFamilies.natCast_mem_place_iff.1 hp)
  refine ⟨?_, ?_⟩
  · filter_upwards [key] with n hn v h1 h2 g hg hgK
    refine hn v (fun hv => ?_) g hg hgK
    rcases hv with hv | hv
    · exact h1 _ hv ⟨v.isMaximal, rfl⟩
    · rw [Datum.AuxiliaryPlaceSet₂] at hv
      split_ifs at hv
      · exact hv
      · obtain ⟨i, hi⟩ := hv
        exact h2 i ⟨v.isMaximal, congrArg HeightOneSpectrum.asIdeal hi.symm⟩
  obtain ⟨t, ht, htI⟩ := Filter.mem_comap.1
    (ArtinSoluble.Main.LayerFamilies.eventually_unr ((ArtinSoluble.FrobeniusInertiaGalois₂.isOpen_Gal D.K).mem_nhds (Gal D.K).one_mem))
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.1 ht
  choose sec hsec using fun u : RamanujanSelberg.Pl D.F => ArtinSoluble.Main.LayerFamilies.place_surjective₃ (k := D.F) u
  let ch : RamanujanSelberg.Pl D.F → ℕ := fun u => (sec u).char
  refine ⟨N + (D.S0.card + D.r), ?_⟩
  filter_upwards [key] with n hn
  refine ⟨Finset.range N ∪ (D.S0.image ch ∪ Finset.univ.image fun i => ch (D.q i n)), ?_, fun v hv g hg => ?_⟩
  · refine (Finset.card_union_le _ _).trans (add_le_add (Finset.card_range N).le ?_)
    refine (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le ?_)
    exact Finset.card_image_le.trans (Finset.card_univ.trans (Fintype.card_fin _)).le
  simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and, not_or,
    not_exists, not_lt] at hv
  have hgK : g ∈ Gal D.K := htI (show v ∈ ArtinSoluble.QPlace.char ⁻¹' t from hN _ hv.1) g hg
  refine ⟨hgK, hn v (fun h => ?_) g hg hgK⟩
  have hc : ch (pl D.F v) = v.char := ArtinGaloisProofs.AvatarRamification.char_eq_of_place_eq (hsec _)
  rcases h with h | h
  · exact hv.2.1 _ ⟨h, hc⟩
  · rw [Datum.AuxiliaryPlaceSet₂] at h
    split_ifs at h
    · exact h
    · obtain ⟨i, hi⟩ := h
      exact hv.2.2 i (by simp only at hi; rw [hi, hc])
