import Gln.ArtinConjecture.GaloisFields.Families.UnramifiedDescent.BaseChangeChain
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.all false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.CyclicDescentUnramified
open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine)
open LocalCorrespondence (lf)

theorem unr_anchor [CanP] (hUp : Up) (hAF : FamilyThroughAnchorTheorems) (h101 : FamilyAxisTheorem) {B : Base} {D' : Datum B} {c : Coef B}
    {A' : F0 D'} {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ} (𝓕' : FamilyThroughAnchor 𝔊' φ0') (hs' : Seed A' c φ0')
    {χ' : Arith D'} {x' : 𝓕'.TT →+* Ql B.p} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ} (hanc : Anchor χ' φ')
    (happ : 𝓕'.Appr χ' x' fun _ => φ') (w' : RamanujanSelberg.Pl D'.K) (hw : ¬ D'.LiesAbovePlaceSet₂ D'.P w') : UnrAt w' φ' := by
  have hold := hanc.2.1
  by_cases hS : D'.LiesAbovePlaceSet₂ (↑D'.S0) w'
  · obtain ⟨v, hv, hov⟩ := hS
    have hin : D'.LiesAbovePlaceSet₂ (↑D'.S0 \ D'.P) w' := ⟨v, ⟨hv, fun hvP => hw ⟨v, hvP, hov⟩⟩, hov⟩
    obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D' c 𝔊' hs'.1 𝓕'.can
    have hF := ((hAF B D' c H C 𝓕'.can h0).2 φ0' 𝓕').1
    obtain ⟨-, -, -, -, x0, -, -, -, -, hd⟩ := hF
    have sph : ArtinGalois.Aut.Sph φ' := ArtinGaloisProofs.F8F_rec.sph_of_form hold.1
    have hev := hd χ' (x'.comp (algebraMap 𝓕'.A 𝓕'.TT)) (fun _ => φ') ⟨happ.1.1, happ.1.2.1, happ.1.2.2⟩
      ⟨happ.2.1, happ.2.2.mono fun n hn => ⟨sph, hn⟩⟩
    obtain ⟨n, -, hn, -⟩ := hev.exists
    exact ((hn w' hin).2 ((h101 B D' A' c φ0' hs').1.2 w'))
  · have hu := hold.1.2.2.2.1 w' (by
      rintro ⟨v, hv, hov⟩
      rcases hv with hv | hv
      · exact hS ⟨v, hv, hov⟩
      · simp [Datum.AuxiliaryPlaceSet₂] at hv)
    obtain ⟨-, ψ, hψ, hψ0, a, ha⟩ := hu
    exact ⟨a, ψ, hψ, hψ0, ha⟩

end ArtinGaloisProofs.CyclicDescentUnramified
