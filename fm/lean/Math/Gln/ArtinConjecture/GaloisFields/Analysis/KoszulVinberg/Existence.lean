import Gln.ArtinConjecture.GaloisFields.Analysis.KoszulVinberg.Defs

set_option autoImplicit false

open ArtinGalois.TFanR in
theorem ArtinGalois.TFanR.existsKoszulVinbergOfProperties_holds : ArtinGalois.TFanR.ExistsKoszulVinbergOfProperties := by
  unfold ArtinGalois.TFanR.ExistsKoszulVinbergOfProperties
  intro _ hI hC hH hD hS hA hDe hCl E _ _ _ Ω hΩ
  exact ⟨kv Ω,
    { pos := fun x hx => (hI E Ω hΩ x hx).2
      cont := hC E Ω hΩ
      hom := hH E Ω hΩ
      det := hD E Ω hΩ
      sconv := hS E Ω hΩ
      anti := hA E Ω hΩ
      decay := hDe E Ω hΩ
      closed := hCl E Ω hΩ }⟩
