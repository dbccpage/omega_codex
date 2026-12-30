import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OpenImage.TotallyRealComposite
set_option autoImplicit false
open ArtinGaloisProofs.F10_two
theorem ArtinGalois.Fam.openImage_totallyReal_composite_holds : ArtinGalois.Fam.AxisGaloisImageImplication := by
  intro _ hO h10 B D A Ω hΩ
  refine ⟨open_img A h10 hΩ, fun c n hn Q hQ hp hm => ⟨fun m hm0 => inf_order A hO h10 hΩ c n hn Q hQ hp hm m hm0, fun m hm0 => ?_⟩⟩
  obtain ⟨g, hg, hgQ⟩ := inf_order A hO h10 hΩ c n hn Q hQ hp hm m hm0
  refine ⟨g, (mem_sup.1 hg).1, fun k => ?_, hgQ⟩
  exact gal_anti ((hΩ.2.2.2.2 k).trans (sup_le_sup_right le_sup_left Ω)) hg
