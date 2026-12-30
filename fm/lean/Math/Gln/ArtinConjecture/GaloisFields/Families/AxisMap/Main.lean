import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.AxisMap.FamilyMap
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
open ArtinGalois.Fam ArtinGaloisProofs.CharFieldExtFamilyAxis in
theorem ArtinGalois.Fam.baseChange_family_maps_to_axis_holds : ArtinGalois.Fam.SecondAxisImplication := by
  unfold ArtinGalois.Fam.SecondAxisImplication
  intro _ hup hins hO aS _ hF hRec h0 h8 hdesc hform
  intro B D A c hok hS hv K2 _ h φ2 hkw h2
  have hK : ∀ g ∈ DworkFamily.St.Gal K2, g ∈ DworkFamily.St.Gal D.K := fun g hg => ((hkw g).1 hg).1
  obtain ⟨j0, hj0, -⟩ := (h0 B D A).1
  refine ⟨?_, fun 𝔊 𝓕 j hj => main A c h j hj hS hv hK hO aS h0 hdesc hform hok hkw hins hup hF hRec h2 𝔊 𝓕⟩
  obtain ⟨χ, hμ, hδ, -, -⟩ := exists_chi A c h j0 aS 1 IsOfFinOrder.one
  have hμ' : χ.μ = 1 := by rw [hμ]; rfl
  exact ⟨χ, ⟨hμ', hδ⟩, anchor_one A c h j0 hj0 hS hv hK hO aS h0 hdesc hform hok hkw h8 h2 χ hμ' hδ,
    ordinaryOccurs_trivial_character A c h j0 hj0 hS hv hK hO aS h0 hdesc hform hok hkw h2 χ hμ' hδ⟩

end
