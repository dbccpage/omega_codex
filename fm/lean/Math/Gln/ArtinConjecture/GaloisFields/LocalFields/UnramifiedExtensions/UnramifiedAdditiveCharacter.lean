import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.InducingCharacter
import Gln.ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.ConductorShift
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.UnramifiedAdditiveCharacter₂
open LocalCorrespondence ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.DeepPlaceData

theorem exists_unr (hS : LocalCorrespondence.LocalDataNonempty) (x : LocalCorrespondence.LF) : ∃ D : LocalCorrespondence.Ms x, PsiUnr D.ψ := by
  obtain ⟨D₀⟩ := (hS.1 x).1
  obtain ⟨c, hc⟩ := unr_shift D₀.ψ D₀.cont D₀.ne
  obtain ⟨D, hD⟩ := (hS.1 x).2.1 (AddChar.mulShift D₀.ψ c.val) (shift_cont D₀.ψ D₀.cont c.val) (unr_ne hc)
  refine ⟨D, ?_⟩
  rw [hD]
  exact hc

end ArtinGaloisProofs.UnramifiedAdditiveCharacter₂

theorem ArtinGalois.EllipticWhittakerLocal.e3PsiEx_holds : ArtinGalois.EllipticWhittakerLocal.E3PsiEx := by
  unfold ArtinGalois.EllipticWhittakerLocal.E3PsiEx ArtinGalois.EllipticWhittakerLocal.PsiUnrExSt
  exact ArtinGaloisProofs.UnramifiedAdditiveCharacter₂.exists_unr
