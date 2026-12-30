import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.MooreSpace
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.WittLaws
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.IdempotentAlgebra
noncomputable section
open CategoryTheory
namespace ArtinAllFields.GammaSpaceModel
open Witt

variable (p : ℕ) [Fact p.Prime]

theorem nonempty_wittSphere (κ : Type) [Field κ] [CharP κ p] [PerfectRing κ p] : Nonempty (WittSphere p κ) := by
  have := ZMod.algebra κ p
  let F : SingleObj κˣ ⥤ MeanSpace p :=
    { obj _ := .ofRing p κ
      map (g : κˣ) := MeanSpace.mulLeft (g : κ)
      map_id _ := MeanSpace.hom_ext (one_mul (M := κ))
      map_comp _ _ := MeanSpace.hom_ext (mul_assoc (G := κ) _ _) }
  have a := sphericalWittLift (means F)
  obtain ⟨e⟩ := nonempty_single (F ⋙ MeanSpace.toMod p)
  obtain ⟨ε, aug, nat⟩ := exists_isAug (a.sp ⋙ ch (ZMod p)) (F ⋙ MeanSpace.toMod p) (a.iso.symm ≪≫ e)
  exact wittSphere_of_isAug a.sp (ε _) (aug _) fun g => nat (i := SingleObj.star _) (j := SingleObj.star _) g

end ArtinAllFields.GammaSpaceModel
