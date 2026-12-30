import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ZetaAlphabetDefs
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules
open Gal RankInduction₂ RankInduction₂.Purity₃ Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W]

def IsMass {𝔷 : ZetaOperatorFamily 𝔱} (ℓ : Bool → OpenSubgroup S.LevelClassGroup × S.LevelClassGroup → (𝔷.zetaAlphabet true S).L) : Prop := ∀ s c, (ℓ s c).1 = ((none, s), ⟨S, c.1, c.2, 0⟩)

end ArtinAllFields.EF.Rat.LinkedModules
