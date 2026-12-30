import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.Defs
namespace ArtinAllFields.EF.Rat.LinkedModules
open Gal RankInduction₂ RankInduction₂.Purity₃ IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}

def LinkedAt (𝔞 : LevelAlphabet 𝔱 S) (𝔶 : Ideal (𝒰 (OO W) D.K n)) (b : ℕ) (M : GeometricPointModule (𝒰 (OO W) D.K n) 𝔞.L) : Prop := IsModuleOnLocus 𝔞 b M ((blk D b).locus 𝔶 S) ∧
  ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (g : 𝕋 (OO W) D.K n →+* R) (val : _), (maximalIdeal R).comap g = hecke ((blk D b).locus 𝔶 S) ∧
    IsNilpotent (g (uT _ _ n).w) ∧ IsComp 𝔱 n b S (𝔞.set n) g val ∧
    ∀ f : Pol (𝕋 (OO W) D.K n) 𝔞.L, (∀ x y, ((x * f * y).coeff.sum fun w a => g a * val (FreeMonoid.lift (𝔞.op n) w)) = 0) → f ∈ (down 𝔞 M).ker

end ArtinAllFields.EF.Rat.LinkedModules
