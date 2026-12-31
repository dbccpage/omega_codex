import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Family
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.TwoLevels
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {𝔞 : LevelAlphabet 𝔱 S} {𝔞' : LevelAlphabet 𝔱 T}

theorem family_level (l : S ≤ T) (G : 𝔞.Generic A 𝔶 b) (G' : 𝔞'.Generic A 𝔶 b)
    (pure : (𝔱.fr n T).OrdPure (𝔞'.set n) (hecke (Cond.locus {} 𝔶 T)) (hecke ((blk D b).locus 𝔶 S))) (good : ¬ 𝔞'.Bad 𝔶 b ((blk D b).locus 𝔶 S))
    (flat : Flat (𝔱.family n b T (hecke ((blk D b).locus 𝔶 T))) ((blk D b).locus 𝔶 S)) (m) : 𝔱.family n b S (hecke ((blk D b).locus 𝔶 S)) m =
      sat (𝔱.family n b T (hecke ((blk D b).locus 𝔶 T)) m ⊔ rel₀ _ n S) (hecke ((blk D b).locus 𝔶 S)) := PurityFamilies.family_level G l G' pure good m

end ArtinAllFields.EF.RankInduction₂.Purity₃
