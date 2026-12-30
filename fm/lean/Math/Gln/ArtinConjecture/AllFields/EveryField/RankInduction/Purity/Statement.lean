import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ZetaAlphabetDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaDeformationDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ValueDefs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} (𝔜 : Chain (OO W) A)

structure Input [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱) : Prop where
  sheet : ∀ a n, ∀ᶠ S in high A, ∀ (𝔣 : Frame W n S) 𝔫, MC.Simple 𝔣 𝔫 (hecke (Cond.locus {} (𝔜.pt a n) S))
  block : ∀ a n b, IsSeg D a n b → ∀ᶠ S in high A, MC.Simple (𝔱.fr n S) 𝔱.𝔫 (hecke ((blk D b).locus (𝔜.pt a n) S))
  m0 : ∀ a, D.N ∣ a → ∃ᶠ S in high A, ∃ 𝔭, Nice ((blk D 0).locus (𝔜.pt a (2 * D.b)) S) 𝔭 (𝔜.pt a _) ∧ (p : 𝒰 (OO W) D.K _) ∉ 𝔭 ∧
    𝔱.NotBad _ 0 S (𝔷.free _ S) (𝔜.pt a _) 𝔭

structure LevelAlphabet.IsPurePoint (𝔞 : LevelAlphabet 𝔱 S) (𝔶 : Ideal (𝒰 (OO W) D.K n)) (b : ℕ) (𝔭 : Ideal (𝒰 (OO W) D.K n)) : Prop where
  inner : Inner ((blk D b).locus 𝔶 S) 𝔭 𝔶
  alone : 𝔞.Alone 𝔶 b 𝔭
  good : ¬ 𝔞.Bad 𝔶 b 𝔭

structure Output (𝔞 : ∀ S, LevelAlphabet 𝔱 S) : Prop where
  generic : ∀ {a n b}, IsSeg D a n b → ∀ᶠ S in high A, (𝔞 S).Generic A (𝔜.pt a n) b
  alone : ∀ {a n b S 𝔣}, D.IsLevel A.set S → Foot b (𝔜.pt a n) S 𝔣 → ∀ᶠ T in high A, InCodimOne ((blk D b).locus (𝔜.pt a n) T) 𝔣 fun 𝔮 =>
    (p : 𝒰 (OO W) D.K n) ∉ 𝔮 → (∀ j, (uS _ _ n).t j ∉ 𝔮) → ¬ (𝔞 T).Bad (𝔜.pt a n) b 𝔮 → (𝔞 T).IsPurePoint (𝔜.pt a n) b 𝔮
  good : ∀ {a n b S 𝔣}, b + 2 * D.b ≤ n → D.IsLevel A.set S → Foot b (𝔜.pt a n) S 𝔣 → ∀ᶠ T in high A, ∀ 𝔷, Btw ((zer D b (outside D b)).all _ n T) 𝔷 𝔣 →
    (p : 𝒰 (OO W) D.K n) ∉ 𝔷 → ¬ (𝔞 T).Bad (𝔜.pt (a + b) _) 0 (summand 𝔷 b (2 * D.b)) →
    InCodimOne ((blk D b).locus (𝔜.pt a n) T) 𝔷 fun 𝔮 => ¬ (𝔞 T).Bad (𝔜.pt a n) b 𝔮
  notBad : ∀ {a n b j}, IsSeg D a n b → j ∈ outside D b → ∀ᶠ S in high A, 𝔱.NotBad n b S ((𝔞 S).set n) (𝔜.pt a n) ((split D b j).locus (𝔜.pt a n) S)
  edge : ∀ {a n b} (C : Cut n), IsSeg D a n (C.c + b) → IsSeg D (a + C.c) C.k b → ∀ᶠ S in high A,
    (𝔞 S).Edge A (𝔜.pt a n) b C ((edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt a n) S)
  level : ∀ {a n b}, IsSeg D a n b → ∀ᶠ S in high A, ∀ T, D.IsLevel A.set T → T.Large → S ≤ T → Flat (𝔱.families 𝔜 a n b T) ((blk D b).locus (𝔜.pt a n) S) ∧
    ∀ m, 𝔱.families 𝔜 a n b S m = sat (𝔱.families 𝔜 a n b T m ⊔ rel₀ _ n S) (𝔱.families 𝔜 a n b S 1)
  glue : ∀ {a n b} (C : Cut n), IsSeg D a n (C.c + b) → IsSeg D (a + C.c) C.k b → ∀ᶠ S in high A,
    ∃ β : Branch (𝔱.families 𝔜 a n (C.c + b) S) ((blk D (C.c + b)).locus (𝔜.pt a n) S) ((edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt a n) S),
      β.Meets C fun m => C.prod (𝔱.families 𝔜 (a + C.c) C.k b S m) (hecke (Cond.locus {} (𝔜.pt (a + C.c') C.k') S))
  pure : ∀ {a k b}, IsSeg D a k b → ∀ b' ∈ [b, k + 1 + b], ∀ᶠ S in high A,
    InCodimOne ((blk D b').locus (𝔜.pt a (k + k + 1)) S) ((tied₀ D b k).locus (𝔜.pt a _) S)
        (fun 𝔮 => (∀ j, (uS _ _ _).t j ∉ 𝔮) → Flat (𝔱.families 𝔜 a _ b' S) 𝔮) ∧
      Flat (𝔱.families 𝔜 a _ b' S) ((split D b' k).locus (𝔜.pt a (k + k + 1)) S)

end ArtinAllFields.EF.RankInduction₂.Purity₃
