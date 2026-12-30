import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.PurePointDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Defs
namespace ArtinAllFields.EF.RankInduction₂
open Gal IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n : ℕ} {S : D.K.Lev} (𝔱 : ComplexChoices W D)

structure ComplexChoices.PureSteps (Z : Set ((𝔱.fr n S).Ops 𝔱.𝔫)) (𝔶 : Ideal (𝒰 (OO W) D.K n)) (b : ℕ) : Prop where
  diag : ∀ σ : CharacterOrdering D n, (𝔱.fr n S).OrdPure Z (hecke (Cond.locus {} 𝔶 S)) (hecke ((σ.blk b).diag.locus 𝔶 S))
  coll : ∀ (σ : CharacterOrdering D n) v (j : Fin n), (σ.blk b).IsStep v j → (𝔱.fr n S).OrdPure Z (hecke (Cond.locus {} 𝔶 S)) (hecke ((σ.blk b).coll v j 𝔶 S))

structure ComplexChoices.Reads (Z : Set ((𝔱.fr n S).Ops 𝔱.𝔫)) (𝔶 : Ideal (𝒰 (OO W) D.K n)) (b : ℕ) {R : Type} [CommRing R] [IsLocalRing R]
    (g : 𝕋 (OO W) D.K n →+* R) (e : (𝔱.fr n S).Ops 𝔱.𝔫 →₀ R) (val : (𝔱.fr n S).Ops 𝔱.𝔫 → R) : Prop where
  mem : ∀ m, ∀ r ∈ 𝔱.family n b S (hecke ((blk D b).locus 𝔶 S)) m, g (uT _ _ n).w ^ m ∣ g r
  poly : ∀ T ∈ e.support, T ∈ (𝔱.fr n S).polys Z
  on_ : (𝔱.fr n S).CutsOutRankOneEigenmodule (𝔱.crit n b S) g e val
  theta : ∀ T ∈ (𝔱.fr n S).polys Z, ∀ α β, (𝔱.fr n S).Th (hecke ((blk D b).locus 𝔶 S)) T α β → g β * val T - g α ∈ maximalIdeal R

def ComplexChoices.Exchange {k : ℕ} (Z : Set ((𝔱.fr (k + k + 1) S).Ops 𝔱.𝔫)) (𝔶 : Ideal (𝒰 (OO W) D.K (k + k + 1))) (b : ℕ) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R) (g : 𝕋 (OO W) D.K (k + k + 1) →+* R) (e val val' : _),
    (maximalIdeal R).comap g = hecke ((split D b k).locus 𝔶 S) ∧ Irreducible (g (uT _ _ _).w) ∧ 𝔱.Reads Z 𝔶 b g e val ∧
      𝔱.Reads Z 𝔶 (k + 1 + b) (g.comp (swapParameters _ D _).toRingHom) e val' ∧ ∀ T, (𝔱.fr _ S).IsConst T → val T = val' T

end ArtinAllFields.EF.RankInduction₂
