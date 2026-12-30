import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.WeakLinkExistence
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open ArtinSoluble Gal RankInduction₂
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {𝔶 𝔷 : Ideal (𝒰 O D.K n)} {S : D.K.Lev}

theorem exists_seed (y : IsBase A 𝔶) (hS : D.IsLevel A.set S) (h : RankInduction₂.Nice (Cond.all O n { zero := .univ, modp := True } S) 𝔷 𝔶) :
    ∀ᶠ T in high A, ∃ 𝔰 ≤ 𝔷, 𝔰.comap (toLoc O D.K n) = 𝔷.comap (toLoc O D.K n) ∧ ChainAt T T.IsLink 𝔰 := 
  let ⟨𝔰, le, e, H⟩ := RegularPoints.exists_chain y hS h; H.mono fun _ c => ⟨𝔰, le, e, c⟩

theorem exists_good (y : IsBase A 𝔶) (hS : D.IsLevel A.set S) [𝔷.IsPrime] (ge : sols O n S ≤ 𝔷) (le : 𝔷 ≤ 𝔶) {v j}
    (h : IsCross ((uS O D.K n).toLoc.map (Ideal.Quotient.mk 𝔷)) v j) :
    ∃ 𝔰 ≤ 𝔷, 𝔰.comap (toLoc O D.K n) = 𝔷.comap (toLoc O D.K n) ∧ ∀ᶠ T in high A, ChainAt T (WeakLink T) 𝔰 := RegularPoints.exists_good y hS ge le h

end ArtinAllFields.EF.Sh.AutomorphicLocus
