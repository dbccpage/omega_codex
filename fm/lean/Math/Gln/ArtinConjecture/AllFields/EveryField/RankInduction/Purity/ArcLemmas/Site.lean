import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Product
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Edge
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.SiteLemmas.Main
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.SiteLemmas.Separation
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
open CategoryTheory IsLocalRing Gal Filter Function
open Pat (OO ultraLimitHom StageIndex₂)
open Ex (OrdinaryComplexParts Unital emap)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W R B : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [CommRing B] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)}

theorem exists_site [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱) (C : Cut n) (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : MC.SimpleBase A 𝔶) (b) :
    ∀ᶠ S in high A, ∀ 𝔦 (h : C.c + b + D.N ≤ n + 1), MC.Simple (𝔱.fr C.k S) 𝔱.𝔫 (hecke ((blk D b).locus (summand 𝔶 C.c C.k) S)) → (𝔷.zetaAlphabet true S).Edge A 𝔶 b C 𝔦 →
    ∃ ν, Nonempty (Site ν C h (𝔷.zetaAlphabet true S) 𝔶 𝔦) := by
  filter_upwards [𝔷.edge_site C y y' b, ArcSiteLemmas.apart 𝔱 𝔷.𝒪 y'.1] with S ex ap 𝔦 h _ e
  obtain ⟨kz, fo, 𝔰, s, st⟩ := ex 𝔦 e
  obtain ⟨ν⟩ := NumberedRoots.nonempty_selfNumbering (𝔱.fr n S) (TowerConstituents.deep e.whole.toReady)
  obtain ⟨σ⟩ := st ν
  obtain ⟨𝔮, _, le, ap⟩ := ap C b h ν 𝔰 σ e.ours.fits s
  obtain rfl := e.eq
  exact ⟨ν, ArcSiteLemmas.nonempty_site σ s e.whole.unob e.whole.line (kz _) fo h le ap⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
