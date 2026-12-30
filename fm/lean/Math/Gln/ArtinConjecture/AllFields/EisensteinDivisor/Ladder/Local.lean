import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Local.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolVanishingDefs
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} [IsLocalRing R] {x : Pt O (S.Tor (n + 1)) R}

theorem GalAt.exists_isOrderRepresentation (P : Th.ComplexesTheorems) (h𝔰 : IsChainPt 𝔰) (h : GalAt Th 𝔰) (hx : Th.IsPointOfSheet x) (le : x.centre ≤ 𝔰) :
    ∃ t y, IsOrderRepresentation Th x t y := Lo.exists_isOrderRepresentation_of_galAt P h𝔰 h hx le

theorem IsOrderRepresentation.isGeneric {t y} (h : IsOrderRepresentation Th x t y) {Ω : Type} [Field Ω] (ι : R →+* Ω) (ht : ∀ j, ι (t j) ≠ 0) :
    ∃ ρ : F.G →* Mat n Ω, (∀ g, ρ g = (toMat t (y g)).map ι) ∧ IsGeneric Th x ι ρ := Lo.exists_isGeneric_of_isOrderRepresentation h ι ht

theorem PartA.carries (P : Th.ComplexesTheorems) (h : PartA Th n) (hF : F.F1) (hd : S.IsDeep) (hS : S.Large) : Th.Carries S n := Lo.carries P h hF hd hS

end ArtinAllFields.EisensteinLadder
