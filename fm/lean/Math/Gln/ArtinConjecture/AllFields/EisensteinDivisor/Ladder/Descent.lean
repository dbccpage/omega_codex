import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.DescentStep
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))}

theorem spreads_galAt (P : Th.ComplexesTheorems) (P₂ : Th.BaseChangeTheorems) (n : ℕ) : Spreads (n := n) fun _ 𝔰 => GalAt Th 𝔰 :=
  ⟨Desc.near P, fun _ => Desc.level P P₂.levels, fun _ _ => Desc.step P P₂⟩

end ArtinAllFields.EisensteinLadder
