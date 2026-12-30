import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Agreement.Masses
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Agreement.Eisenstein
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} {V : F.Lev} {θ Ξ : S.BoundedMeasures 𝔰}
  {γ : 𝔾 p → ℤ_[p]} {j : ℕ} {f : 𝔾 p → ℤ} {x : Pt O (S.Tor (n + 1)) R}
variable [IsLocalRing R] [IsNoetherianRing R] (P : Th.ComplexesTheorems) (P₂ : Th.BaseChangeTheorems)
include P P₂

theorem agree_eis (hA : PartA Th (n + 1)) (ih : Th.IsGalois S n) {x : Pt O (S.Tor (n + 2)) R} {θ Ξ : S.BoundedMeasures x.centre}
    (hθ : Th.IsKatz θ) (hΞ : IsSelmer Th Ξ) (hx : Th.IsPointOfSheet x) {d} (hd : (S.GlobalCharacterIdeal O (Fin.last _)).map x ≤ .span {d}) :
    AgreeMod S θ Ξ x d := EisensteinDivisorAgreement.main P P₂ hA ih hθ hΞ hx hd

theorem MassesSupportedOnKernel.agree (hA : PartA Th n) {θ Ξ : S.BoundedMeasures x.centre} (hθ : Th.IsKatz θ) (hΞ : IsSelmer Th Ξ) (hx : Th.IsPointOfSheet x)
    (gen : Minimal S.IsSeedPt x.centre) {Z : F.Prime → Finset F.G}
    (hZ : ∀ v, Wild v → (Z v).card ≤ v.place.locDeg F.G ∧ ∀ g ∈ Z v, g ∈ Dec v) {d} (h : MassesSupportedOnKernel Z θ Ξ x d) :
    AgreeMod S θ Ξ x d := FiniteSetAgreement.main P hA hθ hΞ hx gen hZ h

end ArtinAllFields.EisensteinLadder
