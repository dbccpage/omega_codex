import Gln.ArtinConjecture.AllFieldsProofs.RankOne.JetLaplaceSum.LaplaceSumNaturality
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.JetLaplaceHolomorphic
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
open ArtinAllFieldsProofs.RankOneLaplace
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}

section
variable {ι : 𝕆 R →+* C} (pt : IsPoint ι) {m : Emb p u.K → ℤ}

variable (t m) in
def evH : Iwasawa (𝕆 R) 𝒯.G →+* 𝒯.hol t C m C :=
  (RingHom.pi fun χ : Chars 𝒯.G C => ev pt χ).codRestrict (𝒯.hol t C m C) fun a => Torus.holOn_ev pt a

variable (t m) in
def atH (χ' : Chars 𝒯.G C) : 𝒯.hol t C m C →+* C :=
  (Pi.evalRingHom (fun _ : Chars 𝒯.G C => (C : Type)) χ').comp (𝒯.hol t C m C).val.toRingHom

theorem atHyperplane_comp_evalHyperplane (χ' : Chars 𝒯.G C) : (atH t m χ').comp (evH t pt m) = ev pt χ' := RingHom.ext fun _ => rfl

theorem tay_eq (γ : Path 𝒯 t C m) : γ.tay pt = (γ.jetHom C).toRingHom.comp (evH t pt m) := RingHom.ext fun _ => rfl
end
end ArtinAllFieldsProofs.JetLaplaceHolomorphic
