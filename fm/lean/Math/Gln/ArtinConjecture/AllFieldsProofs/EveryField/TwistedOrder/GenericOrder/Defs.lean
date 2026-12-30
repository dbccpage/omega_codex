import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.ProductTorus.Existence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An
variable [Algebra (Z2 p) R] [IsDomain R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G ν R} {ι : 𝕆 R →+* C}


def spreadGood {𝒯₂ : An.Torus u.K} {T' : F.Lev} {m' : Emb p u.K → ℤ} (k : ℕ) (γ' : Path 𝒯 t C m')
    (q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)) (f' : Chars 𝒯₂.G C → C) :
    Set (CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T') :=
  {r | ¬ PowerSeries.X ^ (k + 1) ∣ γ'.jet fun χ => f' (χ.comp (q r))}

end ArtinAllFieldsProofs.RetractionTameTwist
