import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K}

def top (i : Half u) : Fin (2 * hu u) := ⟨i, by have h := i.2; simp only [hu] at h ⊢; omega⟩
def mv (i : Half u) : Fin (2 * hu u) := ⟨hu u + i, by have h := i.2; simp only [hu] at h ⊢; omega⟩

variable (t) in
def hsIdx (es : Half u × Unit ≃ cmType u.K !t) (l : Fin (2 * hu u)) : Emb p u.K :=
  if hl : (l : ℕ) < hu u then (rig u t ⟨l, hl⟩ : Emb p u.K)
  else (es (⟨l - hu u, by have h := l.2; simp only [hu] at h hl ⊢; omega⟩, ()) : Emb p u.K)

variable (t) in
def hsAt [IsLocalHom (baseCoefficientHom j)] {δ : 𝒯.G →* (𝕆 R)ˣ} (hh : ∀ g, (δ g : 𝕆 R) - 1 ∈ maximalIdeal (𝕆 R)) {Fr : Blk.Frame u.K} {D : Blk.Bd Fr}
    (H : CharacterCase.Halves D 𝒯.E 𝒯.π (CharacterCase.CharacterBoundary.unr u.K)) (es : Half u × Unit ≃ cmType u.K !t) (ι : 𝕆 R →+* C) (χ' : Chars 𝒯.G C)
    (l : Fin (2 * hu u)) : Form u.K.fixingSubgroup Unit C :=
  ∑ g ∈ (H.c (hsIdx t es l)).support, Finsupp.single (g, ()) (𝒯.E.val ι (𝒯.E.twist δ hh (𝒯.E.spec (baseCoefficientHom j) (H.c (hsIdx t es l) g))) χ')

end ArtinAllFieldsProofs.RankOneLaplace
