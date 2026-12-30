import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.CohomologyCoordinates.PropertiesAtCentre
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.CohomologyCoordinates.Assembly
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

theorem exists_coord {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {c : Half u × Unit → _} {β} (ex : IsExact t (baseCoefficientHom j) M δ k c β) {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι)
    {m : Emb p u.K → ℤ} (hi : High t m ![k]) (γ : Path 𝒯 t C m) :
    ∃ fs, IsCoord u (.ofChar χ) (ev pt.point γ.χ) fs :=
  ArtinAllFieldsProofs.CohomologyCoordinates.coord_of pt.point γ.χ ArtinAllFieldsProofs.CohomologyCoordinates.p_mem' (ArtinAllFieldsProofs.CohomologyCoordinates.cont_twist h) (ArtinAllFieldsProofs.CohomologyCoordinates.ne_one h wt pt hi γ)
    (ArtinAllFieldsProofs.CohomologyCoordinates.det_ne_zero h wt pt hi γ)
end ArtinAllFieldsProofs.RankOneLaplace
