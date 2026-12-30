import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.JetLaplaceSum.Main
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

theorem jet_xi_eq_laplaceSum (x : MatRep F.G Unit R) (r : Retr 𝒯 X T) {ι : 𝕆 R →+* C} (pt : IsPoint ι) {m : Emb p u.K → ℤ} (γ : Path 𝒯 t C m)
    (fs : Fin (2 * hu u) → Form u.K.fixingSubgroup Unit (Iwasawa (𝕆 R) 𝒯.G)) {e : Chars 𝒯.G C → cmType u.K t × Unit → u.K.fixingSubgroup → Unit → C}
    (hol : ∀ a g i, HolOn (𝒯.hyp t C m) (e · a g i)) :
    γ.jet (xiU t j x r pt fs e) = lap t j x r (γ.tay pt) (fun i => (fs i).map (γ.tay pt))
      (Matrix.of fun i a => γ.jet fun χ' => ((fs i).map (ev pt χ')).val (e χ' (rig u t a, ()))) :=
  ArtinAllFieldsProofs.JetLaplaceHolomorphic.jet_xi_eq_laplaceSum_jets x r pt γ fs hol
end ArtinAllFieldsProofs.RankOneLaplace
