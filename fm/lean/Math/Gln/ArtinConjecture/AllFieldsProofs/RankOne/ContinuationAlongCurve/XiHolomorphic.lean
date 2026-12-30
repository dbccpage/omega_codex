import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.HolomorphicFunctions.PolynomialExpressions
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

theorem holomorphicOn_xi (x : MatRep F.G Unit R) (r : Retr 𝒯 X T) {ι : 𝕆 R →+* C} (hι : IsPoint ι) {m : Emb p u.K → ℤ}
    (fs : Fin (2 * hu u) → Form u.K.fixingSubgroup Unit (Iwasawa (𝕆 R) 𝒯.G)) {e : Chars 𝒯.G C → cmType u.K t × Unit → u.K.fixingSubgroup → Unit → C}
    (hol : ∀ a g i, HolOn (𝒯.hyp t C m) (e · a g i)) : HolOn (𝒯.hyp t C m) (xiU t j x r hι fs e) := by
  have hev : ∀ a, (fun χ => ev hι χ a) ∈ 𝒯.hol t C m C := Torus.holOn_ev hι
  have h : xiU t j x r hι fs e ∈ 𝒯.hol t C m C := by
    unfold xiU lap
    refine ArtinAllFieldsProofs.FunctionSubalgebraClosure.sum_fn_mem _ fun I _ => mul_mem (mul_mem ?_ ?_) ?_
    · exact Subalgebra.algebraMap_mem _ ((lapSign I.1 : ℤ) : C)
    · exact ArtinAllFieldsProofs.FunctionSubalgebraClosure.det_fn_mem fun i k => ArtinAllFieldsProofs.FunctionSubalgebraClosure.val_map_mem hev _ fun g l => hol (rig u t k, ()) g l
    · exact ArtinAllFieldsProofs.FunctionSubalgebraClosure.retr_xi_mem hev x r fun i => fs (I.1ᶜ.orderEmbOfFin (card_compl_half I) i.1)
  exact h
end ArtinAllFieldsProofs.RankOneLaplace
