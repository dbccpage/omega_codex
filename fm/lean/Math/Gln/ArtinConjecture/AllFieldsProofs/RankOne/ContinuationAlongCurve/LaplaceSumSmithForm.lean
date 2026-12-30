import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.LaplaceSumSmithForm.SmithForm
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.LaplaceSumSmithForm.XiMultilinear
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

theorem lap_smith [HasQuad u.K] {A : Type} [CommRing A] [IsLocalRing A] (x : MatRep F.G Unit R) (r : Retr 𝒯 X T) (sm : Small T x)
    (φ : Iwasawa (𝕆 R) 𝒯.G →+* A) (reg : Regular (atU φ) (locTw 𝒯.π (cpt x u)) fun g => padicIntHom p _ (fixingCyclotomicCharacter g))
    (fs : Fin (2 * hu u) → Form u.K.fixingSubgroup Unit A) (P : Matrix (Fin (2 * hu u)) (Fin (2 * hu u)) A) (Q : Matrix (Half u) (Half u) A)
    (hP : IsUnit P.det) (d : A) :
    lap t j x r φ fs (smithProd P d Q) = P.det * Q.det * d * r.xi t j x φ (lastForms fs P⁻¹) :=
  ArtinAllFieldsProofs.LaplaceSumSmithForm.laplaceShuffleSum_smith_form (ArtinAllFieldsProofs.LaplaceSumSmithForm.xiAlt t j x r sm φ reg) ArtinAllFieldsProofs.LaplaceSumSmithForm.hu_pos fs P Q hP d
    (divMat u d) (fun _ _ => rfl)
end ArtinAllFieldsProofs.RankOneLaplace
