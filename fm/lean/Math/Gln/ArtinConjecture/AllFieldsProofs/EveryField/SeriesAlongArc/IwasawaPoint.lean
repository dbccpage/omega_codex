import Gln.ArtinConjecture.AllFields.EveryField.Companions.PowerSeries
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ContinuationOrder
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.TaylorPointLimit
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.PowerSeriesAlongArc
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G (Fin N) R} {ι : 𝕆 R →+* PowerSeries C}

theorem point (arc : IsArc (baseCoefficientHom j) ι) (pt : IsPoint (ctr ι)) (γ : Path 𝒯 t C m) :
    ∃ f : Iwasawa (𝕆 R) 𝒯.G →+* PowerSeries (PowerSeries C), ctr f = γ.tay pt ∧ (∀ a, f (algebraMap _ _ a) = (ι a).map PowerSeries.C) ∧
      ∀ (A : FiniteBanachAlgebra C) (q : C⟦X⟧ →ₐ[C] A) (hq : IsPoint (q.toRingHom.comp ι)) (Φ : PowerSeries (PowerSeries C) →+* PowerSeries A),
        (∀ s n, (Φ s).coeff n = q (PowerSeries.mk fun k => (s.coeff k).coeff n)) → Φ.comp f = γ.tay hq :=
  exists_point arc pt γ

end ArtinAllFieldsProofs.PowerSeriesAlongArc
