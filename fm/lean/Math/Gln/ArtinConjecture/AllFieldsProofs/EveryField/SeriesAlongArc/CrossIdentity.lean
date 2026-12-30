import Gln.ArtinConjecture.AllFields.EveryField.Companions.PowerSeries
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ContinuationOrder
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.VariableSwap
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.IwasawaPoint
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.JetTruncation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.ConditionLift
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.SmallLevels
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.XiFarTwists
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.FarTwistIdentity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.TruncationGluing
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

variable (M) in
theorem join (h : Good X S x) (arc : IsArc (baseCoefficientHom j) ι) (pt : IsPoint (ctr ι)) (disc : IsDisc u w (x.map (restrictToBase ι))) (hi : High t m w) (γ : Path 𝒯 t C m) {c}
    (half : IsHalf x (γ.tay pt) c) (lim : ∀ i, γ.IsLim 𝔈 ((cpt x u).map (restrictToBase (ctr ι))) (c i)) :
    ∃ (f : Iwasawa (𝕆 R) 𝒯.G →+* PowerSeries (PowerSeries C)) (c' : _), IsHalf x f c' ∧ ctr f = γ.tay pt ∧ (∀ a, f (algebraMap _ _ a) = (ι a).map PowerSeries.C) ∧
      (∀ i, (c' i).map PowerSeries.constantCoeff = c i) ∧ ∀ T ≥ S, ∀ ω θ (φ : TameUnramifiedRetraction 𝒯 X S T → _), IsSel t S j x θ → (∀ r : TameUnramifiedRetraction 𝒯 X S T, ArcExt t m M w ω (θ r.1) ι (φ r)) →
        ∃ e : TameUnramifiedRetraction 𝒯 X S T → (PowerSeries (PowerSeries C))ˣ, ∀ r r',
          (e r).1 * .mk (γ.jet <| φ r ·) * r'.1.xi t j x f c' = (e r').1 * .mk (γ.jet <| φ r' ·) * r.1.xi t j x f c' := by
  obtain ⟨f, f0, fs, fq⟩ := point arc pt γ
  obtain ⟨c', hc', hred, hP⟩ := lift h arc pt disc hi γ half lim f0 fs fq
  refine ⟨f, c', hc', f0, fs, hred, ?_⟩
  intro T hT ω θ φ hsel harc
  exact assemble (M := M) γ arc pt fq hc' hP (small_of_le h hT) φ hsel harc


end ArtinAllFieldsProofs.PowerSeriesAlongArc
