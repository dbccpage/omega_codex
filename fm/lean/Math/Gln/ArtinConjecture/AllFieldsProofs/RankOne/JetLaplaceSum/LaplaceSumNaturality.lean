import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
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

theorem form_map_comp {G ι A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A''] (f : A →+* A') (g : A' →+* A'')
    (c : Form G ι A) : (c.map f).map g = c.map (g.comp f) := by
  unfold Form.map
  ext q
  simp [Finsupp.mapRange_apply]

theorem form_val_map {G ι A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (c : Form G ι A) (z : G → ι → A') :
    (c.map f).val z = c.sum fun q r => f r * z q.1 q.2 := by
  unfold Form.val Form.map
  rw [Finsupp.sum_mapRange_index]
  intro q
  simp

theorem lap_map {A A' : Type} [CommRing A] [CommRing A'] (x : MatRep F.G Unit R) (r : Retr 𝒯 X T)
    (φ : Iwasawa (𝕆 R) 𝒯.G →+* A) (fs : Fin (2 * hu u) → Form u.K.fixingSubgroup Unit A)
    (a : Matrix (Fin (2 * hu u)) (Half u) A) (ψ : A →+* A') :
    ψ (lap t j x r φ fs a) = lap t j x r (ψ.comp φ) (fun i => (fs i).map ψ) (a.map ψ) := by
  unfold lap
  simp only [map_sum, map_mul, map_intCast]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [RingHom.map_det, Retr.map_xi]
  rfl

end ArtinAllFieldsProofs.JetLaplaceHolomorphic
