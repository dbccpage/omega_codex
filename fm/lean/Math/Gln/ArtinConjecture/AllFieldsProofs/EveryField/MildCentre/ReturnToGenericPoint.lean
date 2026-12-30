import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ContinuationAlongMaps.OrderAlongMaps
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.MildCentre
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X : F.Lev} [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ}

theorem mild_of_map {R' : Type} [CommRing R'] [IsCNL R'] [PComplete p R'] [Algebra (Z2 p) R'] [IsDomain (𝕆 R)] (φ : 𝕆 R →+* 𝕆 R') [IsLocalHom φ]
    (z2 : φ.comp (algebraMap (Z2 p) _) = algebraMap _ _) {j : CompletedUnramifiedIntegers p u.K →+* 𝕆 R} {S : F.Lev} {ω : 𝕆 R} {θ : ∀ T, Retr 𝒯 X T → 𝒯.E.𝔸 (𝕆 R)}
    {a : 𝕆 R} (ne : a ≠ 0) (anti : StrictAnti w) {b : ℤ} (hc : ∀ T, S.DeepLE T → ∀ r, Continues t j M w ω (a • θ T r) b)
    {ι : 𝕆 R' →+* C} (pt : IsCoefficientCompatiblePoint j (ι.comp φ)) (pt' : IsPoint ι)
    (h : Mild t S M w (φ ω) (fun T (r : Retr 𝒯 X T) => 𝒯.E.spec φ (θ T r)) ι) : Mild t S M w ω θ (ι.comp φ) := by
  have pt'' : IsCoefficientCompatiblePoint (φ.comp j) ι := ⟨⟨pt', fun z => by rw [← RingHom.congr_fun z2 z]; exact pt.z2 z⟩, fun x => pt.wi x⟩
  intro m hi np γ
  filter_upwards [eventually_deepLE_mods (X := X) (S := S) (Q := S), h m hi np γ] with T dp o
  filter_upwards [o] with r o
  exact ArtinAllFieldsProofs.OverconvergentValueMap.of_map (hc T dp r.1) ne anti hi φ z2 pt'' o

end ArtinAllFieldsProofs.MildCentre
