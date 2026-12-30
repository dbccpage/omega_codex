import Gln.ArtinConjecture.AllFields.EveryField.Companions.ContinuationOrder
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.ConstantTerm
import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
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

theorem order_le_iff_not_X_pow_dvd_jet (pt : IsPt p ι) {b : ℤ} (hb : ∀ σ ∈ cmType u.K t, b ≤ m σ) {ω : Rˣ} {k : ℕ} {γ : Path 𝒯 t C m}
    {T' W : F.Lev} (r : Retr 𝒯 W T') (Θ' : MC.𝔸 R T'.LevelClassGroup) {f : Chars 𝒯.G C → C}
    (c : 𝒯.an.Continues M t b (An.ref R w) ω (Iwasawa.push _ r.φ Θ') ⟨C, ι, pt⟩ f) :
    HasOrderLEAlong M w (algebraMap R _ ω) (r.edge t M w Θ') ι γ k ↔ ¬ PowerSeries.X ^ (k + 1) ∣ γ.jet f := by
  obtain ⟨e, α, z, hz, hu, a, hk⟩ := c
  have ne : Nonempty (𝒯.an.Ext M t (An.ref R w) (Iwasawa.push _ r.φ Θ')) := ⟨e⟩
  have hedge : r.edge t M w Θ' = Edge.map 𝒯.hom (.id _) (e.m.edge e.θ) := by
    unfold Retr.edge
    rw [dif_pos ne, An.ContinuationRules.edge_eq ne.some e hu 1 (one_smul _ _).symm, one_smul]
  have hz' : z = primeUnit₂ := Units.ext (by rw [hz]; rfl)
  subst hz'
  let A : FiniteBanachAlgebra C := ⟨C.C⟩
  have href : (⇑(algebraMap R (𝕆 R)) ∘ An.ref R w : GL (Fin N) u.K → 𝕆 R) = An.ref (𝕆 R) w := An.ContinuationRules.comp_reference (K := u.K) (Λ := R) (Λ' := 𝕆 R) (w := w) (j := algebraMap R (𝕆 R)) (fun _ => rfl)
  rw [href] at a
  rw [← algebraMap_smul (𝕆 R) (ω : R)] at hk
  have ex := ext_of_cont (A := A) (m := m) pt a hk hb
  rw [hedge]
  exact Ext.hasOrderLEAlong_iff ex pt

end ArtinAllFieldsProofs.RetractionTameTwist
