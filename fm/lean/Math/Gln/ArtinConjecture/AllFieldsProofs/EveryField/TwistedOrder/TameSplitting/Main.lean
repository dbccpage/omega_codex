import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.TameSplitting.WildPart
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

theorem a_split (h : Good X (X ⊔ S) x) (deep : S.IsDeep) (l1 : S.L1) (f1 : F.F1) {a : F.G →* Rˣ} (has : S.Has a) (small : ∀ g, (a g).1 - 1 ∈ maximalIdeal R) {e : ℤ}
    (loc : ∀ (v : B.PrimesAboveP F.K) g, a (B.loc F.K v.emb g) = padicIntHom p R ↑(fixingCyclotomicCharacter g ^ if v = u then e else 0)) :
    ∀ᶠ T' in mods (Gal.wildLev F) (X ⊔ S), ∀ r : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T', ∃ (η : 𝒯.G →* Rˣ) (ψ : T'.LevelClassGroup →* Rˣ),
      (∀ g, η (𝒯.π g) = a (B.loc F.K u.emb g)) ∧ (∀ c ∈ ArtinAllFields.EF.MC.tameKer (Gal.wildLev F).set ∅ T', ψ c = 1) ∧
      ∀ c, T'.desc a c = η (r.1.φ c) * ψ c := by
  obtain ⟨η, hη⟩ := eta_of_loc (𝒯 := 𝒯) small loc
  filter_upwards [tameKer_split (𝒯 := 𝒯) h deep l1 f1 has small loc] with T' hT' r
  refine ⟨η, T'.desc a / η.comp r.1.φ.toMonoidHom, hη, fun c hc => ?_, fun c => ?_⟩
  · simp only [MonoidHom.div_apply, MonoidHom.comp_apply, ContinuousMonoidHom.coe_toMonoidHom]
    rw [hT' r η hη c hc]; exact div_self' _
  · simp only [MonoidHom.div_apply, MonoidHom.comp_apply, ContinuousMonoidHom.coe_toMonoidHom]
    exact (mul_div_cancel _ _).symm

end ArtinAllFieldsProofs.RetractionTameTwist
