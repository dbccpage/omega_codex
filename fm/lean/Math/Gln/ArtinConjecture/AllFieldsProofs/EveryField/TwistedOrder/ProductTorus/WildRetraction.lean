import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.ProductTorus.SaturatedSubgroup
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.ProductTorus.QuotientTorus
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

def retrWild {W : F.Lev} (r : Retr 𝒯 W T) : Retr 𝒯 (Gal.wildLev F) T where
  φ := r.φ
  here := r.here
  away := ⟨fun w hw g hg => r.away.triv w ⟨W.isLevel.pPlaces_subset hw.1, hw.2⟩ g hg, fun w hw => by simp at hw⟩

theorem retraction_trivial_on_satCut {W : F.Lev} (r : Retr 𝒯 W T) : ∀ c ∈ satCut (u := u) T, r.φ c = 1 :=
  satCut_retr T (retrWild r)

theorem product_torus_of_wild_retraction {W : F.Lev} (r₀ : Retr 𝒯 (Gal.wildLev F) T) (hd : ∀ (r : CyclotomicRetraction 𝒯 W (X ⊔ S) T) c, 𝒯.d (r.1.φ c) = 𝒯.d (r₀.φ c)) :
    ∃ (𝒯₂ : An.Torus u.K) (π₂ : T.LevelClassGroup →ₜ* 𝒯₂.G) (q : CyclotomicRetraction 𝒯 W (X ⊔ S) T → (𝒯₂.G →ₜ* 𝒯.G)), 𝒯₂.IsGlobalTwistAt T π₂ ∧ Function.Surjective π₂ ∧
      (∀ r, (q r).comp π₂ = r.1.φ) ∧ (∀ r z, q r (𝒯₂.S.π z) = 𝒯.an.S.π z) ∧ (∀ r g, 𝒯.an.d (q r g) = 𝒯₂.d g) := by
  have : IsClosed (satCut (u := u) T : Set T.LevelClassGroup) := satCut_closed T
  have : IsFiniteZpModule p (T.LevelClassGroup ⧸ satCut (u := u) T) := satCut_zpFinite T
  have : IsMulTorsionFree (T.LevelClassGroup ⧸ satCut (u := u) T) := satCut_free T
  have h0 : ∀ c ∈ satCut (u := u) T, r₀.φ c = 1 := satCut_retr T r₀
  obtain ⟨E₂, S₂, hℓ, hπ, hal⟩ := cut_edge (satCut (u := u) T) r₀ h0
  let L := cutLift (satCut (u := u) T) r₀.φ h0
  let d₂ : (T.LevelClassGroup ⧸ satCut (u := u) T) →* Multiplicative ℤ_[p] := 𝒯.d.comp L.toMonoidHom
  have hdeq : ∀ g, ((d₂ g).toAdd : ℚ_[p]) = (E₂.ℓ g).toAdd := by
    intro g
    rw [hℓ, 𝒯.ℓ₀]
    exact 𝒯.ℓ_eq (L g)
  have hdloc : ∀ w : Blk.weil u.K, d₂ (S₂.π (Blk.recip w)) = MC.unitLog₂ (MC.fixingCyclotomicCharacter (Blk.weilToGalois w)) := by
    intro w
    rw [hπ, Blk.onUnits_recip]
    show 𝒯.d (r₀.φ (T.toCl (B.loc F.K u.emb (weilToGalois w)))) = _
    rw [r₀.here, 𝒯.d_π]
  let 𝒯₂ : An.Torus u.K := ⟨T.LevelClassGroup ⧸ satCut (u := u) T, E₂, S₂, hal, d₂, hdeq, hdloc⟩
  refine ⟨𝒯₂, cutMk (satCut (u := u) T), fun r => cutLift (satCut (u := u) T) r.1.φ (retraction_trivial_on_satCut r.1), ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro w
    show cutMk (satCut (u := u) T) _ = S₂.π (Blk.recip w)
    rw [hπ, Blk.onUnits_recip]
    show (QuotientGroup.mk _ : T.LevelClassGroup ⧸ satCut (u := u) T) = QuotientGroup.mk _
    rw [QuotientGroup.eq]
    apply cutGen_le
    exact Or.inr ⟨w, rfl⟩
  · intro v' hv' g hg
    show (QuotientGroup.mk _ : T.LevelClassGroup ⧸ satCut (u := u) T) = 1
    rw [QuotientGroup.eq_one_iff]
    apply cutGen_le
    exact Or.inl (Or.inr ⟨v', hv', g, hg, rfl⟩)
  · intro c
    obtain ⟨c', rfl⟩ := QuotientGroup.mk_surjective c
    exact ⟨c', rfl⟩
  · intro r
    ext c
    rfl
  · intro r z
    show cutLift (satCut (u := u) T) r.1.φ (retraction_trivial_on_satCut r.1) (S₂.π z) = 𝒯.S₀.π z
    rw [hπ, 𝒯.π₀, 𝒯.π_eq]
    show r.1.φ (T.toCl (B.loc F.K u.emb (art u.K z))) = 𝒯.π (art u.K z)
    exact r.1.here _
  · intro r g
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective g
    exact hd r c

end ArtinAllFieldsProofs.RetractionTameTwist
