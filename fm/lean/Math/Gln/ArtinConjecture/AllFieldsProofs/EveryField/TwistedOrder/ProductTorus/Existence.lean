import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.TameSplitting.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.ProductTorus.SaturatedSubgroup
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.ProductTorus.QuotientTorus
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.ProductTorus.TameTwists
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

structure IsProd (T' : F.Lev) (a : F.G →* Rˣ) (e : ℤ) (𝒯₂ : An.Torus u.K) (π₂ : T'.LevelClassGroup →ₜ* 𝒯₂.G)
    (q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)) (a₂ : 𝒯₂.G →* Rˣ) : Prop where
  isAt : 𝒯₂.IsGlobalTwistAt T' π₂
  surj : Function.Surjective π₂
  fac : ∀ r, (q r).comp π₂ = r.1.φ
  site : ∀ r z, q r (𝒯₂.S.π z) = 𝒯.an.S.π z
  d : ∀ r g, 𝒯.an.d (q r g) = 𝒯₂.d g
  desc : ∀ c, T'.desc a c = a₂ (π₂ c)
  small : ∀ g, (a₂ g).1 - 1 ∈ maximalIdeal R
  local_ : ∀ s : Blk.weil u.K, a₂ (𝒯₂.S.π (recip s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ e)
  triv : ∀ g, (∀ r, q r g = 1) → a₂ g = 1

theorem exists_prod (h : Good X (X ⊔ S) x) (deep : S.IsDeep) (l1 : S.L1) (f1 : F.F1) {a : F.G →* Rˣ} (has : S.Has a) (small : ∀ g, (a g).1 - 1 ∈ maximalIdeal R) {e : ℤ}
    (loc : ∀ (v : B.PrimesAboveP F.K) g, a (B.loc F.K v.emb g) = padicIntHom p R ↑(fixingCyclotomicCharacter g ^ if v = u then e else 0)) :
    ∀ᶠ T' in mods (Gal.wildLev F) (X ⊔ S), ∃ (𝒯₂ : An.Torus u.K) (π₂ : T'.LevelClassGroup →ₜ* 𝒯₂.G)
      (q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)) (a₂ : 𝒯₂.G →* Rˣ), IsProd (X := X) (S := S) T' a e 𝒯₂ π₂ q a₂ := by
  filter_upwards [exists_dRetr_and_has_level (𝒯 := 𝒯) h deep has, satCut_desc (u := u) 𝒯 h deep l1 f1 has small loc,
    prod_triv (u := u) 𝒯 h deep l1 f1 has small loc] with T' hT hdesc htriv
  obtain ⟨⟨r₀⟩, hasT⟩ := hT
  have : IsFiniteZpModule p (T'.LevelClassGroup ⧸ satCut (u := u) T') := satCut_zpFinite T'
  have : IsMulTorsionFree (T'.LevelClassGroup ⧸ satCut (u := u) T') := satCut_free T'
  have : IsClosed (satCut (u := u) T' : Set T'.LevelClassGroup) := satCut_closed T'
  have hr : ∀ r : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T', ∀ c ∈ satCut (u := u) T', r.1.φ c = 1 := fun r => satCut_retr T' r.1
  obtain ⟨E₂, S₂, hℓ, hπ, hal⟩ := cut_edge (satCut (u := u) T') r₀.1 (hr r₀)
  let 𝒯₂ : An.Torus u.K :=
    { G := T'.LevelClassGroup ⧸ satCut (u := u) T', E := E₂, S := S₂, alone := hal,
      d := 𝒯.d.comp (cutLift (satCut (u := u) T') r₀.1.φ (hr r₀)).toMonoidHom,
      d_eq := by
        intro g
        rw [hℓ]
        show _ = Multiplicative.toAdd (𝒯.E₀.ℓ (cutLift (satCut (u := u) T') r₀.1.φ (hr r₀) g))
        rw [𝒯.ℓ₀]
        exact 𝒯.ℓ_eq _,
      d_loc := by
        intro w
        rw [hπ, Blk.onUnits_recip]
        show 𝒯.d (r₀.1.φ (T'.toCl (B.loc F.K u.emb (weilToGalois w)))) = _
        rw [r₀.1.here, 𝒯.d_π] }
  refine ⟨𝒯₂, cutMk (satCut (u := u) T'), fun r => cutLift (satCut (u := u) T') r.1.φ (hr r),
    QuotientGroup.lift (satCut (u := u) T') (T'.desc a) (fun c hc => hdesc c hc), ?_⟩
  have mem_cut : ∀ c ∈ cutGen (u := u) T', c ∈ satCut (u := u) T' := fun c hc => cutGen_le T' hc
  refine
    { isAt := ⟨fun w => ?_, fun v' hv' g hg => ?_⟩
      surj := QuotientGroup.mk'_surjective _
      fac := fun r => ContinuousMonoidHom.ext fun c => rfl
      site := fun r z => ?_
      d := fun r g => ?_
      desc := fun c => rfl
      small := fun g => ?_
      local_ := fun s => ?_
      triv := fun g hg => ?_ }
  · show QuotientGroup.mk' _ _ = S₂.π (recip w)
    rw [hπ, Blk.onUnits_recip]
    show QuotientGroup.mk' _ _ = QuotientGroup.mk' _ _
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    exact mem_cut _ (Or.inr ⟨w, rfl⟩)
  · show QuotientGroup.mk' _ _ = 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact mem_cut _ (Or.inl (Or.inr ⟨v', hv', g, hg, rfl⟩))
  · show cutLift (satCut (u := u) T') r.1.φ (hr r) (S₂.π z) = 𝒯.S₀.π z
    rw [hπ, 𝒯.π₀, 𝒯.π_eq]
    show r.1.φ (T'.toCl (B.loc F.K u.emb (art u.K z))) = 𝒯.π (art u.K z)
    exact r.1.here _
  · obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective (satCut (u := u) T') g
    obtain ⟨g', rfl⟩ := toCl_surj T' c
    show 𝒯.d (r.1.φ (T'.toCl g')) = 𝒯.d (r₀.1.φ (T'.toCl g'))
    rw [r.2 g', r₀.2 g']
  · obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective (satCut (u := u) T') g
    obtain ⟨g', rfl⟩ := toCl_surj T' c
    show (T'.desc a (T'.toCl g')).1 - 1 ∈ maximalIdeal R
    rw [desc_toCl T' hasT]
    exact small g'
  · rw [hπ, Blk.onUnits_recip]
    show ((T'.desc a (T'.toCl (B.loc F.K u.emb (weilToGalois s))) : Rˣ) : R) = _
    rw [desc_toCl T' hasT, loc u, if_pos rfl]
  · obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective (satCut (u := u) T') g
    exact htriv c fun r => hg r

end ArtinAllFieldsProofs.RetractionTameTwist
