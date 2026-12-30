import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Filters
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Persistence.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.VisibleExtension.CommonExtension
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.GenericOrder.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Continuation.Twist
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Continuation.PushforwardTwist
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Continuation.Order
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.ReferenceFunction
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

theorem exists_common_visible_extension_sup (fld : IsFixedField F.G) (deep : S.IsDeep) {S₁ S₂ : F.Lev} (d₁ : (X ⊔ S).DeepLE S₁) (d₂ : (X ⊔ S).DeepLE S₂) :
    ∃ T₁, (X ⊔ S).DeepLE T₁ ∧ IsVisibleExtension (Gal.wildLev F).set (Gal.wildLev F).set S₁ T₁ ∧ IsVisibleExtension (Gal.wildLev F).set (Gal.wildLev F).set S₂ T₁ := ArtinAllFieldsProofs.CommonVisibleExtension.exists_common_visible_extension_wild d₁ d₂

theorem persist (h : Good X (X ⊔ S) x) (deep : S.IsDeep) (anti : StrictAnti w) {Θ : Sys F R} (pt : IsPt p ι) {ω : Rˣ} {b k} (low : ∀ i, 1 ≤ w i + b)
    (norm : ∀ T T' (l : T ≤ T'), X ⊔ S ≤ T → down l (Θ T') = euler x T T' * Θ T)
    (ct : ∀ T ≥ X ⊔ S, ∀ (𝒯 : An.Torus u.K) π, 𝒯.IsGlobalTwistAt T π → ∃ f, 𝒯.Continues (C := C) M t b (An.ref R w) ω (Iwasawa.push _ π (Θ T)) ⟨C, ι, pt⟩ f)
    (hb : ∀ σ ∈ cmType u.K t, b ≤ m σ) (np : ∃ σ τ, m σ ≠ m τ) {γ : Path 𝒯 t C m} (dp : (X ⊔ S).DeepLE T) (ht : ArtinAllFields.EF.MC.tameKer (Gal.wildLev F).set (Gal.wildLev F).set T ≠ ⊤) {r : Retr 𝒯 X T}
    (hr : ∀ g, 𝒯.d (r.φ (T.toCl g)) = logCyclotomicExtension 𝒯 (X ⊔ S) g) (o : HasOrderLEAlong M w (algebraMap R _ ω) (r.edge t M w (Θ T)) ι γ k) :
    ∀ T', IsVisibleExtension (Gal.wildLev F).set (Gal.wildLev F).set T T' → ∃ r₀ : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T',
      HasOrderLEAlong M w (algebraMap R _ ω) (r₀.1.edge t M w (Θ T')) ι γ k := by
  have hφ : EF.Op.IsCont (maximalIdeal R) (An.ref R w) := (An.ContinuationRules.cen_ref_of_strictAnti (F := M) (R := R) anti).cont
  obtain ⟨𝒯₂, π₂, q, P⟩ := exists_untwisted_product_torus (B := B) (u := u) (𝒯 := 𝒯) (W := X) (T := T) h deep dp ⟨r, hr⟩
  obtain ⟨f, cf⟩ := ct T dp.le 𝒯₂ π₂ P.isAt
  have cr : ∀ r : CyclotomicRetraction 𝒯 X (X ⊔ S) T, 𝒯.an.Continues M t b (An.ref R w) ω (Iwasawa.push _ r.1.φ (Θ T)) ⟨C, ι, pt⟩
      (fun χ => f (χ.comp (q r))) := fun r => by
    have := cf.push hφ (𝒯' := 𝒯.an) (q r) (P.site r) (P.d r)
    rwa [Iwasawa.push_push, P.fac r] at this
  refine persist_of_open h deep anti pt low norm ct hb np dp ht
    (U := {r : CyclotomicRetraction 𝒯 X (X ⊔ S) T | ¬ PowerSeries.X ^ (k + 1) ∣ γ.jet fun χ => f (χ.comp (q r))}) (jet_open pt hb P cf)
    ⟨⟨r, hr⟩, (order_le_iff_not_X_pow_dvd_jet pt hb r (Θ T) (cr ⟨r, hr⟩)).1 o⟩ ?_
  intro r' hr'
  exact (order_le_iff_not_X_pow_dvd_jet pt hb r'.1 (Θ T) (cr r')).2 hr'


theorem spread_twist (h : Good X (X ⊔ S) x) (deep : S.IsDeep) (anti : StrictAnti w) {Θ : Sys F R} (pt : IsPt p ι) {ω : Rˣ} {b k} (low : ∀ i, 1 ≤ w i + b)
    (norm : ∀ T T' (l : T ≤ T'), X ⊔ S ≤ T → down l (Θ T') = euler x T T' * Θ T)
    (ct : ∀ T ≥ X ⊔ S, ∀ (𝒯 : An.Torus u.K) π, 𝒯.IsGlobalTwistAt T π → ∃ f, 𝒯.Continues (C := C) M t b (An.ref R w) ω (Iwasawa.push _ π (Θ T)) ⟨C, ι, pt⟩ f)
    (hb : ∀ σ ∈ cmType u.K t, b ≤ m σ) (np : ∃ σ τ, m σ ≠ m τ) {γ : Path 𝒯 t C m} (l1 : S.L1) (f1 : F.F1) {a : F.G →* Rˣ} (has : S.Has a) (small : ∀ g, (a g).1 - 1 ∈ maximalIdeal R) {e : ℤ}
    (loc : ∀ (v : B.PrimesAboveP F.K) g, a (B.loc F.K v.emb g) = padicIntHom p R ↑(fixingCyclotomicCharacter g ^ if v = u then e else 0))
    {γ' : Path 𝒯 t C (m · - e)} (dir : γ'.toDir = γ.toDir) (eq : ∀ g, γ'.χ (𝒯.π g) * restrictToBase ι (a (B.loc F.K u.emb g)) = γ.χ (𝒯.π g)) :
    ∀ᶠ T' in mods (Gal.wildLev F) (X ⊔ S), ∀ r₀ : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T',
      HasOrderLEAlong M w (algebraMap R _ ω) (r₀.1.edge t M w (Θ T')) ι γ k →
      ∀ᶠ r : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' in residual _,
        HasOrderLEAlong M (w · + e) (algebraMap R _ ω) (r.1.edge t M (w · + e) (tw (T'.desc a) (Θ T'))) ι γ' k := by
  have hφ : EF.Op.IsCont (maximalIdeal R) (An.ref R w) := (An.ContinuationRules.cen_ref_of_strictAnti (F := M) (R := R) anti).cont
  have anti' : StrictAnti (w · + e) := fun i k hik => by simpa using anti hik
  have hφ' : EF.Op.IsCont (maximalIdeal R) (An.ref R (w · + e)) := (An.ContinuationRules.cen_ref_of_strictAnti (F := M) (R := R) anti').cont
  have hb' : ∀ σ ∈ cmType u.K t, b - e ≤ m σ - e := fun σ hσ => by have := hb σ hσ; omega
  filter_upwards [exists_prod (𝒯 := 𝒯) h deep l1 f1 has small loc, eventually_deepLE_mods (X := Gal.wildLev F) (S := X ⊔ S) (Q := Gal.wildLev F)]
    with T' ⟨𝒯₂, π₂, q, a₂, P⟩ dT r₀ h₀
  obtain ⟨f, cf⟩ := ct T' dT.le 𝒯₂ π₂ P.isAt
  have cr : ∀ r : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T', 𝒯.an.Continues M t b (An.ref R w) ω (Iwasawa.push _ r.1.φ (Θ T')) ⟨C, ι, pt⟩
      (fun χ => f (χ.comp (q r))) := fun r => by
    have := cf.push hφ (𝒯' := 𝒯.an) (q r) (P.site r) (P.d r)
    rwa [Iwasawa.push_push, P.fac r] at this
  obtain ⟨f', cf', rel⟩ := continues_tw pt anti low cf a₂ P.small P.local_
  have cr' : ∀ r : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T', 𝒯.an.Continues M t (b - e) (An.ref R (w · + e)) ω
      (Iwasawa.push _ r.1.φ (tw (T'.desc a) (Θ T'))) ⟨C, ι, pt⟩ (fun χ => f' (χ.comp (q r))) := fun r => by
    have := cf'.push hφ' (𝒯' := 𝒯.an) (q r) (P.site r) (P.d r)
    rwa [← push_tw π₂ (T'.desc a) a₂ P.desc P.small, Iwasawa.push_push, P.fac r] at this
  have h₀' := (order_le_iff_not_X_pow_dvd_jet pt hb r₀.1 (Θ T') (cr r₀)).1 h₀
  filter_upwards [spread_core anti pt low hb np has small loc dir eq dT P cf cf' rel r₀ h₀'] with r hr
  exact (order_le_iff_not_X_pow_dvd_jet pt hb' r.1 _ (cr' r)).2 hr



theorem base_often (h : Good X (X ⊔ S) x) (deep : S.IsDeep) (anti : StrictAnti w) {Θ : Sys F R} (pt : IsPt p ι) {ω : Rˣ} {b k} (low : ∀ i, 1 ≤ w i + b)
    (norm : ∀ T T' (l : T ≤ T'), X ⊔ S ≤ T → down l (Θ T') = euler x T T' * Θ T)
    (ct : ∀ T ≥ X ⊔ S, ∀ (𝒯 : An.Torus u.K) π, 𝒯.IsGlobalTwistAt T π → ∃ f, 𝒯.Continues (C := C) M t b (An.ref R w) ω (Iwasawa.push _ π (Θ T)) ⟨C, ι, pt⟩ f)
    (hb : ∀ σ ∈ cmType u.K t, b ≤ m σ) (np : ∃ σ τ, m σ ≠ m τ) {γ : Path 𝒯 t C m} (dp : (X ⊔ S).DeepLE T) (ht : ArtinAllFields.EF.MC.tameKer (Gal.wildLev F).set (Gal.wildLev F).set T ≠ ⊤) {r : Retr 𝒯 X T}
    (hr : ∀ g, 𝒯.d (r.φ (T.toCl g)) = logCyclotomicExtension 𝒯 (X ⊔ S) g) (o : HasOrderLEAlong M w (algebraMap R _ ω) (r.edge t M w (Θ T)) ι γ k) :
    ∀ᶠ T' in mods (Gal.wildLev F) (X ⊔ S), ∃ r₀ : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T',
      HasOrderLEAlong M w (algebraMap R _ ω) (r₀.1.edge t M w (Θ T')) ι γ k :=
  eventually_mods_of_vis (fun _ d => (exists_common_visible_extension_sup h.fld deep d dp).imp fun _ ⟨a, b, c⟩ => ⟨a, b, c⟩)
    (persist (k := k) h deep anti pt low norm ct hb np dp ht hr o)

theorem often_twist_l1 (h : Good X (X ⊔ S) x) (deep : S.IsDeep) (l1 : S.L1) (f1 : F.F1) (anti : StrictAnti w) {Θ : Sys F R} (pt : IsPt p ι) {ω : Rˣ} {b k} (low : ∀ i, 1 ≤ w i + b)
    (norm : ∀ T T' (l : T ≤ T'), X ⊔ S ≤ T → down l (Θ T') = euler x T T' * Θ T)
    (ct : ∀ T ≥ X ⊔ S, ∀ (𝒯 : An.Torus u.K) π, 𝒯.IsGlobalTwistAt T π → ∃ f, 𝒯.Continues (C := C) M t b (An.ref R w) ω (Iwasawa.push _ π (Θ T)) ⟨C, ι, pt⟩ f)
    (hb : ∀ σ ∈ cmType u.K t, b ≤ m σ) (np : ∃ σ τ, m σ ≠ m τ) {γ : Path 𝒯 t C m} (dp : (X ⊔ S).DeepLE T) (ht : ArtinAllFields.EF.MC.tameKer (Gal.wildLev F).set (Gal.wildLev F).set T ≠ ⊤) {r : Retr 𝒯 X T}
    (hr : ∀ g, 𝒯.d (r.φ (T.toCl g)) = logCyclotomicExtension 𝒯 (X ⊔ S) g) (o : HasOrderLEAlong M w (algebraMap R _ ω) (r.edge t M w (Θ T)) ι γ k) {a : F.G →* Rˣ} (has : S.Has a) (small : ∀ g, (a g).1 - 1 ∈ maximalIdeal R) {e : ℤ}
    (loc : ∀ (v : B.PrimesAboveP F.K) g, a (B.loc F.K v.emb g) = padicIntHom p R ↑(fixingCyclotomicCharacter g ^ if v = u then e else 0))
    {γ' : Path 𝒯 t C (m · - e)} (dir : γ'.toDir = γ.toDir) (eq : ∀ g, γ'.χ (𝒯.π g) * restrictToBase ι (a (B.loc F.K u.emb g)) = γ.χ (𝒯.π g)) :
    Often 𝒯 (Gal.wildLev F) (X ⊔ S) fun T r => HasOrderLEAlong M (w · + e) (algebraMap R _ ω) (r.edge t M (w · + e) (tw (T.desc a) (Θ T))) ι γ' k :=
  often_of_base (Q := fun T r => HasOrderLEAlong M w (algebraMap R _ ω) (r.edge t M w (Θ T)) ι γ k) (base_often (k := k) h deep anti pt low norm ct hb np dp ht hr o)
    (spread_twist (b := b) (k := k) h deep anti pt low norm ct hb np l1 f1 has small loc dir eq)

end ArtinAllFieldsProofs.RetractionTameTwist
