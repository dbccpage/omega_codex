import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.ProductTorus.WildRetraction
import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Rules
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Continuation.JetContinuity
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.ConstantTerm
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Continuation.Order
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Persistence.TameTwists
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Persistence.EulerFactorPullback
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Persistence.InductionSteps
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


structure IsProd0 {W : F.Lev} (T : F.Lev) (𝒯₂ : An.Torus u.K) (π₂ : T.LevelClassGroup →ₜ* 𝒯₂.G) (q : CyclotomicRetraction 𝒯 W (X ⊔ S) T → (𝒯₂.G →ₜ* 𝒯.G)) : Prop where
  isAt : 𝒯₂.IsGlobalTwistAt T π₂
  surj : Function.Surjective π₂
  fac : ∀ r, (q r).comp π₂ = r.1.φ
  site : ∀ r z, q r (𝒯₂.S.π z) = 𝒯.an.S.π z
  d : ∀ r g, 𝒯.an.d (q r g) = 𝒯₂.d g

theorem exists_untwisted_product_torus (h : Good X (X ⊔ S) x) (deep : S.IsDeep) {W T : F.Lev} (dp : (X ⊔ S).DeepLE T) (r₀ : CyclotomicRetraction 𝒯 W (X ⊔ S) T) :
    ∃ (𝒯₂ : An.Torus u.K) (π₂ : T.LevelClassGroup →ₜ* 𝒯₂.G) (q : CyclotomicRetraction 𝒯 W (X ⊔ S) T → (𝒯₂.G →ₜ* 𝒯.G)), IsProd0 (X := X) (S := S) T 𝒯₂ π₂ q := by
  obtain ⟨𝒯₂, π₂, q, a, b, c, d, e⟩ := product_torus_of_wild_retraction (X := X) (S := S) (retrWild r₀.1) (fun r c => by
    obtain ⟨g, rfl⟩ := toCl_surj T c
    exact (r.2 g).trans (r₀.2 g).symm)
  exact ⟨𝒯₂, π₂, q, ⟨a, b, c, d, e⟩⟩

theorem jet_open {W T : F.Lev} (pt : IsPt p ι) {b : ℤ} (hb : ∀ σ ∈ cmType u.K t, b ≤ m σ) {ω : Rˣ} {k : ℕ} {γ : Path 𝒯 t C m} {𝒯₂ : An.Torus u.K} {π₂ : T.LevelClassGroup →ₜ* 𝒯₂.G}
    {q : CyclotomicRetraction 𝒯 W (X ⊔ S) T → (𝒯₂.G →ₜ* 𝒯.G)} (P : IsProd0 (X := X) (S := S) T 𝒯₂ π₂ q) {Φ : MC.𝔸 R 𝒯₂.G} {f : Chars 𝒯₂.G C → C}
    (c : 𝒯₂.Continues M t b (An.ref R w) ω Φ ⟨C, ι, pt⟩ f) :
    IsOpen {r : CyclotomicRetraction 𝒯 W (X ⊔ S) T | ¬ PowerSeries.X ^ (k + 1) ∣ γ.jet fun χ => f (χ.comp (q r))} := by
  have hol : An.HolOn (An.hyp C 𝒯₂.S.π (cmType u.K t) m) f := by
    obtain ⟨_, _, _, _, _, _, ct⟩ := c
    exact ct.hol m hb
  have hq (g : 𝒯₂.G) : Continuous fun r : CyclotomicRetraction 𝒯 W (X ⊔ S) T => q r g := by
    obtain ⟨h, rfl⟩ := P.surj g
    have e (r : CyclotomicRetraction 𝒯 W (X ⊔ S) T) : q r (π₂ h) = r.1.φ h := by rw [← P.fac r]; rfl
    simp only [e]
    have c1 : Continuous fun r : Retr 𝒯 W T => (r.φ : T.LevelClassGroup → 𝒯.G) := continuous_induced_dom
    exact (continuous_apply h).comp (c1.comp continuous_subtype_val)
  have key (r : CyclotomicRetraction 𝒯 W (X ⊔ S) T) : (¬ PowerSeries.X ^ (k + 1) ∣ γ.jet fun χ => f (χ.comp (q r))) ↔
      ∃ i ∈ Set.Iio (k + 1), PowerSeries.coeff i (γ.jet fun χ => f (χ.comp (q r))) ≠ 0 := by
    simp [PowerSeries.X_pow_dvd_iff]
  have hs : {r : CyclotomicRetraction 𝒯 W (X ⊔ S) T | ¬ PowerSeries.X ^ (k + 1) ∣ γ.jet fun χ => f (χ.comp (q r))} =
      ⋃ i ∈ Set.Iio (k + 1), {r | PowerSeries.coeff i (γ.jet fun χ => f (χ.comp (q r))) ≠ 0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, key r]
  rw [hs]
  exact isOpen_biUnion fun i _ => isOpen_ne_fun (ContAux.jet_coeff_cont hq P.site γ hol i) continuous_const

theorem persist_of_open (h : Good X (X ⊔ S) x) (deep : S.IsDeep) (anti : StrictAnti w) {Θ : Sys F R} (pt : IsPt p ι) {ω : Rˣ} {b k} (low : ∀ i, 1 ≤ w i + b)
    (norm : ∀ T T' (l : T ≤ T'), X ⊔ S ≤ T → down l (Θ T') = euler x T T' * Θ T)
    (ct : ∀ T ≥ X ⊔ S, ∀ (𝒯 : An.Torus u.K) π, 𝒯.IsGlobalTwistAt T π → ∃ f, 𝒯.Continues (C := C) M t b (An.ref R w) ω (Iwasawa.push _ π (Θ T)) ⟨C, ι, pt⟩ f)
    (hb : ∀ σ ∈ cmType u.K t, b ≤ m σ) (np : ∃ σ τ, m σ ≠ m τ) {γ : Path 𝒯 t C m} (dp : (X ⊔ S).DeepLE T) (ht : ArtinAllFields.EF.MC.tameKer (Gal.wildLev F).set (Gal.wildLev F).set T ≠ ⊤)
    {U : Set (CyclotomicRetraction 𝒯 X (X ⊔ S) T)} (hU : IsOpen U) (ne : U.Nonempty) (o : ∀ r ∈ U, HasOrderLEAlong M w (algebraMap R _ ω) (r.1.edge t M w (Θ T)) ι γ k) :
    ∀ T', IsVisibleExtension (Gal.wildLev F).set (Gal.wildLev F).set T T' → ∃ r₀ : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T',
      HasOrderLEAlong M w (algebraMap R _ ω) (r₀.1.edge t M w (Θ T')) ι γ k := by
  obtain ⟨r, hr⟩ := ne
  have hφ : EF.Op.IsCont (maximalIdeal R) (An.ref R w) := (An.ContinuationRules.cen_ref_of_strictAnti (F := M) (R := R) anti).cont
  intro T' v
  suffices hh : (X ⊔ S).DeepLE T' ∧ MC.tameKer (Gal.wildLev F).set (Gal.wildLev F).set T' ≠ ⊤ ∧
      ∃ r₀ : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T', HasOrderLEAlong M w (algebraMap R _ ω) (r₀.1.edge t M w (Θ T')) ι γ k from hh.2.2
  induction v with
  | refl =>
    refine ⟨dp, ht, ⟨⟨r.1.φ, r.1.here, ⟨fun v hv g hg => r.1.away.triv v ⟨X.isLevel.2 hv.1, hv.2⟩ g hg,
      fun v hv => absurd hv (Set.notMem_empty v)⟩⟩, r.2⟩, o r hr⟩
  | @tail T₀ T₁ _ hs ih =>
    obtain ⟨d₀, h₀, r₀, o₀⟩ := ih
    obtain ⟨d₁, hz⟩ := hs
    obtain ⟨𝒯₂, π₂, q, P⟩ := exists_untwisted_product_torus (B := B) (u := u) (𝒯 := 𝒯) (W := Gal.wildLev F) (T := T₀) h deep d₀ r₀
    obtain ⟨f, cf⟩ := ct T₀ d₀.le 𝒯₂ π₂ P.isAt
    have cr : ∀ r : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T₀, 𝒯.an.Continues M t b (An.ref R w) ω (Iwasawa.push _ r.1.φ (Θ T₀)) ⟨C, ι, pt⟩
        (fun χ => f (χ.comp (q r))) := fun r => by
      have := cf.push hφ (𝒯' := 𝒯.an) (q r) (P.site r) (P.d r)
      rwa [Iwasawa.push_push, P.fac r] at this
    have opn := jet_open (γ := γ) (k := k) pt hb P cf
    have mem := (order_le_iff_not_X_pow_dvd_jet pt hb r₀.1 (Θ T₀) (cr r₀)).1 o₀
    let s : Finset T₀.LevelClassGroup := (T₁.primes \ T₀.primes).image fun v => T₀.toCl (Gal.frob v)
    have hs' : ∀ z ∈ s, z ∉ MC.tameKer (Gal.wildLev F).set (Gal.wildLev F).set T₀ := fun z hz' => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz'
      exact fun mz => h₀ ((hz v hv).2 mz)
    obtain ⟨r', lim, mv⟩ := exists_twists (ι := ι) γ pt.point np r₀ s hs'
    have evU := lim.eventually (opn.mem_nhds mem)
    have evE : ∀ᶠ i in atTop, ∀ v ∈ T₁.primes \ T₀.primes,
        eFac x ι (Gal.frob v) (eScal 𝒯 ι (r' i).1.φ (Gal.frob v) * γ.χ ((r' i).1.φ (T₀.toCl (Gal.frob v)))) ≠ 0 := by
      rw [Filter.eventually_all_finset]
      intro v hv
      obtain ⟨c, c0, ci, ce⟩ := mv _ (Finset.mem_image_of_mem _ hv)
      exact eventually_eFac_ne (T := T₀) r₀ r' (Gal.frob v) c0 ci ce
    obtain ⟨i, hi, he⟩ := (evU.and evE).exists
    obtain ⟨a, c₁, ha⟩ := continues_pull (l := d₁.le) (x := x) pt d₀ (r' i) (norm T₀ T₁ d₁.le d₀.le) (cr (r' i))
    refine ⟨d₀.trans d₁, tameKer_ne_top d₁.le h₀, pull d₁.le d₀ (r' i), (order_le_iff_not_X_pow_dvd_jet pt hb _ (Θ T₁) c₁).2 ?_⟩
    exact order_mul pt hb a c₁ (cr (r' i)) (by rw [ha]; exact Finset.prod_ne_zero_iff.2 he) hi

end ArtinAllFieldsProofs.RetractionTameTwist
