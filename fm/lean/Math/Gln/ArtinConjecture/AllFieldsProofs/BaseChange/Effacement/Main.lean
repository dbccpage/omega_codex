import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.Effacement.Hecke
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Restriction
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Site
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Symbol
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Level
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Step
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EffacementAlongTower
open ArtinAllFields ArtinAllFields.EisensteinLadder ArtinSoluble ArtinAllFields.Gal IsLocalRing ArtinAllFields.EisensteinContinuation₃ TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S : F.Lev}

theorem fresh_avoiding {K : Fld E} {X : Set (Place p)} (h : (Place.char '' X).Finite) :
    {w : Place p | ∀ g : 𝔾 p, g • w ∉ X} ∈ BaseChange₃.fresh K :=
  Filter.mem_generate_of_mem ⟨_, {w : Place p | w.char ∈ Place.char '' X}, isOpen_univ, fun g hg => subset_closure ⟨trivial, hg.2⟩,
    h.subset (Set.image_preimage_subset _ _), fun w _ _ _ _ _ g _ k a ha => k ⟨_, ha, by simp⟩⟩

theorem isLocalHom_of_unit_fst {A₀ : Type} [CommRing A₀] (f : A₀ →+* DualNumber R) (g : A₀ →+* R) [IsLocalHom g]
    (h : ∀ a, (f a).fst = g a) : IsLocalHom f :=
  ⟨fun a ha => by
    have := TrivSqZeroExt.isUnit_iff_isUnit_fst.1 ha
    rw [h] at this
    exact IsUnit.of_map g a this⟩

theorem dual_isLocalRing [IsLocalRing R] : IsLocalRing (DualNumber R) :=
  .of_isUnit_or_isUnit_one_sub_self fun a => by
    simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    simpa using IsLocalRing.isUnit_or_isUnit_one_sub_self a.fst

theorem dual_isArtinianRing [IsArtinianRing R] : IsArtinianRing (DualNumber R) :=
  haveI : Module.Finite R (DualNumber R) := inferInstanceAs (Module.Finite R (R × R))
  IsArtinianRing.of_finite R (DualNumber R)

theorem isCNL_of_isArtinianRing (D : Type) [CommRing D] [IsLocalRing D] [IsArtinianRing D] : CA.IsCNL D :=
  haveI : IsAdicComplete (maximalIdeal D) D := inferInstance
  {}

omit [CommRing O] [IsCoef p O] in
theorem snd_pow {A₀ : Type} [CommRing A₀] {f : A₀ →+* R} {d : A₀ → R} (hd : d ∈ Der f ∅) (a : A₀) (k : ℕ) :
    d (a ^ (k + 1)) = (k + 1) * f a ^ k * d a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ a, hd.2.1, ih, map_pow]
    push_cast
    ring

theorem der_algebraMap {A₀ : Type} [CommRing A₀] [Algebra O A₀] {f : A₀ →+* R} {d : A₀ → R} (hd : d ∈ Der f ∅)
    (hp : IsNilpotent (p : R)) (o : O) : d (algebraMap O A₀ o) = 0 := by
  have add := hd.1
  have mul := hd.2.1
  have h0 : d 0 = 0 := by simpa using add 0 0
  have h1 : d 1 = 0 := by simpa using mul 1 1
  have hn : ∀ k : ℕ, d (k : A₀) = 0 := fun k => by induction k with
    | zero => simpa using h0
    | succ k ih => simp [add, ih, h1]
  suffices key : ∀ k : ℕ, ∀ o : O, (p : R) ^ k ∣ d (algebraMap O A₀ o) by
    obtain ⟨k, hk⟩ := hp
    simpa [hk] using key k o
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro o
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (residue O o) (Nat.Prime.pos (Fact.out : p.Prime))
    obtain ⟨a, rfl⟩ := residue_surjective z
    obtain ⟨b, hb⟩ : ∃ b : O, o = a ^ p + (p : O) * b := by
      have : o - a ^ p ∈ maximalIdeal O := by
        rw [← residue_eq_zero_iff, map_sub, map_pow, hz, sub_self]
      rw [IsCoef.maximalIdeal_eq (p := p), Ideal.mem_span_singleton] at this
      obtain ⟨b, hb⟩ := this
      exact ⟨b, by rw [← hb]; ring⟩
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
    have e : d (algebraMap O A₀ o) =
        (p : R) * (f (algebraMap O A₀ a) ^ q * d (algebraMap O A₀ a) + d (algebraMap O A₀ b)) := by
      rw [hb, map_add, map_mul, map_pow, map_natCast, add, mul, hn, map_natCast, hq, snd_pow hd]
      push_cast
      ring
    rw [e, pow_succ']
    exact mul_dvd_mul_left _ (dvd_add (dvd_mul_of_dvd_right (ih a) _) (ih b))

theorem exists_dualHom [IsLocalRing R] [IsArtinianRing R] [Algebra O R] (σ : Site Th n A S) {y : σ.𝒜.A →ₐ[O] R}
    (hl : IsLocalHom y.toRingHom) {d : σ.𝒜.A → R} (hd : d ∈ Der y.toRingHom ∅) :
    ∃ Y : σ.𝒜.A →ₐ[O] DualNumber R, IsLocalHom Y.toRingHom ∧ ∀ a, (Y a).fst = y a ∧ (Y a).snd = d a := by
  have add := hd.1
  have mul := hd.2.1
  have hp : IsNilpotent (p : R) := by
    have hm : (p : R) ∈ maximalIdeal R := by
      rw [← map_natCast y.toRingHom p]
      exact map_nonunit y.toRingHom _ σ.isLocPt.p_mem
    obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hk
    exact ⟨k, by simpa [hk] using Ideal.pow_mem_pow hm k⟩
  let Y : σ.𝒜.A →ₐ[O] DualNumber R :=
    { toFun := fun a => inl (y a) + inr (d a)
      map_one' := by
        have : d 1 = 0 := by simpa using mul 1 1
        ext <;> simp [this]
      map_mul' := fun a b => by ext <;> simp [mul]; ring
      map_zero' := by
        have : d 0 = 0 := by simpa using add 0 0
        ext <;> simp [this]
      map_add' := fun a b => by ext <;> simp [add]
      commutes' := fun o => by
        ext <;> simp [der_algebraMap hd hp o, TrivSqZeroExt.algebraMap_eq_inl'] }
  have e : ∀ a, (Y a).fst = y a ∧ (Y a).snd = d a := fun a => ⟨by simp [Y], by simp [Y]⟩
  exact ⟨Y, isLocalHom_of_unit_fst _ y.toRingHom fun a => (e a).1, e⟩

theorem eq_of_mem_ideal [Algebra O R] (σ : Site Th n A S) (y : σ.𝒜.A →ₐ[O] R) (hc : (c : R) = 0)
    (ht : y (σ.𝒜.P.t (.last n)) = 0) {s s' : σ.𝒜.A} (h : s - s' ∈ σ.ideal c) : y s = y s' := by
  have : σ.ideal c ≤ RingHom.ker y := by
    rw [Site.ideal, Ideal.span_le]
    rintro _ (rfl | rfl)
    · simp [hc]
    · simpa using ht
  simpa [sub_eq_zero] using this h

theorem isLocPt_mono [IsLocalRing R] {b : Frame F} {T : F.Lev} {P : GPt F n R} (h : IsLocPt b S P) (l : S.set ⊆ T.set) :
    IsLocPt b T P :=
  ⟨h.toIsPt.mono l, h.p_mem, h.mem⟩

variable (Th) in
structure Good (n : ℕ) (A : Set (Place p)) (S : F.Lev) (F' : Fld E) (T : F.Lev) {ι : Type} [Fintype ι]
    (G : ι → Coef p n) (h : ι → MvPolynomial (HVar p (n + 2)) ℤ) (m e : ℕ) : Prop where
  mem : ∀ i, (G i).IsSupportedOnFieldGroup F'
  var : ∀ i, ∀ v ∈ (h i).vars, v.Ok S ∧ v.Ok T ∧ v.place.Split F.G F'.G
  sites : ∀ (K : Fld E) (U : K.Lev) (τ : Site Th n A U), Layer S 0 K → F' ≤ K → S.set ⊆ U.set → U.set ⊆ T.set →
    (∀ i, τ.Ord m (heckeFam K Th (h i))) ∧ (p : τ.Γ.C) ^ e ∣ τ.form m G fun i => heckeFam K Th (h i)

theorem Good.vars_admissible_at_intermediate_level {F' K : Fld E} {T : F.Lev} {ι : Type} [Fintype ι] {G : ι → Coef p n}
    {h : ι → MvPolynomial (HVar p (n + 2)) ℤ} (g : Good Th n A S F' T G h m e) (le : F' ≤ K) {U : K.Lev}
    (l₁ : S.set ⊆ U.set) (l₂ : U.set ⊆ T.set) (i : ι) : ∀ v ∈ (h i).vars, v.Ok U := fun v hv => by
  obtain ⟨a, b, sp⟩ := g.var i v hv
  cases v with
  | hecke w j => exact fun x => b (l₂ x)
  | sym w x j => exact ⟨l₁ a.1, a.2.1, le (sp a.2)⟩

theorem Good.ok (H : Hyp Th n) {F' K : Fld E} {T : F.Lev} {ι : Type} [Fintype ι] {G : ι → Coef p n}
    {h : ι → MvPolynomial (HVar p (n + 2)) ℤ} (g : Good Th n A S F' T G h m e) (le : F' ≤ K) {U V : K.Lev}
    (l₁ : S.set ⊆ U.set) (l : U ≤ V) (l₂ : V.set ⊆ T.set) (i : ι) : Fam.Ok Th (heckeFam K Th (h i)) U V :=
  heckeFamily_isAdmissibleFamily H fun v hv => ⟨g.vars_admissible_at_intermediate_level le l₁ (Set.Subset.trans (fun _ a => l a) l₂) i v hv,
    g.vars_admissible_at_intermediate_level le (Set.Subset.trans l₁ fun _ a => l a) l₂ i v hv⟩

structure Stage [IsLocalRing R] [Algebra O R] (σ : Site Th n A S) (c : ℕ) (Y : σ.𝒜.A →ₐ[O] R) (B : F.Lev)
    (F₁ : Fld E) (Q₁ : GPt F₁ (n + 1) R) : Type 1 where
  Z : Set (Place p)
  L : F₁.Lev
  τ : Site Th n A L
  finite : (Place.char '' Z).Finite
  avoid : ∀ w ∈ Z, w ∈ B → w ∈ S
  base : S.set ⊆ L.set
  sub : L.set ⊆ Z
  unram : UnramOutside F.G F₁.G Z
  pt : IsLocPt (.std F₁ A) L Q₁
  t : Q₁.t (.last n) = 0
  value : ∀ (F' : Fld E) (T : F.Lev), F' ≤ F₁ → Z ⊆ T.set → ∀ (ι : Type) [Fintype ι] (G : ι → Coef p n)
    (h : ι → MvPolynomial (HVar p (n + 2)) ℤ) (m e : ℕ), Good Th n A S F' T G h m e →
    ∀ s, σ.IsSym e c (σ.form m G fun i => heckeFam F Th (h i)) s →
    ∀ yL : τ.𝒜.A →ₐ[O] R, IsLocalHom yL.toRingHom → τ.𝒜.P.map yL = Q₁ →
    ∀ sL, τ.IsSym e c (τ.form m G fun i => heckeFam F₁ Th (h i)) sL → Y s = yL sL

variable [IsLocalRing R] [IsArtinianRing R] [Algebra O R]

theorem stage_refl (σ : Site Th n A S) {Y : σ.𝒜.A →ₐ[O] R} (hY : IsLocalHom Y.toRingHom) (hc : (c : R) = 0)
    (ht : Y (σ.𝒜.P.t (.last n)) = 0) (B : F.Lev) : Nonempty (Stage σ c Y B F (σ.𝒜.P.map Y)) := by
  have := isCNL_of_isArtinianRing R
  have := hY
  have pt : IsLocPt (.std F A) S (σ.𝒜.P.map Y) := σ.isLocPt.map Y.toRingHom
  refine ⟨⟨S.set, S, σ, S.isLevel.finite, fun _ a _ => a, subset_rfl, subset_rfl, fun w _ _ x => x.2, pt, ht, ?_⟩⟩
  intro F' T _ _ ι _ G h m e _ s hs yL hl hP sL hsL
  rw [← (σ.existsUnique_hom pt).unique ⟨hY, rfl⟩ ⟨hl, hP⟩]
  exact eq_of_mem_ideal σ Y hc ht (hs.iff.1 hsL)

theorem stage_step (H : Hyp Th n) (σ : Site Th n A S) (hc : Mode Th n c) {Y : σ.𝒜.A →ₐ[O] R} (hcR : (c : R) = 0)
    {B : F.Lev} {F₁ F₂ : Fld E} {Q₁ : GPt F₁ (n + 1) R} {Q₂ : GPt F₂ (n + 1) R} {ψ : F₁.G → ZMod p}
    (lay : Layer S 0 F₁) (lay₂ : Layer S 0 F₂) (st : Stage σ c Y B F₁ Q₁)
    (rs : ResStep A ψ Q₁ Q₂) {le₂ : F₂ ≤ F} (pt₂ : IsLocPt (.std F₂ A) (S.above le₂) Q₂)
    (hB : ∀ w ∈ B, w ∉ S → w.Unram F.G F₂.G) : Nonempty (Stage σ c Y B F₂ Q₂) := by
  have := isCNL_of_isArtinianRing R
  have h := rs.step
  obtain ⟨U₀, dU₀, mU₀⟩ := h.exists_level
  obtain ⟨add, cont, unr⟩ := U₀.mem_homs_zmod.1 mU₀
  have stB : IsStable F₁.G (B.set \ S.set) := fun g hg w hw =>
    ⟨(B.smul_mem_iff (lay.le hg)).2 hw.1, fun a => hw.2 ((S.smul_mem_iff (lay.le hg)).1 a)⟩
  let V : F₁.Lev := ⟨st.L.set ∪ (U₀.set \ (B.set \ S.set)), st.L.isLevel.union (U₀.isLevel.toIsPrimeSet.diff stB)⟩
  have lV : st.L ≤ V := fun _ a => .inl a
  have dL : st.L.IsDeep := st.τ.Γ.ready.deep
  have dV : V.IsDeep := fun w hw => hw.elim (dL w) fun a => dU₀ w a.1
  have avV : ∀ w ∈ V, w ∈ B → w ∈ S := fun w hw hb =>
    hw.elim (fun a => st.avoid w (st.sub a) hb) fun a => not_not.1 fun ns => a.2 ⟨hb, ns⟩
  have mV : ψ ∈ V.homs (ZMod p) := V.mem_homs_zmod.2 ⟨add, cont, fun w hw g hg => by
    by_cases a : w ∈ U₀
    · have b : w ∈ B ∧ w ∉ S := not_not.1 fun k => hw (.inr ⟨a, k⟩)
      exact (h.ker g).1 (hB w b.1 b.2 ⟨hg, lay.le g.2⟩)
    · exact unr w a g hg⟩
  have base : F₁.IsBase (n + 2) A := st.τ.Γ.ready.base
  have fr : ∀ {K : Fld E}, {w : Place p | ∀ g : 𝔾 p, g • w ∉ B.set} ∈ BaseChange₃.fresh K :=
    fresh_avoiding B.isLevel.finite
  have fr' : ∀ {w : Place p}, (∀ g : 𝔾 p, g • w ∉ B.set) → w ∈ B → w ∈ S := fun k hb =>
    absurd hb (by simpa using k 1)
  obtain ⟨T, lT, newT, dom, τ₁, τ₂, hs, tr⟩ := exists_level_dom st.τ.Γ.ready lV dV
    (Φ := fun T => ∃ (a : Site Th n A T) (b : Site Th n A (T.above h.le)) (hs : T.HasStep (T.above h.le) ψ),
      a.Transports b hs)
    (fun W lW dW => exists_larger_level_transports H base h dW (Fld.Lev.homs_mono V lW mV)) _ fr
  have avT : ∀ w ∈ T, w ∈ B → w ∈ S := fun w hw hb =>
    (em (w ∈ V)).elim (avV w · hb) fun a => fr' (newT w hw a) hb
  obtain ⟨B₁, lB₁, new₁, sym₁⟩ := τ₁.exists_isSym_form H _ fr
  obtain ⟨B₂, lB₂, new₂, sym₂⟩ := τ₂.exists_isSym_form H _ fr
  have avB₁ : ∀ w ∈ B₁, w ∈ B → w ∈ S := fun w hw hb =>
    (em (w ∈ T)).elim (avT w · hb) fun a => fr' (new₁ w hw a) hb
  have avB₂ : ∀ w ∈ B₂, w ∈ B → w ∈ S := fun w hw hb =>
    (em (w ∈ T)).elim (avT w · hb) fun a => fr' (new₂ w hw a) hb
  have LT : st.L.set ⊆ T.set := fun _ a => lT (lV a)
  have ST : S.set ⊆ T.set := st.base.trans LT
  have pT : IsLocPt (.std F₁ A) T Q₁ := isLocPt_mono st.pt LT
  have pT₂ : IsLocPt (.std F₂ A) (T.above h.le) Q₂ := isLocPt_mono pt₂ ST
  have ht₂ : Q₂.t (.last n) = 0 := by rw [rs.res.t]; exact st.t
  refine ⟨⟨st.Z ∪ B₁.set ∪ B₂.set, T.above h.le, τ₂, ?_, ?_, ST, fun _ a => .inl (.inr (lB₁ a)), ?_, pT₂, ht₂, ?_⟩⟩
  · rw [Set.image_union, Set.image_union]
    exact (st.finite.union B₁.isLevel.finite).union B₂.isLevel.finite
  · rintro w ((a | a) | a) hb
    exacts [st.avoid w a hb, avB₁ w a hb, avB₂ w a hb]
  · intro w hw g hg
    have g₁ : g ∈ F₁.G := st.unram w (fun a => hw (.inl (.inl a))) hg
    exact (h.ker ⟨g, g₁⟩).2 ((T.mem_homs_zmod.1 hs.mem).2.2 w (fun a => hw (.inl (.inr (lB₁ a)))) ⟨g, g₁⟩ hg.1)
  intro F' Tf lF' lZ ι _ G hh m e g s hsym yL hl hP sL hsL
  have lF₁ : F' ≤ F₁ := lF'.trans h.le
  have sZ : st.Z ⊆ Tf.set := fun _ a => lZ (.inl (.inl a))
  have sB₁ : B₁.set ⊆ Tf.set := fun _ a => lZ (.inl (.inr a))
  have sB₂ : B₂.set ⊆ Tf.set := fun _ a => lZ (.inr a)
  have sT : T.set ⊆ Tf.set := fun _ a => sB₁ (lB₁ a)
  have o₁ := g.sites F₁ T τ₁ lay lF₁ ST sT
  have o₂ := g.sites F₂ (T.above h.le) τ₂ lay₂ lF' ST sT
  obtain ⟨s₁, hs₁, -⟩ := sym₁ hc G (fun i => heckeFam F₁ Th (hh i)) m e (g.ok H lF₁ ST lB₁ sB₁)
    (fun U τ lU lUB => (g.sites F₁ U τ lay lF₁ (fun _ a => lU (ST a)) fun _ a => sB₁ (lUB a)).1) o₁.2
  obtain ⟨s₂, hs₂, -⟩ := sym₂ hc G (fun i => heckeFam F₂ Th (hh i)) m e (g.ok H lF' ST lB₂ sB₂)
    (fun U τ lU lUB => (g.sites F₂ U τ lay₂ lF' (fun _ a => lU (ST a)) fun _ a => sB₂ (lUB a)).1) o₂.2
  obtain ⟨π, hπ, mapπ, -, lowers⟩ := dom.exists_lower H st.τ τ₁
  obtain ⟨y₀, ⟨hy₀, mapy₀⟩, -⟩ := st.τ.existsUnique_hom st.pt
  obtain ⟨y₁, ⟨hy₁, mapy₁⟩, uniq₁⟩ := τ₁.existsUnique_hom pT
  have hπs := lowers hc G (fun i => heckeFam F₁ Th (hh i)) m e (g.ok H lF₁ st.base (fun _ a => LT a) sT) o₁.1 s₁ hs₁
  have v₀ := st.value F' Tf lF₁ sZ ι G hh m e g s hsym y₀ hy₀ mapy₀ _ hπs
  have e₁ : y₀.comp π = y₁ := uniq₁ _ ⟨by
    have := hy₀; have := hπ
    exact RingHom.isLocalHom_comp y₀.toRingHom π.toRingHom, by
    refine Eq.trans ?_ mapy₀
    rw [← mapπ]; rfl⟩
  have p₁ : τ₁.IsPoint c y₁ := ⟨hy₁, hcR, by
    have : y₁ (τ₁.𝒜.P.t (.last n)) = Q₁.t (.last n) := by rw [← mapy₁]; rfl
    rw [this, st.t]⟩
  have ht' : yL (τ₂.𝒜.P.t (.last n)) = 0 := by
    have : yL (τ₂.𝒜.P.t (.last n)) = Q₂.t (.last n) := by rw [← hP]; rfl
    rw [this, ht₂]
  have pull : ∀ i, Fam.IsPull Th (heckeFam F₁ Th (hh i)) (heckeFam F₂ Th (hh i)) hs := fun i =>
    heckeFam_isPull H hs fun v hv =>
      ⟨g.vars_admissible_at_intermediate_level lF₁ ST sT i v hv, g.vars_admissible_at_intermediate_level lF' (U := T.above h.le) ST sT i v hv,
        fun x hx => lF' ((g.var i v hv).2.2 ⟨hx.1, lay.le hx.2⟩)⟩
  have v₁ := tr hc G _ _ m e (fun i a ha => lF' (g.mem i a ha)) (g.ok H lF₁ ST le_rfl sT)
    (g.ok H lF' ST le_rfl sT) pull o₁.1 o₂.1 s₁ s₂ hs₁ hs₂ y₁ yL p₁ ⟨hl, hcR, ht'⟩
    (by rw [mapy₁, hP]; exact rs)
  calc Y s = y₀ (π s₁) := v₀
    _ = y₁ s₁ := by rw [← e₁]; rfl
    _ = yL s₂ := v₁
    _ = yL sL := eq_of_mem_ideal τ₂ yL hcR ht' (hs₂.iff.1 hsL)

theorem stage_of_resTo (H : Hyp Th n) (σ : Site Th n A S) (hc : Mode Th n c) {Y : σ.𝒜.A →ₐ[O] R}
    (hY : IsLocalHom Y.toRingHom) (hcR : (c : R) = 0) (ht : Y (σ.𝒜.P.t (.last n)) = 0) (B : F.Lev)
    {F' : Fld E} {Q' : GPt F' (n + 1) R} (r : ResTo A S (σ.𝒜.P.map Y) F' Q')
    (hB : ∀ w ∈ B, w ∉ S → w.Unram F.G F'.G) : Layer S 0 F' ∧ Nonempty (Stage σ c Y B F' Q') := by
  induction r with
  | refl => exact ⟨.refl, stage_refl σ hY hcR ht B⟩
  | step r rs ov ih =>
    obtain ⟨lay, ⟨st⟩⟩ := ih fun w hw ns x hx => rs.step.le (hB w hw ns hx)
    have lay₂ := lay.step rs.step (fun w _ _ _ => .inr (by simp))
    exact ⟨lay₂, stage_step H σ hc hcR lay lay₂ st rs ov.pt hB⟩

omit [IsLocalRing R] [IsArtinianRing R] [Algebra O R] in
theorem map_fst {T : F.Lev} (τ : Site Th n A T) (Y : τ.𝒜.A → DualNumber R) :
    (τ.𝒜.P.map Y).map fst = τ.𝒜.P.map (fun a => (Y a).fst) := rfl

theorem efface (H : Hyp Th n) (σ : Site Th n A S) (hc : Mode Th n c)
    {y : σ.𝒜.A →ₐ[O] R} (hy : σ.IsPoint c y) {d : σ.𝒜.A → R} (hd : d ∈ Der y.toRingHom ∅) {V : Option (Place p)}
    (hV : IsMarked (σ.𝒜.P.map y) (σ.𝒜.P.map d) V) (B : F.Lev) :
    ∃ (F' : Fld E) (T : F.Lev), Layer S 0 F' ∧ S ≤ T ∧ (∀ w ∈ T, w ∈ B → w ∈ S) ∧ UnramOutside F.G F'.G T.set ∧
      Sees S (σ.𝒜.P.map d) V F' ∧
      ∀ {ι : Type} [Fintype ι] (G : ι → Coef p n) (h : ι → MvPolynomial (HVar p (n + 2)) ℤ) (m e : ℕ), (∀ i, (G i).IsSupportedOnFieldGroup F') →
        (∀ i, ∀ v ∈ (h i).vars, v.Ok S ∧ v.Ok T ∧ v.place.Split F.G F'.G) →
        (∀ (K : Fld E) (U : K.Lev) (τ : Site Th n A U), Layer S 0 K → F' ≤ K → S.set ⊆ U.set → U.set ⊆ T.set →
          (∀ i, τ.Ord m (heckeFam K Th (h i))) ∧ (p : τ.Γ.C) ^ e ∣ τ.form m G fun i => heckeFam K Th (h i)) →
        ∀ s, σ.IsSym e c (σ.form m G fun i => heckeFam F Th (h i)) s → d s = 0 := by
  have := dual_isLocalRing (R := R)
  have := dual_isArtinianRing (R := R)
  obtain ⟨Y, hY, eY⟩ := exists_dualHom σ hy.isLocalHom hd
  have e₁ : (σ.𝒜.P.map Y).map fst = σ.𝒜.P.map y := by
    rw [map_fst]; exact congrArg σ.𝒜.P.map (funext fun a => (eY a).1)
  have e₂ : (σ.𝒜.P.map Y).map snd = σ.𝒜.P.map d :=
    show σ.𝒜.P.map (fun a => (Y a).snd) = _ from congrArg σ.𝒜.P.map (funext fun a => (eY a).2)
  have hcD : (c : DualNumber R) = 0 := by ext <;> simp [hy.c]
  have ht : Y (σ.𝒜.P.t (.last n)) = 0 := by
    ext
    · simp [(eY _).1, hy.t]
    · simpa [(eY _).2] using congrFun hV.t (Fin.last n)
  have pt : IsLocPt (.std F A) S (σ.𝒜.P.map Y) := by
    have := hY; exact σ.isLocPt.map Y.toRingHom
  obtain ⟨F', Q', r, still, sees, unB⟩ :=
    exists_still σ.Γ.ready.base.stable σ.Γ.ready.deep pt (V := V) (by rw [e₁, e₂]; exact hV) B
  obtain ⟨lay, ⟨st⟩⟩ := stage_of_resTo H σ hc hY hcD ht B r unB
  obtain ⟨Bt, lBt, newBt, symTop⟩ := st.τ.exists_isSym_form H _ (fresh_avoiding B.isLevel.finite)
  have fin : (Place.char '' (st.Z ∪ Bt.set)).Finite := by
    rw [Set.image_union]; exact st.finite.union Bt.isLevel.finite
  let T : F.Lev := ⟨S.set ∪ primesOf F.G (st.Z ∪ Bt.set), S.isLevel.union (isPrimeSet_primesOf F.G fin)⟩
  have sub : st.Z ∪ Bt.set ⊆ T.set := fun w hw => .inr ⟨w, hw, 1, one_mem _, one_smul _ _⟩
  refine ⟨F', T, lay, fun _ a => .inl a, ?_, fun w hw x hx => st.unram w (fun a => hw (sub (.inl a))) hx, e₂ ▸ sees, ?_⟩
  · rintro _ (a | ⟨w, hw, g, hg, rfl⟩) hb
    · exact a
    rw [B.smul_mem_iff hg] at hb
    rw [S.smul_mem_iff hg]
    rcases hw with a | a
    · exact st.avoid w a hb
    · by_cases b : w ∈ st.L
      · exact st.avoid w (st.sub b) hb
      · exact absurd hb (by simpa using newBt w a b 1)
  intro ι _ G h m e hG hv hsites s hs
  have g : Good Th n A S F' T G h m e := ⟨hG, hv, hsites⟩
  have sL : st.L.set ⊆ T.set := fun _ a => sub (.inl (st.sub a))
  have sBt : Bt.set ⊆ T.set := fun _ a => sub (.inr a)
  obtain ⟨sT, hsT, blind⟩ := symTop hc G (fun i => heckeFam F' Th (h i)) m e (g.ok H le_rfl st.base lBt sBt)
    (fun U τ lU lUB => (hsites F' U τ lay le_rfl (fun _ a => lU (st.base a)) fun _ a => sBt (lUB a)).1)
    (hsites F' st.L st.τ lay le_rfl st.base sL).2
  have := isCNL_of_isArtinianRing (DualNumber R)
  obtain ⟨yL, ⟨hyL, mapL⟩, -⟩ := st.τ.existsUnique_hom st.pt
  have val := st.value F' T le_rfl (fun _ a => sub (.inl a)) ι G h m e g s hs yL hyL mapL sT hsT
  let y' : st.τ.𝒜.A →ₐ[O] R := (TrivSqZeroExt.fstHom O R R).comp yL
  have p' : st.τ.IsPoint c y' := ⟨⟨fun a ha =>
      have := hyL; IsUnit.of_map yL.toRingHom a (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 ha)⟩, hy.c, by
    have : yL (st.τ.𝒜.P.t (.last n)) = Q'.t (.last n) := congrArg (fun P : GPt F' (n + 1) (DualNumber R) => P.t (.last n)) mapL
    simp [y', this, st.t]⟩
  have d' : (fun a => (yL a).snd) ∈ Der y'.toRingHom ∅ :=
    ⟨fun a b => by simp, fun a b => by simp [y']; ring, fun _ h => h.elim⟩
  have still' : Still (st.τ.𝒜.P.map y') (st.τ.𝒜.P.map fun a => (yL a).snd) := by
    have k₁ : (st.τ.𝒜.P.map yL).map fst = Q'.map fst := congrArg (fun P : GPt F' (n + 1) (DualNumber R) => P.map fst) mapL
    have k₂ : (st.τ.𝒜.P.map yL).map snd = Q'.map snd := congrArg (fun P : GPt F' (n + 1) (DualNumber R) => P.map snd) mapL
    rw [← k₁, ← k₂] at still
    exact still
  have := blind y' p' _ d' still'
  rw [← (eY s).2, val]
  exact this

end ArtinAllFieldsProofs.EffacementAlongTower
