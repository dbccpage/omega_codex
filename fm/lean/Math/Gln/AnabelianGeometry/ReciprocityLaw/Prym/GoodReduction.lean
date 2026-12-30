import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Steps
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.FundamentalGroupComparison
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalBasic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Combination
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part29
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part31
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.GoodReduction
open NumberField Weights

variable {K : Type} [Field K] {X : Extension K} {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem exists_prime (j : K →+* PadicAlgCl p) :
    ∃ 𝔓 : Ideal (𝓞 K), 𝔓.IsPrime ∧ ∀ x, x ∈ 𝔓 ↔ ‖j x‖ < 1 := by
  let v := (PadicAlgCl.valued p).v
  let f : 𝓞 K →+* v.valuationSubring :=
    (j.comp (algebraMap _ K)).codRestrict _ (Embedding.norm_le_one j)
  exact ⟨(IsLocalRing.maximalIdeal _).comap f, inferInstance, fun x => v.mem_maximalIdeal_iff⟩

theorem action_pow (C : LocalCurve X p) {γ : RingAut C.Ω} {e : X.E}
    (h : ProPGrothendieck.CurveTowers.ActsByRelation C.h γ fun x y => (y : X.E) = e * x * e⁻¹) (n : ℕ) :
    ProPGrothendieck.CurveTowers.ActsByRelation C.h (γ ^ n) fun x y => (y : X.E) = e ^ n * x * (e ^ n)⁻¹ := by
  induction n with
  | zero => exact fun a => ⟨a, fun _ => rfl, by simp⟩
  | succ n ih =>
    intro a
    obtain ⟨b, hab, hb⟩ := h a
    obtain ⟨c, hbc, hc⟩ := ih b
    refine ⟨c, fun z => ?_, hc.trans ?_⟩
    · rw [pow_succ, RingAut.mul_apply, RingAut.mul_apply, hbc, hab]
    · rw [hb]
      group

variable [NumberField K] {Y : X.Level} {v : Place K}

theorem exists_isInertia {ι : AlgebraicClosure K →+* PadicAlgCl p} (hv : Induces ι v) (r : Y.R)
    (hr : ∀ y, ‖ι y‖ ≤ 1 → ‖ι (X.proj r y) - ι y‖ < 1) :
    ∃ w : Place Y.L, w.asIdeal.LiesOver v.asIdeal ∧ IsInertia w (Y.proj r) := by
  let j := ι.comp Y.τ.toRingHom
  obtain ⟨𝔓, _, h𝔓⟩ := exists_prime j
  have hover : (𝔓.under (𝓞 Y.L)).LiesOver v.asIdeal := ⟨Ideal.ext fun x => by
    rw [hv.mem_iff, Ideal.mem_comap, Ideal.mem_comap, h𝔓, ← Y.τ.commutes]
    rfl⟩
  refine ⟨⟨𝔓.under _, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot _⟩, hover, 𝔓,
    ‹_›, ⟨rfl⟩, fun x => (h𝔓 _).2 ?_⟩
  have h := hr (Y.τ x) (Embedding.norm_le_one j x)
  rwa [← Y.proj_apply, ← map_sub, ← map_sub] at h

omit [NumberField K] in
theorem apply_conj_eq (hX : X.IsClosedSurface) (V : Y.Layer q) {O : OpenSubgroup X.Δ}
    (hO : ∀ x : X.Δ, (x : X.E) ∈ Y.R → x ∈ O) {r : Y.R} (hr : V.ρ (Y.proj r) = 1) {l : O → ℂ_[q]}
    (hl : l ∈ ProPGrothendieck.AbsoluteGenusZero.PadicComplexHoms q (∅ : Set O)) {x y : O} (hxy : y.1.1 = r * x.1.1 * (r : X.E)⁻¹) :
    l y = l x := by
  let i (z : Y.geom) : O := ⟨⟨z, z.2.2⟩, hO _ z.2.1⟩
  obtain ⟨f, hf⟩ : ∃ f : X.E → ℂ_[q], ∀ z : Y.geom, f z = l (i z) :=
    ⟨_, Subtype.val_injective.extend_apply _ fun _ => (0 : ℂ_[q])⟩
  obtain ⟨φ, hφ⟩ := V.exists_linearMap hX.isHyperbolic f
    (continuousOn_iff_continuous_domRestrict.2 <|
      (hl.1.comp (f := i) (by fun_prop)).congr fun z => (hf z).symm)
    (fun a ha b hb => (hf (⟨a, ha⟩ * ⟨b, hb⟩)).trans <|
      (hl.2.1 (i ⟨a, ha⟩) (i ⟨b, hb⟩)).trans (by rw [← hf, ← hf]))
    (by simp [Extension.cuspidal, hX.cuspGroups])
  have := Y.R.toSubgroup.quotient_finite_of_isOpen Y.R.isOpen
  obtain ⟨n, hn, -, hx⟩ :=
    Y.R.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite x.1.1
  have hpow (z : O) (hz : z.1.1 ^ n ∈ Y.R) : n • l z = φ (V.cls (z.1.1 ^ n)) := by
    have hz : z.1.1 ^ n ∈ Y.geom := ⟨hz, pow_mem z.1.2 n⟩
    rw [← hφ _ hz, hf ⟨_, hz⟩]
    exact (map_pow (MonoidHom.mk' (Multiplicative.ofAdd ∘ l) hl.2.1) z n).symm
  have hy : y.1.1 ^ n = r * x.1.1 ^ n * (r : X.E)⁻¹ := by rw [hxy, conj_pow]
  rw [← nsmul_right_inj hn.ne', hpow x hx, hpow y (hy ▸ mul_mem (mul_mem r.2 hx) (inv_mem r.2)), hy,
    V.cls_conj, hr, Units.val_one, Matrix.one_mulVec]

theorem potentiallyUnramified (C : LocalCurve X p) (hv : Induces C.ι v) (V : Y.Layer q)
    (hV : ∀ w : Place Y.L, w.asIdeal.LiesOver v.asIdeal → UnramifiedAt V.ρ w) {O : OpenSubgroup X.Δ}
    (hO : ∀ x : X.Δ, (x : X.E) ∈ Y.R → x ∈ O) {L : IntermediateField (PadicAlgCl p) C.Ω}
    (hL : ProPGrothendieck.MotivicMarkedExtensions.T1.K.IsFieldOfLayer C.h O L) : ProPGrothendieck.MotivicMarkedExtensions.T1.K.InertiaPowerFixesClasses q L := by
  obtain ⟨S, hS⟩ := C.action
  obtain ⟨hcurve, hcont, hsurj, hker, -⟩ := C.group
  obtain ⟨f, hf, hclass⟩ := ProPGrothendieck.MotivicMarkedExtensions.T1.K.exists_layer_class_eq_comp (q := q) (i := O.toSubgroup.subtype) hcurve hcont hsurj
    hker O.isOpen.isOpenEmbedding_subtypeVal hL.1 fun s => by simpa using hL.2 s
  obtain ⟨n, hn, hR⟩ : ∃ n ≠ 0, ∀ e : X.E, e ^ n ∈ Y.R := by
    have := Y.R.toSubgroup.quotient_finite_of_isOpen Y.R.isOpen
    have := Y.R.toSubgroup.finiteIndex_of_finite_quotient
    exact ⟨Y.R.toSubgroup.normalCore.index, Subgroup.FiniteIndex.index_ne_zero,
      fun e => Y.R.toSubgroup.normalCore_le (Subgroup.pow_index_mem _ e)⟩
  refine ⟨S, n, hn, fun γ σ hγσ hσ hγ l hl a b hab => ?_⟩
  obtain ⟨e, ⟨τ, hγτ, hτ⟩, he⟩ := hS γ hγ fun c => by rw [hγσ, σ.commutes]
  have hι : Function.Semiconj C.ι (X.proj e) σ := fun y =>
    (hτ y).trans ((algebraMap _ C.Ω).injective ((hγτ _).symm.trans (hγσ _)))
  obtain ⟨w, hw, hinertia⟩ := exists_isInertia hv ⟨_, hR e⟩ fun y hy => by
    rw [map_pow, AlgEquiv.coe_pow, hι.iterate_right n, ← AlgEquiv.coe_pow]
    exact ProPGrothendieck.MotivicMarkedExtensions.T1.K.norm_pow_apply_sub_lt_one hσ n _ hy
  obtain ⟨l, hl', rfl⟩ := hclass l hl
  obtain ⟨a', ha, hfa⟩ := hf a
  obtain ⟨b', hb, hfb⟩ := hf b
  obtain ⟨c, hc, hconj⟩ := action_pow C he n a'
  obtain rfl : c = b' := Subtype.ext <| AlgEquiv.ext <| (γ ^ n).surjective.forall.2 fun z => by
    rw [hc, ha, hb, hab]
  rw [← hfa, ← hfb] at hconj
  exact apply_conj_eq ⟨_, C.two_le, C.type⟩ V hO (hV w hw _ hinertia) hl' hconj

open ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K in
theorem exists_level (layers : Step.LayersExist) {g : ℕ} (hg : 2 ≤ g) (htype : X.HasType g 0) :
    ∃ (Y : X.Level) (n : ℕ), ∀ (p : ℕ) [Fact p.Prime] (C : LocalCurve X p) (v : Place K), C.g = g →
      Induces C.ι v → (∀ q : ℕ, q.Prime → (q : 𝓞 K) ∈ v.asIdeal → n < q) →
      (∀ w : Place Y.L, w.asIdeal.LiesOver v.asIdeal → w ∈ Y.goodPlaces) → C.HasGoodReduction := by
  have hX : X.IsClosedSurface := ⟨g, hg, htype⟩
  obtain ⟨l, hgl, hl⟩ := Nat.exists_infinite_primes (g + 2)
  obtain ⟨l', hgl', hl'⟩ := Nat.exists_infinite_primes (l * (g + 1) + 1)
  obtain ⟨_, _, _, hpresentation, -⟩ := htype.exists_presentation
  obtain ⟨O₀, hO₀⟩ := (k_fin hpresentation l).bddBelow
  obtain ⟨Y, hY⟩ := X.exists_level_geom O₀
  refine ⟨Y, l + l', ?_⟩
  rintro p hp C v rfl hv hlarge hgood
  have key (q : ℕ) [hq : Fact q.Prime] (hle : q ≤ l + l') (O : OpenSubgroup X.Δ) (L)
      (hO : O.toSubgroup.index ≤ l) (hL : IsFieldOfLayer C.h O L) : InertiaPowerFixesClasses q L := by
    obtain ⟨V⟩ := (layers K X hX.isHyperbolic).2 Y q
    refine potentiallyUnramified C hv V (fun w hw => ?_) (fun x hx => hO₀ hO ((hY x).1 hx)) hL
    obtain ⟨_, -, h⟩ := hgood w hw
    refine (h q V fun hqw => hle.not_gt (hlarge q hq.out ?_)).1
    rwa [hw.over, Ideal.mem_comap, map_natCast]
  have := hlarge p hp.out hv.prime_mem
  have := Fact.mk hl
  have := Fact.mk hl'
  exact g0_of tt_holds (fixed_class_statement_of_previous t1e_sq_holds) ProPGrothendieck.PlaceModelReduction.L.K.relativeDegree_all extensionAuxiliaryStatement_holds p _ _ _ _ C.h C.ne_two C.genus
    C.group l l' (by omega) (by omega) hgl hgl'
    (key l (by omega) ⊤ _ (Subgroup.index_top.trans_le hl.one_le)
      ⟨le_rfl, fun s => iff_of_true trivial fun z hz => s.1.commutes ⟨z, hz⟩⟩)
    (key l' (by omega))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.GoodReduction
