import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitForm
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitTails

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit
open IntermediateField ProPGrothendieck.MotivicMarkedExtensions.T1 Twist

namespace Twist
variable {G M : Type} [Group G] [CommMonoid M] {a b : M} {f q : ℕ}

theorem mul_eq_one_iff_of_coprime (h : f.Coprime q) (ha : a ^ f = 1) (hb : b ^ q = 1) :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  refine ⟨fun hab => ?_, fun h => by rw [h.1, h.2, one_mul]⟩
  obtain rfl : a = 1 :=
    (pow_eq_one_iff_of_coprime h).1 ⟨ha, by simpa [mul_pow, hb] using congrArg (· ^ q) hab⟩
  simpa using hab

theorem isPrimitiveRoot_mul (h : f.Coprime q) (ha : IsPrimitiveRoot a f) (hb : IsPrimitiveRoot b q) :
    IsPrimitiveRoot (a * b) (f * q) := by
  rw [ha.eq_orderOf, hb.eq_orderOf] at h ⊢
  exact (Commute.all a b).orderOf_mul_eq_mul_orderOf_of_coprime h ▸ .orderOf _

theorem exists_primitive_value (χ : G →* M) (hq : q ≠ 0) (h : ∀ u, χ u ^ q = 1) :
    ∃ f d, IsPrimitiveRoot (χ d) f ∧ ∀ u, χ u ^ f = 1 := by
  obtain ⟨⟨_, d, rfl⟩, hd⟩ := Monoid.exists_orderOf_eq_exponent (G := MonoidHom.mrange χ)
    ⟨q, hq.bot_lt, χ.mrangeRestrict_surjective.forall.2 fun u => Subtype.ext (h u)⟩
  rw [← orderOf_submonoid] at hd
  exact ⟨_, d, hd ▸ .orderOf _,
    fun u => congrArg Subtype.val (Monoid.pow_exponent_eq_one (χ.mrangeRestrict u))⟩

theorem exists_common_generator {M' : Type} [CommMonoid M'] {χ : G →* M} {ψ : G →* M'} {c d : G}
    (h : f.Coprime q) (hq : q ≠ 0) (hχ : ∀ u, χ u ^ f = 1) (hψ : ∀ u, ψ u ^ q = 1)
    (hc : IsPrimitiveRoot (χ c) f) (hd : IsPrimitiveRoot (ψ d) q) :
    ∃ u, IsPrimitiveRoot (χ u) f ∧ IsPrimitiveRoot (ψ u) q ∧ ψ u ^ f = ψ d := by
  obtain ⟨e, -, he⟩ := Nat.exists_mul_mod_eq_of_coprime 1 (h.mul_left h) hq
  have hpow : ψ (c ^ q * d ^ (f * e)) ^ f = ψ d := by
    rw [map_mul, map_pow, hψ, one_mul, map_pow, ← pow_mul, mul_right_comm,
      pow_eq_pow_of_modEq he (hψ d), pow_one]
  refine ⟨_, ?_, ⟨hψ _, fun l hl => hd.dvd_of_pow_eq_one l ?_⟩, hpow⟩
  · simpa [pow_mul, hχ] using hc.pow_of_coprime q h.symm
  · rw [← hpow, pow_right_comm, hl, one_pow]

end Twist

variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {N : Subfield X.T.KK} {O : OpenSubgroup X.P}
  {ψ θ : O.toSubgroup →* ℂ_[p]} {f q : ℕ} {γ : RingAut X.T.KK} {x t : X.T.KK}

theorem IsTame.exists_lift {η : X.P →* ℂ_[p]} (hη : IsTame η) :
    ∃ χ : X.P →* PadicAlgCl p, IsTame χ ∧ ∀ u, algebraMap _ _ (χ u) = η u := by
  obtain ⟨f, hf, hpow⟩ := hη.exists_pow_eq_one
  have : NeZero f := ⟨ne_zero_of_not_dvd hf⟩
  have hinj := (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) f
  choose i _ hi using fun u => (hω.map_of_injective hinj).eq_pow_of_pow_eq_one (hpow u)
  obtain ⟨χ, hχ⟩ : ∃ χ : X.P →* PadicAlgCl p, ∀ u, algebraMap _ _ (χ u) = η u :=
    ⟨⟨⟨fun u => ω ^ i u, hinj (by simp only [map_pow, hi, map_one])⟩,
      fun _ _ => hinj (by simp only [map_pow, hi, map_mul])⟩, fun u => (map_pow ..).trans (hi u)⟩
  exact ⟨χ, ⟨Subgroup.isOpen_mono (fun u hu => hinj (by rwa [hχ, map_one])) hη.isOpen_ker, f, hf,
    fun u => hinj (by rw [map_pow, hχ, hpow, map_one])⟩, hχ⟩

namespace KummerForm
variable (F : KummerForm X N ψ q)

theorem padic_mem (c : ℚ_[p]) : algebraMap (PadicAlgCl p) _ (algebraMap _ _ c) ∈ F.L :=
  F.finite.elim fun B hB => hB ▸ padic_mem_padicSubfield B c

theorem deck_mem (u : O.toSubgroup) : X.T.af u ∈ inertialOver p F.L :=
  ⟨(F.mem_iff u).1 u.2, fun c _ => ⟨c, X.T.lin.1 _ c, by simp⟩⟩

theorem mem_curve (hN : X.IsModelOverPadicField N) : x ∈ F.curve ↔ ∀ u, ψ u = 1 → X.T.af u x = x := by
  rw [Form.curve_eq_fixedField hN, ProPGrothendieck.tower_mem_fixedField_iff]
  exact Set.forall_mem_image

theorem apply_eq_pow (hN : X.IsModelOverPadicField N) {u d : O.toSubgroup} {i : ℕ} (h : ψ u = ψ d ^ i)
    (hx : x ∈ F.curve) : X.T.af u x = (X.T.af d ^ i) x := by
  have := (F.mem_curve hN).1 hx _ (ψ.eq_iff.1 (h.trans (map_pow ..).symm))
  rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, map_mul, map_inv, map_pow] at this
  exact (RingEquiv.symm_apply_eq _).1 this

theorem pow_deck (i : ℕ) : (X.T.af F.d ^ i) F.y = F.ζ ^ i * F.y :=
  pow_apply_of_eigenvector ((F.deck_mem F.d).1 _ F.root_mem) F.deck i

variable [NeZero q]

theorem exists_apply_root (hγ : ∀ a ∈ F.L, γ a = a) : ∃ i : ℕ, γ F.y = F.ζ ^ i * F.y := by
  obtain ⟨i, -, hi⟩ := F.root.eq_pow_of_pow_eq_one (ξ := γ F.y / F.y)
    (by rw [div_pow, ← map_pow, hγ _ F.pow_mem, div_self (pow_ne_zero _ F.ne_zero)])
  exact ⟨i, (div_eq_iff F.ne_zero).1 hi.symm⟩

theorem exists_pow (u : O.toSubgroup) : ∃ i : ℕ, ψ u = ψ F.d ^ i ∧ X.T.af u F.y = F.ζ ^ i * F.y := by
  refine (F.exists_apply_root (F.deck_mem u).1).imp fun i hi => ⟨?_, hi⟩
  rw [← map_pow, ψ.eq_iff, MonoidHom.mem_ker, F.eq_one_iff, Subgroup.coe_mul, Subgroup.coe_inv,
    Subgroup.coe_pow, map_mul, map_inv, map_pow]
  exact (RingEquiv.symm_apply_eq _).2 (hi.trans (F.pow_deck i).symm)

include F in
theorem pow_eq_one (u : O.toSubgroup) : ψ u ^ q = 1 := by
  obtain ⟨i, hi, -⟩ := F.exists_pow u
  rw [hi, pow_right_comm, F.generator.pow_eq_one, one_pow]

theorem commute (hγ : ∀ a ∈ F.L, γ a = a) (u : O.toSubgroup) (hx : x ∈ F.curve) :
    γ (X.T.af u x) = X.T.af u (γ x) := by
  have hu := (F.deck_mem u).1
  refine (Subfield.closure_le
    (t := RingHom.eqLocusField (γ * X.T.af u).toRingHom (X.T.af u * γ).toRingHom)).2 ?_ hx
  intro a ha
  change γ (X.T.af u a) = X.T.af u (γ a)
  obtain ⟨c, rfl⟩ | rfl | ha := ha
  · obtain ⟨g, hg⟩ := exists_algEquiv_constants F.padic_mem hγ
    rw [X.T.lin.1, hg, X.T.lin.1]
  · obtain ⟨i, hi⟩ := F.exists_apply_root hγ
    obtain ⟨j, hj⟩ := F.exists_apply_root hu
    simp only [hi, hj, map_mul, map_pow, hγ _ F.root_mem, hu _ F.root_mem]
    exact mul_left_comm ..
  · rw [hu a ha, hγ a ha, hu a ha]

theorem isDeck (hN : X.IsModelOverPadicField N) : IsDeck (inertialGroup F.padic_mem) F.curve (X.T.af F.d) q where
  ne_zero := NeZero.ne q
  mem := F.deck_mem F.d
  mapsTo _ hγ _ hx := (F.mem_curve hN).2 fun u hu => by
    rw [← F.commute hγ.1 u hx, (F.mem_curve hN).1 hx u hu]
  comm _ hγ _ hx a := by simpa using F.commute hγ.1 (F.d ^ a) hx
  linear := X.T.lin.1 _
  pow_apply _ hx := by simpa using (F.mem_curve hN).1 hx (F.d ^ q) (by rw [map_pow, F.pow_eq_one])

theorem exists_equivalent_conjugates (hN : X.IsModelOverPadicField N) {U : ValuationSubring X.T.KK} {n : ℕ}
    (hn : O.toSubgroup.index < n) (γ : Fin n → RingAut X.T.KK)
    (hγ : ∀ i, ∃ u, ∀ z, γ i z ∈ U ↔ X.T.af u z ∈ U) :
    ∃ i k, i ≠ k ∧ ∃ j : ℕ, ∀ x ∈ F.curve, γ i x ∈ U ↔ γ k ((X.T.af F.d ^ j) x) ∈ U := by
  choose u hu using hγ
  obtain ⟨k, i, hcoset, hne⟩ := (Function.not_injective_iff (f := fun i => (u i : X.P ⧸ O.toSubgroup))).1
    fun h => hn.not_ge ((Nat.card_fin n).ge.trans (Nat.card_le_card_of_injective _ h))
  obtain ⟨j, hj, -⟩ := F.exists_pow ⟨_, QuotientGroup.eq.1 hcoset⟩
  refine ⟨i, k, hne.symm, j, fun x hx => ?_⟩
  rw [hu, hu, ← F.apply_eq_pow hN hj hx, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]

variable {χ : X.P →* PadicAlgCl p} (hθ : ∀ u, θ u = algebraMap _ _ (χ u) * ψ u) (hfq : f.Coprime q)
  (hχ : ∀ u : O.toSubgroup, χ u ^ f = 1)
include F hθ hfq hχ

theorem twist_eq_one_iff (u : O.toSubgroup) : θ u = 1 ↔ χ u = 1 ∧ ψ u = 1 := by
  rw [hθ, mul_eq_one_iff_of_coprime hfq (by rw [← map_pow, hχ, map_one]) (F.pow_eq_one u),
    FaithfulSMul.algebraMap_eq_one_iff]

theorem exists_twist (hgood : IsGoodForm X N) (htame : IsTame χ) (hf : ¬ p ∣ f) {d : O.toSubgroup}
    (hχd : IsPrimitiveRoot (χ d) f) (hψd : IsPrimitiveRoot (ψ d) q) :
    ∃ F' : KummerForm X N θ (f * q), F'.d = d ∧ inertialOver p F'.L = inertialOver p F.L := by
  classical
  obtain ⟨t, ht₀, ht, htf⟩ :=
    hgood.descends χ F.L f htame F.le hf fun u hu => hχ ⟨u, (F.mem_iff u).2 hu⟩
  obtain ⟨B, hB⟩ := F.finite
  let L := padicSubfield p (B ∪ {t ^ f, algebraMap _ _ (χ d)})
  have hle : F.L ≤ L := hB.trans_le
    (Subfield.closure_mono (Set.union_subset_union_left _ fun _ => Finset.mem_union_left _))
  have hfix {γ} (hγ : γ ∈ inertialOver p F.L) : L ≤ γ.toRingHom.eqLocusField (.id _) := by
    refine Subfield.closure_le.2 ?_
    rintro a (ha | ⟨c, rfl⟩)
    · simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha
      obtain ha | rfl | rfl := ha
      exacts [hγ.1 a (hB.ge (Subfield.subset_closure (.inl ha))), htf γ hγ,
        apply_rootOfUnity hγ hf (hχ d)]
    · exact hγ.1 _ (F.padic_mem c)
  have hact (u : O.toSubgroup) : ∃ i : ℕ, ψ u = ψ F.d ^ i ∧
      X.T.af u (t * F.y) = algebraMap _ _ (χ u) * F.ζ ^ i * (t * F.y) :=
    (F.exists_pow u).imp fun i hi => ⟨hi.1, by rw [map_mul, ht, hi.2, Algebra.smul_def]; ring⟩
  obtain ⟨e, he, hdeck⟩ := hact d
  have hcoprime := (F.generator.pow_iff_coprime (NeZero.pos q) e).1 (he ▸ hψd)
  refine ⟨{
    L, y := t * F.y, ζ := _, d
    le := F.le.trans hle
    finite := ⟨_, rfl⟩
    mem_iff u := ⟨fun hu => hfix (F.deck_mem ⟨u, hu⟩),
      fun hu => (F.mem_iff u).2 fun a ha => hu a (hle ha)⟩
    ne_zero := mul_ne_zero ht₀ F.ne_zero
    pow_mem := ?_
    root_mem := L.mul_mem (Subfield.subset_closure (.inl (by simp))) (L.pow_mem (hle F.root_mem) e)
    root := isPrimitiveRoot_mul hfq (hχd.map_of_injective (algebraMap _ X.T.KK).injective)
      (F.root.pow_of_coprime e hcoprime)
    deck := hdeck
    generator := hθ d ▸ isPrimitiveRoot_mul hfq (hχd.map_of_injective (RingHom.injective _)) hψd
    eq_one_iff := fun u => ?_ }, rfl, (inertialOver_anti hle).antisymm fun γ hγ => ⟨hfix hγ, hγ.2⟩⟩
  · rw [mul_pow, pow_mul t, pow_mul' F.y]
    exact L.mul_mem (L.pow_mem (Subfield.subset_closure (.inl (by simp))) q)
      (L.pow_mem (hle F.pow_mem) f)
  · obtain ⟨i, hi, hu⟩ := hact u
    rw [F.twist_eq_one_iff hθ hfq hχ, hu, mul_eq_right₀ (mul_ne_zero ht₀ F.ne_zero),
      mul_eq_one_iff_of_coprime hfq (by rw [← map_pow, hχ, map_one])
        (by rw [pow_right_comm, F.root.pow_eq_one, one_pow]),
      FaithfulSMul.algebraMap_eq_one_iff, hi, F.generator.pow_eq_one_iff_dvd, F.root.pow_eq_one_iff_dvd]

theorem isTameCover (hN : X.IsModelOverPadicField N) (hf : ¬ p ∣ f) (F' : KummerForm X N θ (f * q))
    (hd : IsPrimitiveRoot (χ F'.d) f) :
    IsTameCover (inertialGroup F'.padic_mem) F.curve F'.curve (X.T.af F'.d) f q (χ F'.d) := by
  have : NeZero f := ⟨ne_zero_of_not_dvd hf⟩
  refine ⟨F'.isDeck hN, hf, hfq, fun x => ?_, hd, fun γ hγ => apply_rootOfUnity hγ hf (hχ _)⟩
  rw [F.mem_curve hN]
  refine ⟨fun hx => ⟨?_, ?_⟩, fun ⟨hx, hfixed⟩ u hu => ?_⟩
  · exact (F'.mem_curve hN).2 fun u hu => hx u ((F.twist_eq_one_iff hθ hfq hχ u).1 hu).2
  · simpa using hx (F'.d ^ q) (by rw [map_pow, F.pow_eq_one])
  · obtain ⟨i, -, hi⟩ := (F'.generator.pow (NeZero.pos _) (mul_comm f q)).eq_pow_of_pow_eq_one
      (ξ := θ u) (by rw [hθ, hu, mul_one, ← map_pow, hχ, map_one])
    rw [F'.apply_eq_pow hN ((pow_mul ..).trans hi).symm hx, pow_mul, pow_apply_of_fixed hfixed]

end KummerForm

theorem twisting : Twisting := by
  rintro p hp X N O ψ η hN hgood hη ⟨m, F, htails⟩
  obtain ⟨χ, htame, hχη⟩ := hη.exists_lift
  obtain ⟨f₀, hf₀, hpow⟩ := htame.exists_pow_eq_one
  obtain ⟨f, c, hc, hχ⟩ := exists_primitive_value (χ.comp O.toSubgroup.subtype)
    (ne_zero_of_not_dvd hf₀) fun u => hpow u
  have hf : ¬ p ∣ f := fun h => hf₀ (h.trans (hc.dvd_of_pow_eq_one _ (hpow c)))
  have hfq : f.Coprime (p ^ (m + 1)) := hp.out.coprime_pow_of_not_dvd hf
  have hθ (u) : (η.comp O.toSubgroup.subtype * ψ) u = algebraMap _ _ (χ u) * ψ u :=
    congrArg (· * ψ u) (hχη u).symm
  obtain ⟨d, hχd, hψd, hd⟩ := exists_common_generator hfq (NeZero.ne _) hχ F.pow_eq_one hc F.generator
  obtain ⟨F', rfl, hinertia⟩ := F.exists_twist hθ hfq hχ hgood htame hf hχd hψd
  have hΓ : inertialGroup F.padic_mem = inertialGroup F'.padic_mem := SetLike.ext' hinertia.symm
  rw [← hinertia] at htails
  refine ⟨_, F', tails_of_tameCover (hΓ ▸ F.isDeck hN) (F.isTameCover hθ hfq hχ hN hf F' hχd)
    (fun x hx a => ?_) (fun U hU => (hgood.splits U hU).imp (fun h γ => ?_) fun h => ?_) htails⟩
  · rw [← F.apply_eq_pow hN (u := F.d ^ a) (by rw [pow_mul, hd, map_pow]) hx]
    simp
  · have := Z.two_le_genus₂ X
    exact F.exists_equivalent_conjugates hN
      (lt_mul_of_one_lt_right O.toSubgroup.index_ne_zero_of_finite.bot_lt (by omega)) (fun i => γ i)
      fun i => h _ (inertialOver_anti F'.le (γ i).2)
  · obtain ⟨z, hz, hnear⟩ := h χ htame
    refine ⟨z, (F'.mem_curve hN).2 fun u hu => ?_, (hz _).trans (Algebra.smul_def ..), hnear⟩
    rw [hz, ((F.twist_eq_one_iff hθ hfq hχ u).1 hu).1, one_smul]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit
