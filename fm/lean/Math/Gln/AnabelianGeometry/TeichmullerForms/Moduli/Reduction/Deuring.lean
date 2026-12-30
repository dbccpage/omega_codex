import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Gauss
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Laurent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
open Rigidity Module WithZero IntermediateField
open Finsupp (single mapDomain)

theorem finrank_map_add_finrank_inf {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (δ : V →ₗ[K] W) (U : Submodule K V) [FiniteDimensional K U] :
    finrank K (U.map δ) + finrank K ↥(U ⊓ LinearMap.ker δ) = finrank K U := by
  rw [← (δ ∘ₗ U.subtype).finrank_range_add_finrank_ker, LinearMap.range_comp, U.range_subtype, LinearMap.ker_comp,
    ← U.map_comap_subtype, U.finrank_map_subtype_eq]

section divisors
variable {k E : Type} [Field k] [Field E] [Algebra k E] {D D' : Divisor k E}

theorem eq_of_degree_le (h : D ≤ D') (e : D'.degree ≤ D.degree) : D = D' := le_antisymm h fun v => by
  have := Divisor.degree_nonneg (D := D' - D - single v (D' v - D v)) fun w => by
    by_cases e : v = w <;> simp [e, h w]
  simp only [map_sub, Finsupp.degree_single] at this
  omega

theorem degree_le_degree (h : D ≤ D') : D.degree ≤ D'.degree := by simpa using Divisor.degree_nonneg (sub_nonneg.2 h)

variable [IsFunctionField k E] {f : E}

theorem one_mem_sections_iff : 1 ∈ sections D ↔ 0 ≤ D := by simp [mem_sections, Place.ord, Finsupp.le_def]

theorem poles_le (hD : 0 ≤ D) (hf : f ∈ sections D) : (principalDivisor k f)⁻ ≤ D := fun v => by
  rw [negPart_principalDivisor_apply]
  refine max_le ?_ (hD v)
  rcases mem_sections.1 hf with rfl | h
  · simpa [v.ord_zero] using hD v
  · have := h v; omega

theorem pow_mem_sections_nsmul (hf : f ∈ sections D) (m : ℕ) : f ^ m ∈ sections (m • D) := fun v => by
  rw [map_pow, Finsupp.smul_apply, exp_nsmul]; exact pow_le_pow_left' (hf v) m

theorem exists_le_sections [Infinite k] (U : Submodule k E) {d : ℤ} (h : ∀ f ∈ U, (principalDivisor k f)⁻.degree ≤ d) :
    ∃ D : Divisor k E, D.degree = d ∧ U ≤ sections D := by
  obtain ⟨_, ⟨f, hf, rfl⟩, hm⟩ := Int.exists_greatest_of_bdd (P := fun m => ∃ f ∈ U, (principalDivisor k f)⁻.degree = m)
    ⟨d, fun _ ⟨f, hf, e⟩ => e ▸ h f hf⟩ ⟨_, 0, zero_mem _, rfl⟩
  refine ⟨(principalDivisor k f)⁻ + single (Classical.arbitrary _) (d - (principalDivisor k f)⁻.degree), by simp,
    fun u hu => sections_mono (le_add_of_le_of_nonneg ?_ (Finsupp.single_nonneg.2 (sub_nonneg.2 (h f hf))))
      (mem_sections_negPart u)⟩
  let Z := (principalDivisor k f)⁻ ⊔ (principalDivisor k u)⁻
  have hZ (v : Place k E) : Z v = max (max (-v.ord f) 0) (max (-v.ord u) 0) := rfl
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun v : Z.support => (v.1.stalk (Z v - 1)).comap U.subtype) fun ⟨v, hv⟩ e => by
      have key {f} (hf : f ∈ U) (h : v.ord f ≠ 0) : -v.ord f ≤ Z v - 1 :=
        exp_le_exp.1 (v.valuation_eq_exp (v.ne_zero_of_ord_ne_zero h) ▸ Submodule.comap_subtype_eq_top.1 e hf)
      have := key hf; have := key hu; have := hZ v; have := Finsupp.mem_support_iff.1 hv
      omega
  have : Z ≤ (principalDivisor k w.1)⁻ := fun v => by
    by_cases hv : Z v = 0
    · exact hv.trans_le le_sup_right
    have := mt (Place.mem_stalk_of_le (v := v) (f := w.1) (n := Z v - 1)) (hw ⟨v, Finsupp.mem_support_iff.2 hv⟩)
    rw [negPart_principalDivisor_apply]; omega
  rw [eq_of_degree_le (le_sup_left.trans this) (hm _ ⟨w, w.2, rfl⟩)]
  exact le_sup_right.trans this

end divisors

variable {k : Type} [Field k]

structure ConstantReduction (T : Trait k) (F E : Type) [Field F] [Algebra T.K F] [Field E] [Algebra k E] where
  ring : ValuationSubring F
  reduce : ring →+* E
  surjective : Function.Surjective reduce
  reduce_const : ∀ a : T.O, ∃ h : algebraMap T.K F (algebraMap T.O T.K a) ∈ ring,
    reduce ⟨_, h⟩ = algebraMap k E (T.special a)

namespace ConstantReduction
variable {T : Trait k} {F E : Type} [Field F] [Algebra T.K F] [Field E] [Algebra k E] (r : ConstantReduction T F E)
  {f u : F} {f₀ u₀ : E}

def Maps (f : F) (f₀ : E) : Prop := ∃ h : f ∈ r.ring, r.reduce ⟨f, h⟩ = f₀

theorem maps_const (c : T.O) : r.Maps (algebraMap T.K F (algebraMap T.O T.K c)) (algebraMap k E (T.special c)) :=
  r.reduce_const c

theorem maps_zero : r.Maps 0 0 := by simpa using r.maps_const 0

theorem maps_one : r.Maps 1 1 := by simpa using r.maps_const 1

theorem exists_lift (f₀ : E) : ∃ f, r.Maps f f₀ := let ⟨f, e⟩ := r.surjective f₀; ⟨f, f.2, e⟩

theorem exists_maps (h : r.ring.valuation f ≤ 1) : ∃ f₀, r.Maps f f₀ := ⟨_, r.ring.mem_of_valuation_le_one f h, rfl⟩

namespace Maps
variable {r}

theorem add : r.Maps f f₀ → r.Maps u u₀ → r.Maps (f + u) (f₀ + u₀)
  | ⟨a, e⟩, ⟨b, e'⟩ => ⟨add_mem a b, e ▸ e' ▸ r.reduce.map_add ⟨f, a⟩ ⟨u, b⟩⟩

theorem sub : r.Maps f f₀ → r.Maps u u₀ → r.Maps (f - u) (f₀ - u₀)
  | ⟨a, e⟩, ⟨b, e'⟩ => ⟨sub_mem a b, e ▸ e' ▸ r.reduce.map_sub ⟨f, a⟩ ⟨u, b⟩⟩

theorem mul : r.Maps f f₀ → r.Maps u u₀ → r.Maps (f * u) (f₀ * u₀)
  | ⟨a, e⟩, ⟨b, e'⟩ => ⟨mul_mem a b, e ▸ e' ▸ r.reduce.map_mul ⟨f, a⟩ ⟨u, b⟩⟩

theorem pow : r.Maps f f₀ → ∀ m : ℕ, r.Maps (f ^ m) (f₀ ^ m)
  | ⟨a, e⟩, m => ⟨pow_mem a m, e ▸ r.reduce.map_pow ⟨f, a⟩ m⟩

theorem sum {ι : Type} (s : Finset ι) {f : ι → F} {f₀ : ι → E} (h : ∀ i, r.Maps (f i) (f₀ i)) :
    r.Maps (∑ i ∈ s, f i) (∑ i ∈ s, f₀ i) := Finset.sum_hom_rel r.maps_zero fun i _ _ => (h i).add

theorem smul (h : r.Maps f f₀) (c : T.O) : r.Maps (algebraMap T.O T.K c • f) (T.special c • f₀) := by
  simpa only [Algebra.smul_def] using (r.maps_const c).mul h

theorem smul_field (h : r.Maps f f₀) (c : k) : r.Maps (algebraMap k T.K c • f) (c • f₀) := by
  simpa [← IsScalarTower.algebraMap_apply] using h.smul (algebraMap k _ c)

theorem unique (h : r.Maps f f₀) (h' : r.Maps f u₀) : f₀ = u₀ := h.2.symm.trans h'.2

theorem le_one (h : r.Maps f f₀) : r.ring.valuation f ≤ 1 := r.ring.valuation_le_one ⟨f, h.1⟩

theorem lt_one_iff (h : r.Maps f f₀) : r.ring.valuation f < 1 ↔ f₀ = 0 := by
  rw [← r.ring.valuation_lt_one_iff ⟨f, h.1⟩, ← IsLocalRing.ker_eq_maximalIdeal _ r.surjective, RingHom.mem_ker, h.2]

theorem eq_one (h : r.Maps f f₀) (h₀ : f₀ ≠ 0) : r.ring.valuation f = 1 := h.le_one.eq_of_not_lt (mt h.lt_one_iff.1 h₀)

theorem ne_zero (h : r.Maps f f₀) (h₀ : f₀ ≠ 0) : f ≠ 0 := fun e => h₀ (h.unique (e ▸ r.maps_zero))

theorem inv (h : r.Maps f f₀) (h₀ : f₀ ≠ 0) : r.Maps f⁻¹ f₀⁻¹ := by
  obtain ⟨u₀, hu⟩ := r.exists_maps (f := f⁻¹) (by simp [h.eq_one h₀])
  rwa [inv_eq_of_mul_eq_one_right ((h.mul hu).unique (mul_inv_cancel₀ (h.ne_zero h₀) ▸ r.maps_one))]

end Maps

theorem maps_zero_of_lt (h : r.ring.valuation f < 1) : r.Maps f 0 :=
  let ⟨_, hf⟩ := r.exists_maps h.le; hf.lt_one_iff.1 h ▸ hf

theorem isEquiv : (r.ring.valuation.comap (algebraMap T.K F)).IsEquiv T.abs := by
  refine Valuation.isEquiv_of_val_le_one fun a => ⟨fun h => not_lt.1 fun H => h.not_gt ?_, fun h => ?_⟩
  · have ha := T.abs.ne_zero_iff.1 H.ne_zero
    rw [Valuation.one_lt_val_iff _ ha] at H ⊢
    obtain ⟨c, hc⟩ := T.abs_le_one_iff.1 H.le
    rw [← hc] at H ⊢
    exact (r.maps_const c).lt_one_iff.2 (by rw [T.abs_lt_one_iff.1 H, map_zero])
  · obtain ⟨c, rfl⟩ := T.abs_le_one_iff.1 h
    exact (r.maps_const c).le_one

theorem valuation_natCast (m : ℕ) (hm : m ≠ 0) : r.ring.valuation m = 1 := by
  simpa using r.isEquiv.eq_one_iff_eq_one.2 (T.abs_natCast hm)

variable {r} in
theorem Maps.isGauss (h : r.Maps f f₀) (h₀ : Transcendental k f₀) : IsGauss T.K r.ring.valuation f :=
  .of_le h.le_one fun a => not_lt.1 fun H => by
    obtain ⟨c, rfl⟩ := T.abs_le_one_iff (a := a).1 (r.isEquiv.le_one_iff_le_one.1 <| by
      simpa using r.ring.valuation.map_sub_le h.le_one H.le)
    exact h₀ (sub_eq_zero.1 ((h.sub (r.maps_const c)).lt_one_iff.1 H) ▸ isAlgebraic_algebraMap _)

def image (U : Submodule T.K F) : Submodule k E where
  carrier := {f₀ | ∃ f ∈ U, r.Maps f f₀}
  zero_mem' := ⟨0, zero_mem _, r.maps_zero⟩
  add_mem' := fun ⟨_, a, h⟩ ⟨_, b, h'⟩ => ⟨_, add_mem a b, h.add h'⟩
  smul_mem' := fun c _ ⟨_, a, h⟩ => ⟨_, U.smul_mem _ a, h.smul_field c⟩

theorem card_le_finrank {ι : Type} [Fintype ι] {U : Submodule T.K F} [FiniteDimensional T.K U] {e : ι → E}
    (he : LinearIndependent k e) (h : ∀ i, e i ∈ r.image U) : Fintype.card ι ≤ finrank T.K U := by
  choose f hU hf using h
  refine LinearIndependent.fintype_card_le_finrank (b := fun i => (⟨f i, hU i⟩ : U))
    (.of_comp U.subtype (Fintype.linearIndependent_iff.2 fun a (ha : ∑ i, a i • f i = 0) i₀ => by_contra fun h₀ => ?_))
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => T.abs (a i)
  replace h₀ : a j ≠ 0 := fun e => h₀ (by simpa [e] using hj i₀)
  choose c hc using fun i => T.abs_le_one_iff (a := (a j)⁻¹ * a i).1 (by simpa using inv_mul_le_one_of_le₀ (hj i) zero_le)
  have := Maps.sum .univ fun i => (hf i).smul (c i)
  simp only [hc, mul_smul, ← Finset.smul_sum, ha, smul_zero] at this
  simpa [hc, h₀] using T.abs_lt_one_iff.2 (Fintype.linearIndependent_iff.1 he _ (this.unique r.maps_zero) j)

theorem finrank_le_of_le_image {U : Submodule T.K F} {M : Submodule k E} [FiniteDimensional T.K U]
    [FiniteDimensional k M] (h : M ≤ r.image U) : finrank k M ≤ finrank T.K U := by
  simpa using r.card_le_finrank ((finBasis k M).linearIndependent.map' M.subtype M.ker_subtype) fun i => h (Subtype.prop _)

variable [IsFunctionField k E]

theorem exists_isGauss : ∃ x, IsGauss T.K r.ring.valuation x :=
  let ⟨x₀, h₀, _⟩ := ‹IsFunctionField k E›
  (r.exists_lift x₀).imp fun _ h => h.isGauss h₀

variable [IsFunctionField T.K F]

theorem exists_smul_maps (hf : f ≠ 0) : ∃ (c : T.K) (f₀ : E), r.Maps (c • f) f₀ ∧ f₀ ≠ 0 :=
  let ⟨c, hc⟩ := r.exists_isGauss.choose_spec.exists_smul_eq_one hf
  let ⟨f₀, h⟩ := r.exists_maps hc.le
  ⟨c, f₀, h, mt h.lt_one_iff.2 hc.not_lt⟩

theorem finrank_le_of_image_le {U : Submodule T.K F} {M : Submodule k E} [hU : FiniteDimensional T.K U]
    [hM : FiniteDimensional k M] (h : r.image U ≤ M) : finrank T.K U ≤ finrank k M := by
  obtain ⟨x, hx⟩ := r.exists_isGauss
  have le := hx.derivative_le r.valuation_natCast
  have near := hx.exists_sub_le_derivative r.valuation_natCast
  obtain ⟨D₀, hD⟩ : ∃ D₀ : E →ₗ[k] E, ∀ {f f₀}, r.Maps f f₀ → r.Maps (derivative T.K x f) (D₀ f₀) := by
    choose s hs using r.exists_lift
    choose D₀ hD using fun f₀ => r.exists_maps ((le _).trans (hs f₀).le_one)
    have key {f f₀} (h : r.Maps f f₀) : r.Maps (derivative T.K x f) (D₀ f₀) := by
      simpa using (r.maps_zero_of_lt ((le _).trans_lt ((h.sub (hs f₀)).lt_one_iff.2 (sub_self _)))).add (hD f₀)
    exact ⟨⟨⟨D₀, fun a b => (key ((hs a).add (hs b))).unique (by simpa using (hD a).add (hD b))⟩,
      fun c a => (key ((hs a).smul_field c)).unique (by simpa using (hD a).smul_field c)⟩, key⟩
  induction hd : finrank k M using Nat.strong_induction_on generalizing U M with | _ d ih
  rcases eq_or_ne U ⊥ with rfl | h₀
  · simp
  obtain ⟨u, hu, u₀, m, h₀⟩ : ∃ u ∈ U, ∃ u₀, r.Maps u u₀ ∧ u₀ ≠ 0 :=
    let ⟨u, hu, h₀⟩ := U.exists_mem_ne_zero_of_ne_bot h₀
    let ⟨c, h⟩ := r.exists_smul_maps h₀
    ⟨_, U.smul_mem c hu, h⟩
  have h₁ := m.ne_zero h₀
  let δ := (derivative T.K x).toLinearMap ∘ₗ LinearMap.mulRight T.K u⁻¹
  let δ₀ := D₀ ∘ₗ LinearMap.mulRight k u₀⁻¹
  have := finrank_map_add_finrank_inf δ U
  have := finrank_map_add_finrank_inf δ₀ M
  have : finrank T.K ↥(U ⊓ LinearMap.ker δ) ≤ 1 := by
    refine (Submodule.finrank_mono fun f hf => Submodule.mem_span_singleton.2 ?_).trans (finrank_span_singleton h₁).le
    obtain ⟨a, ha⟩ := near (f * u⁻¹)
    rw [show derivative T.K x (f * u⁻¹) = 0 from hf.2, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at ha
    exact ⟨a, by rw [Algebra.smul_def, ← ha, inv_mul_cancel_right₀ h₁]⟩
  have : 1 ≤ finrank k ↥(M ⊓ LinearMap.ker δ₀) := Submodule.one_le_finrank_iff.2 <| (Submodule.ne_bot_iff _).2
    ⟨u₀, ⟨h ⟨u, hu, m⟩, (hD (m.mul (m.inv h₀))).unique (by simpa [h₁] using r.maps_zero)⟩, h₀⟩
  have := ih (finrank k (M.map δ₀)) (by omega) (U := U.map δ) (M := M.map δ₀) ?_ rfl
  · omega
  rintro w₀ ⟨_, ⟨f, hf, rfl⟩, hw⟩
  obtain ⟨a, ha⟩ := near (f * u⁻¹)
  obtain ⟨f₀, H⟩ := r.exists_maps (ha.trans hw.le_one)
  refine ⟨_, h ⟨_, ?_, H.mul m⟩, Maps.unique ?_ hw⟩
  · simpa [sub_mul, h₁, Algebra.smul_def] using U.sub_mem hf (U.smul_mem a hu)
  · simpa [δ, δ₀, h₀] using hD H

theorem image_eq_of_finrank_le {U : Submodule T.K F} {M : Submodule k E} [FiniteDimensional T.K U]
    [FiniteDimensional k M] (h : r.image U ≤ M) (e : finrank k M ≤ finrank T.K U) : r.image U = M :=
  have := Submodule.finiteDimensional_of_le h
  Submodule.eq_of_le_of_finrank_le h (e.trans (r.finrank_le_of_image_le le_rfl))

variable [IsAlgClosed k] {D D' : Divisor T.K F} {D₀ D₀' : Divisor k E}

variable {r} in
theorem Maps.degree_le (h : r.Maps f f₀) : (principalDivisor k f₀)⁻.degree ≤ (principalDivisor T.K f)⁻.degree := by
  have pos := Divisor.degree_nonneg (negPart_nonneg (principalDivisor T.K f))
  by_cases h₀ : Transcendental k f₀
  swap
  · simpa [show principalDivisor k f₀ = 0 from
      Finsupp.ext fun v => not_not.1 (mt v.transcendental_of_ord_ne_zero h₀)] using pos
  have := IsFunctionField.finiteDimensional_adjoin h₀
  let b := finBasis k⟮f₀⟯ E
  choose e he using fun i => r.exists_lift (b i)
  obtain ⟨Z, hZ, hb⟩ : ∃ Z : Divisor T.K F, 0 ≤ Z ∧ ∀ i, e i ∈ sections Z :=
    let ⟨Z, hZ⟩ := Finite.exists_le fun i => (principalDivisor T.K (e i))⁻
    ⟨Z ⊔ 0, le_sup_right, fun i => sections_mono ((hZ i).trans le_sup_left) (mem_sections_negPart _)⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (Z.degree + 1)
  have hp : LinearIndependent k fun j : ℕ => AdjoinSimple.gen k f₀ ^ j := .of_comp k⟮f₀⟯.val.toLinearMap <| by
    simpa [Function.comp_def] using (Polynomial.basisMonomials k).linearIndependent.map'
      (Polynomial.aeval f₀).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 h₀))
  have h₁ := r.card_le_finrank (U := sections (m • (principalDivisor T.K f)⁻ + Z))
    (linearIndependent_smul (hp.comp _ (Fin.val_injective (n := m))) b.linearIndependent) fun i =>
    ⟨_, mul_mem_sections (sections_mono (nsmul_le_nsmul_left (negPart_nonneg _) i.1.2.le)
      (pow_mem_sections_nsmul (mem_sections_negPart f) i.1)) (hb i.2), (h.pow i.1).mul (he i.2)⟩
  have h₂ := finrank_sections_le (add_nonneg (nsmul_nonneg (negPart_nonneg (principalDivisor T.K f)) m) hZ)
  rw [finrank_sections_zero, sub_zero, map_add, map_nsmul, nsmul_eq_mul] at h₂
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h₁
  rw [degree_negPart_principalDivisor h₀]
  zify at h₁ h₂
  by_contra! H
  nlinarith

variable [CharZero k]

structure IsLargePair (D : Divisor T.K F) (D₀ : Divisor k E) : Prop where
  nonneg : 0 ≤ D
  large : 2 * (genus k E : ℤ) ≤ D.degree
  degree : D₀.degree = D.degree
  le : r.image (sections D) ≤ sections D₀

theorem exists_isLargePair (h : 0 ≤ D) (hD : 2 * (genus k E : ℤ) ≤ D.degree) : ∃ D₀, r.IsLargePair D D₀ :=
  (exists_le_sections (r.image (sections D)) fun _ ⟨_, hf, m⟩ => m.degree_le.trans (degree_le_degree (poles_le h hf))).imp
    fun _ H => ⟨h, hD, H.1, H.2⟩

variable {r} (hg : genus T.K F = genus k E)
include hg

theorem IsLargePair.image_eq (h : r.IsLargePair D D₀) : r.image (sections D) = sections D₀ :=
  r.image_eq_of_finrank_le h.le <| by
    have := h.large; have := h.degree
    have := finrank_sections_of_lt (D := D); have := finrank_sections_of_lt (D := D₀)
    omega

theorem IsLargePair.sub_le (h : r.IsLargePair D D₀) (h' : r.image (sections D') ≤ sections D₀') :
    r.image (sections (D' - D)) ≤ sections (D₀' - D₀) := fun f₀ ⟨f, hf, m⟩ v => by
  obtain ⟨u₀, hu, e⟩ := exists_mem_sections_valuation_eq (h.degree ▸ h.large) v
  obtain ⟨u, hu, m'⟩ := (h.image_eq hg).ge hu
  rw [Finsupp.sub_apply, exp_sub, le_div_iff₀ exp_pos, ← e, ← map_mul]
  exact h' ⟨_, by simpa using mul_mem_sections hf hu, m.mul m'⟩ v

theorem IsLargePair.add (h : r.IsLargePair D D₀) (h' : r.IsLargePair D' D₀') : r.IsLargePair (D + D') (D₀ + D₀') := by
  obtain ⟨Z, hZ⟩ := r.exists_isLargePair (add_nonneg h.nonneg h'.nonneg)
    (by have := h.large; have := h'.large; rw [map_add]; omega)
  have := one_mem_sections_iff.1 (h'.sub_le hg (h.sub_le hg hZ.le) ⟨1, one_mem_sections_iff.2 (by simp), r.maps_one⟩)
  rw [sub_sub, sub_nonneg] at this
  rwa [eq_of_degree_le this (by simp [h.degree, h'.degree, hZ.degree])]

variable (r) in
theorem exists_specialization : ∃ s : Place T.K F → Place k E, ∀ D, r.image (sections D) ≤ sections (mapDomain s D) := by
  obtain ⟨B, B₀, hB⟩ : ∃ B B₀, r.IsLargePair B B₀ :=
    ⟨single (Classical.arbitrary _) _, r.exists_isLargePair (Finsupp.single_nonneg.2 (by omega))
      (Finsupp.degree_single _ (2 * (genus k E : ℤ))).ge⟩
  let H : AddSubgroup (Divisor T.K F × Divisor k E) :=
    { carrier := {p | ∃ B B₀, r.IsLargePair B B₀ ∧ r.IsLargePair (B + p.1) (B₀ + p.2)}
      zero_mem' := ⟨B, B₀, hB, by simpa⟩
      add_mem' := fun ⟨_, _, a, b⟩ ⟨_, _, a', b'⟩ => ⟨_, _, a.add hg a', by simpa [add_add_add_comm] using b.add hg b'⟩
      neg_mem' := fun ⟨_, _, a, b⟩ => ⟨_, _, b, by simpa⟩ }
  have (P : Place T.K F) : ∃ Q, (single P 1, single Q 1) ∈ H := by
    obtain ⟨Z, hZ⟩ := r.exists_isLargePair (D := B + single P 1) (add_nonneg hB.nonneg (by simp))
      (hB.large.trans (by simp))
    have h₁ := one_mem_sections_iff.1 (hB.sub_le hg hZ.le ⟨1, one_mem_sections_iff.2 (by simp), r.maps_one⟩)
    have h₂ : (Z - B₀).degree = 1 := by simp [hZ.degree, hB.degree]
    obtain ⟨Q, hQ⟩ := Finsupp.ne_iff.1 (show Z - B₀ ≠ 0 from fun e => by simp [e] at h₂)
    have : single Q 1 = Z - B₀ := eq_of_degree_le (fun v => by
      rcases eq_or_ne Q v with rfl | e
      · exact Finsupp.single_eq_same.trans_le ((h₁ Q).lt_of_ne' hQ)
      · simpa [e] using h₁ v) (by simp [h₂])
    exact ⟨Q, B, B₀, hB, by simpa [this]⟩
  choose s hs using this
  refine ⟨s, fun D => ?_⟩
  obtain ⟨_, _, a, b⟩ : (D, mapDomain s D) ∈ H := by
    induction D using Finsupp.induction_linear with
    | zero => exact H.zero_mem
    | add D D' h h' => rw [Finsupp.mapDomain_add, ← Prod.mk_add_mk]; exact H.add_mem h h'
    | single P m => simpa using H.zsmul_mem (hs P) m
  simpa using a.sub_le hg b.le

variable (r) in
def point : Place T.K F → Place k E := (r.exists_specialization hg).choose

theorem Maps.mem_sections (h : r.Maps f f₀) (hf : f ∈ sections D) : f₀ ∈ sections (mapDomain (r.point hg) D) :=
  (r.exists_specialization hg).choose_spec D ⟨f, hf, h⟩

variable (r) in
theorem image_sections (h : 0 ≤ D) (hD : 2 * (genus k E : ℤ) ≤ D.degree) :
    r.image (sections D) = sections (mapDomain (r.point hg) D) :=
  IsLargePair.image_eq hg ⟨h, hD, by simp, (r.exists_specialization hg).choose_spec D⟩

theorem Maps.mem_ring (h : r.Maps f f₀) {Q : Place k E} (hf : ∀ P, r.point hg P = Q → f ∈ P.ring) : f₀ ∈ Q.ring := by
  classical
  have := h.mem_sections hg (mem_sections_negPart f) Q
  rwa [Finsupp.notMem_support_iff.1 fun H => ?_, exp_zero, Q.valuation_le_one_iff] at this
  obtain ⟨P, hP, e⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support H)
  exact (mem_support_negPart_principalDivisor.1 hP).not_ge (P.ord_nonneg_iff.2 (hf P e))

variable (r) in
theorem point_surjective : Function.Surjective (r.point hg) := fun Q => by_contra fun h =>
  Q.ne_top (top_unique fun f₀ _ => (r.exists_lift f₀).choose_spec.mem_ring hg fun P e => (h ⟨P, e⟩).elim)

theorem point_smul {G : Type} [Group G] [MulSemiringAction G F] [SMulCommClass G T.K F] [MulSemiringAction G E]
    [SMulCommClass G k E] {γ : G} (h : ∀ {f f₀}, r.Maps f f₀ → r.Maps (γ • f) (γ • f₀)) (P : Place T.K F) :
    r.point hg (γ • P) = γ • r.point hg P := by_contra fun H => by
  obtain ⟨m, hm⟩ := exists_gt (2 * (genus k E : ℤ))
  obtain ⟨f₀, hf, e⟩ := exists_mem_sections_valuation_eq (D := single (r.point hg P) m) (by simp [hm.le]) (r.point hg P)
  rw [← Finsupp.mapDomain_single, ← r.image_sections hg (by simp; omega) (by simp [hm.le])] at hf
  obtain ⟨f, hf, hr⟩ := hf
  have := (h hr).mem_ring hg (Q := γ • r.point hg P) <| (MulAction.surjective γ).forall.2 fun Q hQ => by
    rw [← Place.ord_nonneg_iff, Place.smul_ord, inv_smul_smul, Place.ord_nonneg_iff, ← Place.valuation_le_one_iff]
    simpa [show P ≠ Q by rintro rfl; exact H hQ] using hf Q
  rw [← Place.ord_nonneg_iff, Place.smul_ord, inv_smul_smul, Place.ord, e, log_exp, Finsupp.single_eq_same] at this
  omega

theorem Maps.specializes {P : Place T.K F} {φ : F →+* LaurentSeries T.K} {ψ : E →+* LaurentSeries k}
    (hφ : IsExpansion P.valuation φ) (hψ : IsExpansion (r.point hg P).valuation ψ) {x : F} {x₀ : E}
    (hx : φ x = HahnSeries.single (-1) 1) (hx₀ : ψ x₀ = HahnSeries.single (-1) 1) (m : r.Maps x x₀)
    (hu : ∀ Q ≠ P, r.point hg Q = r.point hg P → Q.valuation x = 1) (h : r.Maps f f₀)
    (hf : ∀ Q ≠ P, r.point hg Q = r.point hg P → f ∈ Q.ring) : T.Specializes (φ f) (ψ f₀) := by
  have vx := hφ.valuation_eq_exp_one hx
  have h₀ : x₀ ≠ 0 := fun e => by simpa [e] using hx₀.symm
  obtain ⟨d, hd⟩ : ∃ d : ℕ, P.valuation f ≤ exp (d : ℤ) := ⟨_, le_exp_of_log_le (Int.self_le_toNat _)⟩
  have := Trait.specializes_of_taylor hφ hψ hx hx₀
    (fun f f₀ => r.Maps f f₀ ∧ ∀ Q, r.point hg Q = r.point hg P → f ∈ Q.ring) ?_
    ⟨h.mul ((m.inv h₀).pow d), fun Q hQ => Q.valuation_le_one_iff.1 ?_⟩
  · have := this.mul ((hx ▸ hx₀ ▸ Trait.specializes_single (T := T) (-1)).pow d)
    simpa [h₀, m.ne_zero h₀] using this
  · rintro f f₀ ⟨h, hf⟩
    have h₁ := P.valuation_le_one_iff.2 (hf P rfl)
    obtain ⟨a, ha⟩ : ∃ a, ∀ Q, r.point hg Q = r.point hg P → (f - algebraMap T.K F a) * x ∈ Q.ring := by
      refine ⟨(φ f).coeff 0, fun Q hQ => ?_⟩
      rcases eq_or_ne Q P with rfl | e
      · exact Place.mem_stalk_zero.1 (Place.mul_mem_stalk (hφ.sub_coeff_le h₁) vx.le)
      · exact mul_mem (sub_mem (hf Q hQ) (Q.algebraMap_mem _)) (Q.valuation_le_one_iff.1 (hu Q e hQ).le)
    obtain ⟨c, rfl⟩ := T.abs_le_one_iff (a := a).1 <| not_lt.1 fun H => by
      have h₂ := T.abs.ne_zero_iff.1 H.ne_zero
      have := r.maps_zero_of_lt (r.isEquiv.lt_one_iff_lt_one.2 ((T.abs.one_lt_val_iff h₂).1 H))
      have := (((this.mul h).sub r.maps_one).mul m).mem_ring hg fun Q hQ => by
        simpa [← mul_assoc, mul_sub, h₂] using mul_mem (Q.algebraMap_mem a⁻¹) (ha Q hQ)
      rw [zero_mul, zero_sub, neg_one_mul, neg_mem_iff, ← Place.valuation_le_one_iff, hψ.valuation_eq_exp_one hx₀] at this
      exact absurd this (by decide)
    exact ⟨h₁, (Place.valuation_le_one_iff _).2 (h.mem_ring hg hf), c, (h.sub (r.maps_const c)).mul m, ha⟩
  · rcases eq_or_ne Q P with rfl | e
    · simpa [vx, ← exp_nsmul] using mul_inv_le_one_of_le₀ hd zero_le
    · simpa [hu Q e hQ] using Q.valuation_le_one_iff.2 (hf Q e hQ)

end ConstantReduction
end MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
