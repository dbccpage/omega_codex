import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Divisors
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Series

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity
open IntermediateField WithZero Module

variable (k : Type*) {F : Type*} [Field k] [Field F] [Algebra k F]

open Classical in
def derivative (x : F) : Derivation k F F := if h : ∃ D : Derivation k F F, D x = 1 then h.choose else 0

variable {k} [CharZero k] [IsFunctionField k F] {x : F}

omit [IsFunctionField k F] in
theorem derivation_eq_zero_of_isAlgebraic (D : Derivation k F F) (hx : IsAlgebraic k x) : D x = 0 := by
  have h := (minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval k x)
  simpa [h] using (D.map_aeval (minpoly k x) x).symm

omit [IsFunctionField k F] in
theorem derivative_of_isAlgebraic (hx : IsAlgebraic k x) : derivative k x = 0 := by
  simp [derivative, derivation_eq_zero_of_isAlgebraic _ hx]

open Polynomial KaehlerDifferential algebraAdjoinAdjoin in
theorem exists_kaehlerEquiv (hx : Transcendental k x) : ∃ e : Ω[F⁄k] ≃ₗ[F] F, e (D k F x) = 1 := by
  have := IsFunctionField.finiteDimensional_adjoin hx
  let A := Algebra.adjoin k {x}
  have : Algebra.FormallyEtale k⟮x⟯ F := .of_isSeparable _ _
  have : Algebra.FormallyEtale A k⟮x⟯ := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallyEtale A F := .comp A k⟮x⟯ F
  let e := algEquivOfTranscendental k x hx
  let : Algebra k[X] F := (aeval x).toRingHom.toAlgebra
  let : Algebra k[X] A := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k k[X] F := .of_algHom (aeval x)
  have : IsScalarTower k[X] A F := .of_algebraMap_eq fun f => by simp [RingHom.algebraMap_toAlgebra, e]
  have : Algebra.FormallyEtale k[X] A := .of_equiv (.ofBijective (Algebra.ofId _ _) e.bijective)
  have : Algebra.FormallyEtale k[X] F := .comp k[X] A F
  refine ⟨(tensorKaehlerEquivOfFormallyEtale k k[X] F).symm ≪≫ₗ
    (polynomialEquiv k).baseChange _ F _ _ ≪≫ₗ TensorProduct.AlgebraTensorModule.rid _ _ _, ?_⟩
  have h := tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k k[X] F X
  rw [show algebraMap k[X] F X = x from aeval_X x] at h
  simp [h]

theorem derivative_self (hx : Transcendental k x) : derivative k x x = 1 := by
  obtain ⟨e, he⟩ := exists_kaehlerEquiv hx
  have h : ∃ D : Derivation k F F, D x = 1 := ⟨e.compDer (KaehlerDifferential.D k F), he⟩
  simpa only [derivative, h, ↓reduceDIte] using h.choose_spec

theorem derivation_apply {M : Type*} [AddCommGroup M] [Module F M] [Module k M] [IsScalarTower k F M]
    (D : Derivation k F M) (hx : Transcendental k x) (f : F) : D f = derivative k x f • D x := by
  obtain ⟨e, he⟩ := exists_kaehlerEquiv hx
  obtain ⟨c, hc⟩ : ∃ c : F, KaehlerDifferential.D k F f = c • KaehlerDifferential.D k F x :=
    ⟨e (KaehlerDifferential.D k F f), e.injective (by simp [he])⟩
  obtain rfl : derivative k x f = c := by
    simpa [derivative_self hx] using congrArg (derivative k x).liftKaehlerDifferential hc
  simpa using congrArg D.liftKaehlerDifferential hc

theorem derivative_mul_derivative (hx : Transcendental k x) (y f : F) :
    derivative k x f * derivative k y x = derivative k y f :=
  (derivation_apply (derivative k y) hx f).symm

theorem derivative_ne_zero_iff (hx : Transcendental k x) {f : F} :
    derivative k x f ≠ 0 ↔ Transcendental k f :=
  ⟨mt (derivation_eq_zero_of_isAlgebraic _), fun hf =>
    left_ne_zero_of_mul_eq_one ((derivative_mul_derivative hx f f).trans (derivative_self hf))⟩

theorem derivation_map {L : Type*} [CommRing L] (φ : F →+* L) (δ : L →+ L)
    (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b) (hφ : ∀ c, δ (φ (algebraMap k F c)) = 0)
    (hx : Transcendental k x) (f : F) : δ (φ f) = φ (derivative k x f) * δ (φ x) := by
  algebraize [φ, φ.comp (algebraMap k F)]
  refine derivation_apply (M := L) (.mk' ⟨⟨fun f => δ (φ f), by simp⟩, ?_⟩ ?_) hx f
  · simp [Algebra.smul_def, hδ, hφ, RingHom.algebraMap_toAlgebra]
  · simp [Algebra.smul_def, hδ, RingHom.algebraMap_toAlgebra, add_comm, mul_comm]

theorem map_derivative {E : Type*} [Field E] [Algebra k E] [IsFunctionField k E] (φ : F →ₐ[k] E)
    (x f : F) : φ (derivative k x f) = derivative k (φ x) (φ f) := by
  by_cases hx : IsAlgebraic k x
  · simp [derivative_of_isAlgebraic hx, derivative_of_isAlgebraic (hx.algHom φ)]
  · simpa [derivative_self (mt (isAlgebraic_algHom_iff φ φ.injective).1 hx)] using
      (derivation_map (φ : F →+* E) (derivative k (φ x)) (by simp [add_comm, mul_comm]) (by simp)
        hx f).symm

theorem laurent_derivative_map {𝕜 : Type*} [Field 𝕜] {ι : k →+* 𝕜} (φ : F →+* LaurentSeries 𝕜)
    (hφ : ∀ c, φ (algebraMap k F c) = HahnSeries.C (ι c)) (hx : Transcendental k x) (f : F) :
    LaurentSeries.derivative 𝕜 (φ f) = φ (derivative k x f) * LaurentSeries.derivative 𝕜 (φ x) :=
  derivation_map φ (LaurentSeries.derivative 𝕜).toAddMonoidHom laurent_derivative_mul
    (by simp [hφ]) hx f

omit [CharZero k] in
theorem Place.order_map (v : Place k F) {𝕜 : Type*} [Field 𝕜] (φ : F →+* LaurentSeries 𝕜)
    (hφ : ∀ f ∈ v.ring, 0 ≤ (φ f).order) {t : F} (ht : v.ord t = 1) (f : F) :
    (φ f).order = v.ord f * (φ t).order := by
  wlog h : v.ord f ≤ 0 generalizing f
  · simpa [laurent_order_inv] using this f⁻¹ (by rw [v.ord_inv]; omega)
  obtain rfl | hf := eq_or_ne f 0
  · simp [v.ord_zero]
  obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat h
  have h0 : t ^ n ≠ 0 := pow_ne_zero _ (v.ne_zero_of_ord_ne_zero (ht ▸ one_ne_zero))
  have hu : v.ord (f * t ^ n) = 0 := by simp [v.ord_mul hf h0, hn, ht]
  have h₁ := hφ _ (v.ord_nonneg_iff.1 hu.ge)
  have h₂ := hφ (f * t ^ n)⁻¹ (v.ord_nonneg_iff.1 (by rw [v.ord_inv, hu, neg_zero]))
  rw [map_inv₀, laurent_order_inv] at h₂
  rw [map_mul, HahnSeries.order_mul ((map_ne_zero φ).2 hf) ((map_ne_zero φ).2 h0), map_pow,
    HahnSeries.order_pow, nsmul_eq_mul] at h₁ h₂
  rw [hn]
  linarith

variable [IsAlgClosed k]

omit [CharZero k] in
theorem Place.exists_expansion (v : Place k F) {t : F} (ht : v.ord t = 1) :
    ∃ φ : F →+* LaurentSeries k, (∀ c, φ (algebraMap k F c) = HahnSeries.C c) ∧
      φ t = HahnSeries.single 1 1 ∧ ∀ f, (φ f).order = v.ord f := by
  lift t to v.ring using v.ord_nonneg_iff.1 (by omega)
  have h0 : t ≠ 0 := by rintro rfl; simp [v.ord_zero] at ht
  have dvd {a b : v.ring} (ha : a ≠ 0) (hb : b ≠ 0) : a ∣ b ↔ v.ord a ≤ v.ord b := by
    have h : v.valuation.Integers v.ring := ⟨Subtype.val_injective,
      fun f => v.valuation_le_one_iff.2 f.2, fun f hf => ⟨⟨f, v.valuation_le_one_iff.1 hf⟩, rfl⟩⟩
    rw [h.dvd_iff_le, v.valuation_eq_exp (by simpa), v.valuation_eq_exp (by simpa), exp_le_exp]
    exact neg_le_neg_iff
  let ι : k →+* v.ring := (algebraMap k F).codRestrict v.ring v.algebraMap_mem
  obtain ⟨ψ, hc, hX⟩ := exists_taylorExpansion ι h0
    (by rw [isUnit_iff_dvd_one, dvd h0 one_ne_zero, ht]; simp [Place.ord]) fun f => by
      obtain ⟨c, hc : v.valuation (f - ι c : v.ring) < exp 0, -⟩ := v.existsUnique_value f.2
      suffices t ∣ f - ι c from ⟨c, this.imp fun _ => eq_add_of_sub_eq'⟩
      obtain h | h := eq_or_ne (f - ι c) 0
      · simp [h]
      rw [v.valuation_eq_exp (Subtype.val_injective.ne h), exp_lt_exp] at hc
      exact (dvd h0 h).2 (by omega)
  have inj : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun f hf => by
    by_contra h
    simpa [hf, hX] using map_dvd ψ ((dvd h (pow_ne_zero (v.ord f).toNat h0)).2 (by simp [ht]))
  obtain ⟨φ, hφ⟩ : ∃ φ : F →+* LaurentSeries k, ∀ f : v.ring, φ f = ψ f :=
    ⟨_, IsFractionRing.lift_algebraMap (g := (HahnSeries.ofPowerSeries ℤ k).comp ψ)
      (HahnSeries.ofPowerSeries_injective.comp inj)⟩
  refine ⟨φ, fun c => (hφ (ι c)).trans (by simp [hc]), by simp [hφ, hX], fun f => ?_⟩
  simpa [hφ, hX] using v.order_map φ (fun f hf => hφ ⟨f, hf⟩ ▸ laurent_order_coe_nonneg _) ht f

theorem Place.exists_expansion_derivative (v : Place k F) {t : F} (ht : v.ord t = 1) :
    ∃ φ : F →+* LaurentSeries k, (∀ c, φ (algebraMap k F c) = HahnSeries.C c) ∧
      (∀ f, φ (derivative k t f) = LaurentSeries.derivative k (φ f)) ∧
      ∀ f, (φ f).order = v.ord f := by
  obtain ⟨φ, hc, hX, ho⟩ := v.exists_expansion ht
  refine ⟨φ, hc, fun f => ?_, ho⟩
  rw [laurent_derivative_map (ι := .id k) φ hc (v.transcendental_of_ord_ne_zero (ht ▸ one_ne_zero))]
  simp [hX]

theorem Place.derivative_mem (v : Place k F) {t f : F} (ht : v.ord t = 1) (hf : f ∈ v.ring) :
    derivative k t f ∈ v.ring := by
  obtain ⟨φ, -, hd, ho⟩ := v.exists_expansion_derivative ht
  rw [← v.ord_nonneg_iff, ← ho] at hf ⊢
  exact hd f ▸ laurent_order_derivative_nonneg hf

theorem Place.ord_derivative (v : Place k F) {t f : F} (ht : v.ord t = 1) (hf : v.ord f ≠ 0) :
    v.ord (derivative k t f) = v.ord f - 1 := by
  obtain ⟨φ, -, hd, ho⟩ := v.exists_expansion_derivative ht
  rw [← ho, hd, laurent_order_derivative (ho f ▸ hf), ho]

omit [IsAlgClosed k] in
theorem Place.ord_derivative_add_ord_derivative (v : Place k F) {y f : F} (hx : Transcendental k x)
    (hy : Transcendental k y) (hf : Transcendental k f) :
    v.ord (derivative k x f) + v.ord (derivative k y x) = v.ord (derivative k y f) := by
  rw [← v.ord_mul ((derivative_ne_zero_iff hx).2 hf) ((derivative_ne_zero_iff hy).2 hx),
    derivative_mul_derivative hx]

theorem Place.derivation_mem_of_mapsTo (v : Place k F) {D : Derivation k F F} {A : Set F}
    (hA : A ⊆ v.ring) (hD : Set.MapsTo D A A) {t b : F} (ht : v.ord t = 1) (hb : b ∈ A)
    (hb0 : b ≠ 0) (htb : t * b ∈ A) : D t ∈ v.ring := by
  by_contra h
  have h0 : D t ≠ 0 := fun h0 => h (h0 ▸ zero_mem _)
  have tr := v.transcendental_of_ord_ne_zero (ht ▸ one_ne_zero)
  rw [← v.ord_nonneg_iff] at h
  have dvd (f : F) (hf : f ∈ A) : 1 - v.ord (D t) ∣ v.ord f := by
    induction hn : (v.ord f).toNat using Nat.strong_induction_on generalizing f with | _ n ih
    obtain hf0 | hf0 := (v.ord_nonneg_iff.2 (hA hf)).eq_or_lt'
    · simp [hf0]
    have e : v.ord (D f) = v.ord f - (1 - v.ord (D t)) := by
      rw [derivation_apply D tr f, smul_eq_mul, v.ord_mul ((derivative_ne_zero_iff tr).2
        (v.transcendental_of_ord_ne_zero hf0.ne')) h0, v.ord_derivative ht hf0.ne']
      ring
    exact dvd_sub_self_right.1 (e ▸ ih _ (by omega) _ (hD hf) rfl)
  have := (dvd _ htb).sub (dvd b hb)
  rw [v.ord_mul (by rintro rfl; simp at h0) hb0, add_sub_cancel_right, ht] at this
  have := Int.le_of_dvd one_pos this
  omega

theorem eventually_derivation_mem (D : Derivation k F F) :
    ∀ᶠ v : Place k F in .cofinite, ∀ t, v.ord t = 1 → D t ∈ v.ring := by
  obtain ⟨s, _⟩ := ((isFunctionField_iff k F).1 ‹_›).1
  let A := Algebra.adjoin k (s : Set F)
  let S := (IsUnit.submonoid F).comap (algebraMap A F)
  obtain ⟨⟨h, hu : IsUnit (h : F)⟩, hh⟩ := IsLocalization.exist_integer_multiples S s D
  have hD : Set.MapsTo ((h : F) • D : Derivation k F F) A A := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨a, ha⟩ := hh f hf
      exact Set.mem_of_eq_of_mem ha.symm a.2
    | algebraMap c => simp
    | add a b _ _ ha hb => rw [map_add]; exact A.add_mem ha hb
    | mul a b ha hb ha' hb' =>
      rw [Derivation.leibniz]
      exact A.add_mem (A.mul_mem ha hb') (A.mul_mem hb ha')
  have mem (f : F) : ∀ᶠ v : Place k F in .cofinite, f ∈ v.ring :=
    (Filter.eventually_cofinite.2 (Place.finite_ord_ne_zero k f)).mono fun v h =>
      v.ord_nonneg_iff.1 h.ge
  filter_upwards [s.eventually_all.2 fun f _ => mem f, mem (h : F)⁻¹] with v hs hv t ht
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj S t
  have hA : A ≤ ⟨v.ring.toSubsemiring, v.algebraMap_mem⟩ := Algebra.adjoin_le hs
  have := v.derivation_mem_of_mapsTo hA hD ht b.1.2 (IsUnit.ne_zero b.2) (Set.mem_of_eq_of_mem hab a.2)
  simpa [hu.ne_zero] using mul_mem hv this

variable (k) in
theorem exists_canonicalDivisor (x : F) :
    ∃ K : Divisor k F, ∀ (v : Place k F) (t : F), v.ord t = 1 → K v = v.ord (derivative k t x) := by
  by_cases hx : IsAlgebraic k x
  · exact ⟨0, by simp [derivation_eq_zero_of_isAlgebraic _ hx, Place.ord_zero]⟩
  choose t ht using Place.exists_ord_eq_one (k := k) (F := F)
  have tr (v : Place k F) := v.transcendental_of_ord_ne_zero (ht v ▸ one_ne_zero)
  have fin : ∀ᶠ v : Place k F in .cofinite, v.ord (derivative k (t v) x) = 0 := by
    filter_upwards [eventually_derivation_mem (derivative k x),
      Filter.eventually_cofinite.2 (Place.finite_ord_ne_zero k x)] with v hD hv
    have h₁ := v.ord_nonneg_iff.2 (hD _ (ht v))
    have h₂ := v.ord_nonneg_iff.2 (v.derivative_mem (ht v) (v.ord_nonneg_iff.1 hv.ge))
    have h₃ := v.ord_derivative_add_ord_derivative hx (tr v) (tr v)
    rw [v.ord_derivative (f := t v) (ht v) (ht v ▸ one_ne_zero), ht] at h₃
    omega
  refine ⟨.ofSupportFinite (fun v => v.ord (derivative k (t v) x)) fin, fun v s hs => ?_⟩
  change v.ord _ = _
  simp [← v.ord_derivative_add_ord_derivative (tr v)
    (v.transcendental_of_ord_ne_zero (ne_zero_of_eq_one hs)) hx, v.ord_derivative hs, ht]

variable (k) in
def canonicalDivisor (x : F) : Divisor k F := (exists_canonicalDivisor k x).choose

theorem canonicalDivisor_apply (x : F) {v : Place k F} {t : F} (ht : v.ord t = 1) :
    canonicalDivisor k x v = v.ord (derivative k t x) := (exists_canonicalDivisor k x).choose_spec v t ht

theorem canonicalDivisor_apply_of_ord_ne_zero {v : Place k F} (c : k)
    (h : v.ord (x - algebraMap k F c) ≠ 0) :
    canonicalDivisor k x v = v.ord (x - algebraMap k F c) - 1 := by
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  simp [canonicalDivisor_apply x ht, ← v.ord_derivative ht h]

theorem canonicalDivisor_eq {y : F} (hx : Transcendental k x) (hy : Transcendental k y) :
    canonicalDivisor k y = canonicalDivisor k x + principalDivisor k (derivative k x y) := by
  ext v
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  simp [canonicalDivisor_apply _ ht, add_comm,
    ← v.ord_derivative_add_ord_derivative hx (v.transcendental_of_ord_ne_zero (ht ▸ one_ne_zero)) hy]

theorem canonicalDivisor_map {E : Type*} [Field E] [Algebra k E] [IsFunctionField k E] (φ : F →ₐ[k] E)
    (hx : Transcendental k x) (w : Place k E) :
    canonicalDivisor k (φ x) w + 1 = w.ramificationIndex φ * (canonicalDivisor k x (w.comap φ) + 1) := by
  obtain ⟨t, ht⟩ := (w.comap φ).exists_ord_eq_one
  obtain ⟨s, hs⟩ := w.exists_ord_eq_one
  have h : w.ord (φ t) ≠ 0 := by simpa [w.ord_map, ht] using (w.ramificationIndex_pos φ).ne'
  rw [canonicalDivisor_eq (w.transcendental_of_ord_ne_zero h)
    (mt (isAlgebraic_algHom_iff φ φ.injective).1 hx), Finsupp.add_apply, principalDivisor_apply,
    canonicalDivisor_apply _ hs, canonicalDivisor_apply _ ht, w.ord_derivative hs h, ← map_derivative,
    w.ord_map, w.ord_map, ht]
  ring

theorem mem_sections_smul_canonicalDivisor (hx : Transcendental k x) {m : ℕ} {u : F} :
    u ∈ sections (m • canonicalDivisor k x) ↔
      ∀ (v : Place k F) (t : F), v.ord t = 1 → u * derivative k t x ^ m ∈ v.ring := by
  obtain rfl | hu := eq_or_ne u 0
  · simp
  have h (v : Place k F) (t : F) (ht : v.ord t = 1) :
      u * derivative k t x ^ m ∈ v.ring ↔ 0 ≤ v.ord u + m * canonicalDivisor k x v := by
    have h0 := (derivative_ne_zero_iff (v.transcendental_of_ord_ne_zero (ht ▸ one_ne_zero))).2 hx
    rw [← v.ord_nonneg_iff, v.ord_mul hu (pow_ne_zero m h0), v.ord_pow, canonicalDivisor_apply x ht]
  simp +contextual [mem_sections, hu, h, ← exists_imp, Place.exists_ord_eq_one, -forall_exists_index]

variable (k F) in
def genus : ℕ :=
  finrank k (sections (canonicalDivisor k (IsFunctionField.exists_transcendental (k := k) (F := F)).choose))

theorem finrank_sections_canonicalDivisor (hx : Transcendental k x) :
    finrank k (sections (canonicalDivisor k x)) = genus k F := by
  rw [genus, canonicalDivisor_eq hx IsFunctionField.exists_transcendental.choose_spec.1,
    finrank_sections_add_principalDivisor]

end MainClauses.AnabelianReciprocity.Forms.Rigidity
