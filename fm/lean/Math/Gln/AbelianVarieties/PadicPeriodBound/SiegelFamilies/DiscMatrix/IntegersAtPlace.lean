import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.ResidueDisc

open NumberField
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.S
variable {q : ℕ} [Fact q.Prime] (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (j : ℂ →+* ℂ_[q])

theorem nq : ‖(q : ℂ_[q])‖ = (q : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[q] ℂ_[q]), norm_algebraMap', Padic.norm_p]
theorem q1 : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
theorem norm_natCast_eq_one_of_not_dvd₇ {m : ℕ} (h : ¬q ∣ m) : ‖(m : ℂ_[q])‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[q] ℂ_[q]), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
  exact (Fact.out : q.Prime).coprime_iff_not_dvd.2 h
theorem int_le {x : ℂ} (h : IsIntegral ℤ x) : ‖j x‖ ≤ 1 :=
  int_norm (R := ℤ) j (fun r => by simpa using IsUltrametricDist.norm_intCast_le_one ℂ_[q] r) h

def io : 𝓞 K →+* ℂ := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
omit [FiniteDimensional ℚ K] in
theorem mem_integerRing_iff_exists (x : ℂ) : x ∈ IntegersAwayFrom₂ K 1 ↔ ∃ r, io K r = x := by
  rw [mem_localizedIntegers_one_iff]
  constructor
  · exact fun ⟨a, b⟩ => ⟨⟨⟨x, a⟩, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 b⟩, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r.1.2, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom) Subtype.val_injective).2 r.2⟩

theorem integerRing_exists_finite_span : ∃ s : Set ℂ, s.Finite ∧ s ⊆ IntegersAwayFrom₂ K 1 ∧ ∀ x ∈ IntegersAwayFrom₂ K 1, x ∈ Submodule.span ℤ s := by
  haveI : NumberField K := ⟨⟩
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 K)
  refine ⟨(io K).toIntAlgHom.toLinearMap '' s, s.finite_toSet.image _, ?_, fun x hx => ?_⟩
  · rintro _ ⟨r, -, rfl⟩; exact (mem_integerRing_iff_exists K _).2 ⟨r, rfl⟩
  · obtain ⟨r, rfl⟩ := (mem_integerRing_iff_exists K _).1 hx
    rw [← Submodule.map_span, hs]
    exact ⟨r, trivial, rfl⟩

theorem exists_unit_denominator_at_place {x : ℂ} (hx : x ∈ K) (h : ‖j x‖ ≤ 1) : ∃ s ∈ IntegersAwayFrom₂ K 1, ‖j s‖ = 1 ∧ s * x ∈ IntegersAwayFrom₂ K 1 := by
  haveI : NumberField K := ⟨⟩
  let φ := j.comp (io K)
  have le : ∀ r, ‖φ r‖ ≤ 1 := fun r => int_le j (mem_localizedIntegers_one_iff.1 ((mem_integerRing_iff_exists K _).2 ⟨r, rfl⟩)).2
  let P : Ideal (𝓞 K) :=
    { carrier := {r | ‖φ r‖ < 1}
      add_mem' := fun {a b} ha hb => show ‖φ (a + b)‖ < 1 by
        rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c a ha => show ‖φ (c * a)‖ < 1 by
        rw [map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (le c)).trans_lt ha }
  have one : ∀ r, r ∉ P ↔ ‖φ r‖ = 1 := fun r => ⟨fun h => le_antisymm (le r) (not_lt.1 h), fun h => not_lt.2 h.ge⟩
  haveI : P.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 ((one 1).2 (by simp)), fun {a b} h => by
    by_contra! k
    exact (one _).2 (by rw [map_mul, norm_mul, (one a).1 k.1, (one b).1 k.2, one_mul]) h⟩
  have P0 : P ≠ ⊥ := fun e => by
    have : (q : 𝓞 K) ∈ P := show ‖φ q‖ < 1 by rw [map_natCast, nq]; exact inv_lt_one_of_one_lt₀ q1
    rw [e, Ideal.mem_bot] at this
    exact (Fact.out : q.Prime).ne_zero (Nat.cast_eq_zero.1 this)
  let V := Localization.AtPrime P
  haveI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) P0 V
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (⟨x, hx⟩ : K)
  have b0 : io K b ≠ 0 := fun z => nonZeroDivisors.ne_zero hb (Subtype.ext (Subtype.ext z))
  have e' : io K a = x * io K b := by
    have : io K a / io K b = x := by simpa [io] using congrArg K.val e
    rw [← this, div_mul_cancel₀ _ b0]
  obtain ⟨c, hc⟩ := ValuationRing.cond (algebraMap _ V a) (algebraMap _ V b)
  obtain ⟨⟨u, s⟩, hs⟩ := IsLocalization.surj P.primeCompl c
  have inj := IsLocalization.injective V P.primeCompl_le_nonZeroDivisors
  have s1 : ‖j (io K s)‖ = 1 := (one s).1 s.2
  rcases hc with hc | hc
  · have : a * u = b * s := inj (by rw [map_mul, map_mul, ← hc, ← hs, mul_assoc])
    have := congrArg (io K) this
    rw [map_mul, map_mul, e'] at this
    have k : io K u * x = io K s := mul_left_cancel₀ b0 (by linear_combination this)
    refine ⟨_, (mem_integerRing_iff_exists K _).2 ⟨u, rfl⟩, le_antisymm (le u) ?_, (mem_integerRing_iff_exists K _).2 ⟨s, k.symm⟩⟩
    rw [← s1, ← k, map_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) h
  · have : b * u = a * s := inj (by rw [map_mul, map_mul, ← hc, ← hs, mul_assoc])
    have := congrArg (io K) this
    rw [map_mul, map_mul, e'] at this
    exact ⟨_, (mem_integerRing_iff_exists K _).2 ⟨s, rfl⟩, s1, (mem_integerRing_iff_exists K _).2 ⟨u, mul_left_cancel₀ b0 (by linear_combination this)⟩⟩

theorem flat_padicInt_of_between_integers_and_field {R : Type} [CommRing R] (κ : R →+* ℂ) (inj : Function.Injective κ) (h1 : ∀ r, κ r ∈ K) (h2 : ∀ x ∈ IntegersAwayFrom₂ K 1, ∃ r, κ r = x)
    (ρ : R →+* ℤ_[q]) (hρ : ∀ r, algebraMap ℚ_[q] ℂ_[q] (ρ r) = j (κ r)) : ρ.Flat := by
  haveI := inj.isDomain κ
  let P := (IsLocalRing.maximalIdeal ℤ_[q]).comap ρ
  let V := Localization.AtPrime P
  have un : ∀ s : P.primeCompl, IsUnit (ρ s) := fun s => IsLocalRing.notMem_maximalIdeal.1 s.2
  let ρ' : V →+* ℤ_[q] := IsLocalization.lift un
  have d : ∀ a b : R, ‖j (κ a)‖ ≤ ‖j (κ b)‖ → algebraMap R V b ∣ algebraMap R V a := fun a b h => by
    by_cases z : κ b = 0
    · have : a = 0 := inj (by simpa [z] using h)
      simp [this]
    obtain ⟨s, s0, s1, s2⟩ := exists_unit_denominator_at_place K j (div_mem (h1 a) (h1 b)) (by rw [map_div₀, norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _))
    obtain ⟨s, rfl⟩ := h2 _ s0
    obtain ⟨u, hu⟩ := h2 _ s2
    have : s * a = b * u := inj (by rw [map_mul, map_mul, hu]; field_simp)
    have hs : s ∈ P.primeCompl := IsLocalRing.notMem_maximalIdeal.2 (PadicInt.isUnit_iff.2 (by rw [← s1, ← hρ, norm_algebraMap']; rfl))
    rw [← (IsLocalization.map_units V (⟨s, hs⟩ : P.primeCompl)).dvd_mul_left, ← map_mul, this, map_mul]
    exact dvd_mul_right _ _
  haveI : PreValuationRing V := ⟨fun x y => by
    obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj P.primeCompl x
    obtain ⟨⟨b, t⟩, hb⟩ := IsLocalization.surj P.primeCompl y
    have us := IsLocalization.map_units V s
    have ut := IsLocalization.map_units V t
    rcases le_total ‖j (κ a)‖ ‖j (κ b)‖ with h | h <;> have := d _ _ h <;> rw [← ha, ← hb] at this
    · obtain ⟨c, e⟩ := us.dvd_mul_right.1 (ut.mul_right_dvd.1 this); exact ⟨c, .inr e.symm⟩
    · obtain ⟨c, e⟩ := ut.dvd_mul_right.1 (us.mul_right_dvd.1 this); exact ⟨c, .inl e.symm⟩⟩
  haveI : ValuationRing V := {}
  have f : ρ'.Flat := by
    letI := ρ'.toAlgebra
    refine Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (eq_bot_iff.2 fun m ⟨v, hv⟩ => ?_)
    obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj P.primeCompl v.1
    refine (mul_eq_zero.1 (hv : ρ' v.1 * m = 0)).resolve_left fun z => ?_
    have : ρ a = 0 := by rw [← IsLocalization.lift_eq (S := V) un, ← ha, map_mul]; exact mul_eq_zero_of_left z _
    have : a = 0 := inj (by simpa [this] using (hρ a).symm)
    rw [this, map_zero] at ha
    exact nonZeroDivisors.ne_zero v.2 ((IsLocalization.map_units V s).mul_left_eq_zero.1 ha)
  rw [← IsLocalization.lift_comp (S := V) un]
  exact (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat V P.primeCompl)).comp f

theorem den (O : Subring ℂ) (hO : ∀ x ∈ O, x ∈ K) : ∃ M ≠ 0, ∀ (q : ℕ) [Fact q.Prime] (j : ℂ →+* ℂ_[q]) (N : ℕ), ¬q ∣ M → ∀ c ∈ O,
    ‖j c‖ ≤ ((q : ℝ) ^ N)⁻¹ → ∃ s ∈ O, ∃ c' ∈ O, ‖j s‖ = 1 ∧ s * c = q ^ N * c' := by
  let A : Subalgebra ℚ ℂ :=
    { carrier := {x | ∃ m : ℕ, m ≠ 0 ∧ m * x ∈ O}
      mul_mem' := fun ⟨a, a0, ha⟩ ⟨b, b0, hb⟩ => ⟨a * b, mul_ne_zero a0 b0, by convert mul_mem ha hb using 1; push_cast; ring⟩
      add_mem' := fun ⟨a, a0, ha⟩ ⟨b, b0, hb⟩ => ⟨a * b, mul_ne_zero a0 b0, by
        convert add_mem (mul_mem (natCast_mem O b) ha) (mul_mem (natCast_mem O a) hb) using 1; push_cast; ring⟩
      algebraMap_mem' := fun r => ⟨r.den, r.den_nz, by
        convert intCast_mem O r.num using 1
        rw [eq_ratCast]; exact_mod_cast r.den_mul_eq_num⟩ }
  have le : ∀ x ∈ A, x ∈ K := fun x ⟨m, m0, h⟩ => by
    have := div_mem (hO _ h) (natCast_mem K m)
    rwa [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 m0)] at this
  let K' := A.toIntermediateField fun x hx => A.inv_mem_of_algebraic (x := ⟨x, hx⟩)
    ((IsAlgebraic.of_finite ℚ (⟨x, le x hx⟩ : K)).algHom K.val)
  have le' : K' ≤ K := le
  haveI : FiniteDimensional ℚ K' := FiniteDimensional.of_injective (IntermediateField.inclusion le').toLinearMap (IntermediateField.inclusion_injective le')
  obtain ⟨s, fs, s1, s2⟩ := integerRing_exists_finite_span K'
  have : ∀ x ∈ s, ∃ m : ℕ, m ≠ 0 ∧ m * x ∈ O := fun x hx => (mem_localizedIntegers_one_iff.1 (s1 hx)).1
  choose! m m0 hm using this
  have hM : ∀ x ∈ IntegersAwayFrom₂ K' 1, ((∏ x ∈ fs.toFinset, m x : ℕ) : ℂ) * x ∈ O := fun x hx => by
    refine Submodule.span_induction (fun x hx => ?_) (by simp) (fun a b _ _ ha hb => by rw [mul_add]; exact add_mem ha hb)
      (fun a b _ hb => by rw [mul_smul_comm]; exact zsmul_mem hb a) (s2 x hx)
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem m (fs.mem_toFinset.2 hx)
    rw [e, mul_comm (m x), Nat.cast_mul, mul_assoc]
    exact mul_mem (natCast_mem O c) (hm x hx)
  refine ⟨_, Finset.prod_ne_zero_iff.2 fun x hx => m0 x (fs.mem_toFinset.1 hx), fun q _ j N hq c hc h => ?_⟩
  have q0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
  obtain ⟨t, t0, t1, t2⟩ := exists_unit_denominator_at_place K' j (x := c / q ^ N) (div_mem (⟨1, one_ne_zero, by simpa using hc⟩ : c ∈ K') (pow_mem (natCast_mem K' q) N)) (by
    rw [map_div₀, norm_div, map_pow, map_natCast, norm_pow, nq, inv_pow]; exact div_le_one_of_le₀ h (by positivity))
  exact ⟨_, hM _ t0, _, hM _ t2, by rw [map_mul, norm_mul, map_natCast, norm_natCast_eq_one_of_not_dvd₇ hq, t1, one_mul], by field_simp⟩

end MumfordTateTateForms.LG.LevelRing.S
