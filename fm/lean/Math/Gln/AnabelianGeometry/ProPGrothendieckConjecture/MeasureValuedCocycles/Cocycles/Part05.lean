import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.PlaceBelowMaximalIdeal

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField Multiplicative IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Pointwise
variable (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

include K in
theorem hasEnoughRootsOfUnity_prime_pow (i : ℕ) : HasEnoughRootsOfUnity Ω (p ^ i) := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : NeZero (p ^ i) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  infer_instance

theorem galois_rootOfUnity_eq_pow_cyclotomicChar (g : Ω ≃ₐ[K] Ω) (n : ℕ) (t : Ω) (ht : t ^ p ^ n = 1) : g t = t ^ (PadicInt.toZModPow n (cy p K Ω g : ℤ_[p])).val :=
  have := hasEnoughRootsOfUnity_prime_pow p K Ω
  cyclotomicCharacter.spec p (g : Ω ≃+* Ω) t ht

private theorem exists_equivariant_rootsOfUnity_parametrization (l : ℕ) : ∃ e : ℤ_[p] → Ωˣ, IsLocallyConstant e ∧ (∀ a b, e (a + b) = e a * e b) ∧ (∀ t, e t ^ p ^ l = 1) ∧
    (∀ t, e t = 1 → PadicInt.toZModPow l t = 0) ∧ ∀ (g : Ω ≃ₐ[K] Ω) t, g (e t) = e (cy p K Ω g * t) := by
  have : NeZero (p ^ l) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨z, hz⟩ := (hasEnoughRootsOfUnity_prime_pow p K Ω l).prim
  obtain ⟨ζ, rfl⟩ := hz.isUnit (NeZero.ne _)
  have h := IsPrimitiveRoot.coe_units_iff.1 hz
  refine ⟨fun t => ζ ^ (PadicInt.toZModPow l t).val, (isLocallyConstant_toZModPow₉ l).comp fun a => ζ ^ a.val, fun a b => ?_, fun t => ?_, fun t ht => ?_, fun g t => ?_⟩
  · beta_reduce
    rw [map_add, ZMod.val_add, ← pow_eq_pow_mod _ h.pow_eq_one, pow_add]
  · beta_reduce
    rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
  · exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt (h.dvd_of_pow_eq_one _ ht) (ZMod.val_lt _))
  · beta_reduce
    rw [map_mul, ZMod.val_mul, ← pow_eq_pow_mod _ h.pow_eq_one, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow,
      galois_rootOfUnity_eq_pow_cyclotomicChar p K Ω g l _ hz.pow_eq_one, pow_mul]

omit [Fact p.Prime] in
private theorem exists_inertia_div_mul_eq_not_mem (w : Ideal (𝓞 Ω)) (hw : w.IsMaximal) (g : Ω ≃ₐ[K] Ω) (hg : g ∈ w.inertia (Ω ≃ₐ[K] Ω)) (b : Ω) (hb : b ≠ 0) :
    ∃ r s : 𝓞 Ω, r ∉ w ∧ s ∉ w ∧ g b / b * s = r := by
  have key : ∀ b : Ω, b ≠ 0 → ∀ r s : 𝓞 Ω, s ∉ w → g b / b * s = r → r ∉ w := by
    intro b hb r s hs e hr
    obtain ⟨L, _, _, hL⟩ := exists_finite_galois_intermediateField_mem K Ω b
    obtain ⟨n, hn, h1⟩ := (isOfFinOrder_of_finite (AlgEquiv.restrictNormalHom L g)).exists_pow_eq_one
    have h2 : (g ^ n) b = b := by
      have := AlgEquiv.restrictNormal_commutes (g ^ n) L ⟨b, hL⟩
      rw [← map_pow] at h1
      rw [show (g ^ n).restrictNormal L = 1 from h1] at this
      exact this.symm
    have h3 : ∀ i : ℕ, ∃ r s : 𝓞 Ω, r ∈ w ∧ s ∉ w ∧ (g ^ (i + 1)) b / b * s = r := by
      intro i
      induction i with
      | zero => exact ⟨r, s, hr, hs, by simpa using e⟩
      | succ i ih =>
        obtain ⟨r', s', a1, a2, a3⟩ := ih
        refine ⟨g • r' * r, g • s' * s, w.mul_mem_left _ hr, fun k => ?_, ?_⟩
        · refine (hw.isPrime.mem_or_mem k).elim (fun k => a2 ?_) hs
          have : g • s' - s' ∈ w := hg s'
          simpa using w.sub_mem k this
        · have hgb : g b ≠ 0 := (map_ne_zero g).2 hb
          change _ * (g s' * (s : Ω)) = g r' * (r : Ω)
          rw [← a3, ← e, pow_succ' g (i + 1), AlgEquiv.mul_apply, map_mul, map_div₀]
          field_simp
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨r, s, a1, a2, a3⟩ := h3 i
    rw [h2, div_self hb, one_mul] at a3
    exact a2 (RingOfIntegers.ext a3 ▸ a1)
  obtain ⟨L, _, _, hL⟩ := exists_finite_galois_intermediateField_mem K Ω (g b / b)
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : NumberField L := NumberField.of_module_finite K L
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨v, hv⟩ := exists_heightOneSpectrum_eq_comap L Ω w hw
  have hgb : g b ≠ 0 := (map_ne_zero g).2 hb
  obtain ⟨n, t, e⟩ := exists_primeCompl_mul_eq_or_mul_eq v (⟨_, hL⟩ : L)
  have ht : algebraMap (𝓞 L) (𝓞 Ω) t ∉ w := fun k => t.2 (hv.ge k)
  rcases e with e | e
  · have e' : g b / b * (algebraMap (𝓞 L) (𝓞 Ω) t : 𝓞 Ω) = (algebraMap (𝓞 L) (𝓞 Ω) n : 𝓞 Ω) := congrArg Subtype.val e
    exact ⟨_, _, key b hb _ _ ht e', ht, e'⟩
  · have e' : g b / b * (algebraMap (𝓞 L) (𝓞 Ω) n : 𝓞 Ω) = (algebraMap (𝓞 L) (𝓞 Ω) t : 𝓞 Ω) := congrArg Subtype.val e
    refine ⟨_, _, ht, key b⁻¹ (inv_ne_zero hb) _ _ ht ?_, e'⟩
    rw [← e', map_inv₀]
    field_simp

private theorem fixes_rootOfUnity_of_cyclotomicChar_eq_one (x : Ω ≃ₐ[K] Ω) (hx : cy p K Ω x = 1) (l : ℕ) (η : Ω) (h : IsOfFinOrder η) (h1 : x (η ^ p ^ l) = η ^ p ^ l) : x η = η := by
  obtain ⟨n, hn, e⟩ := h.exists_pow_eq_one
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p (Fact.out : p.Prime).ne_one
  have h0 : η ≠ 0 := by rintro rfl; simp [hn.ne'] at e
  have h2 : x (η ^ m) = η ^ m := by
    have h3 : (η ^ m) ^ p ^ a = 1 := by rw [← pow_mul, mul_comm, e]
    rw [galois_rootOfUnity_eq_pow_cyclotomicChar p K Ω x a _ h3, hx, Units.val_one, map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ h3, pow_one]
  have h4 : (x η / η) ^ Nat.gcd (p ^ l) m = 1 := pow_gcd_eq_one.2 ⟨by rw [div_pow, ← map_pow, h1, div_self (pow_ne_zero _ h0)],
    by rw [div_pow, ← map_pow, h2, div_self (pow_ne_zero _ h0)]⟩
  rwa [Nat.Coprime.gcd_eq_one (Nat.Coprime.pow_left _ (((Fact.out : p.Prime).coprime_iff_not_dvd).2 hm)), pow_one, div_eq_one_iff_eq h0] at h4

theorem kummer_intermediate_field_at_prime_of_lemmas : KummerIntermediateField → NumberSubfieldProperty → IntermediateFieldCocycleProperty → KummerIntermediateFieldAtPrime := by
  intro hKU hVA hCC p _ K Ω _ _ _ _ _ F _ c κ γ hc hκ hco hq hγ hw x hx x' hx1 hx'
  have mf : ∀ g, g ∈ F.fixingSubgroup ↔ ∀ z ∈ F, g z = z := fun g => IntermediateField.mem_fixingSubgroup_iff F g
  have fF : ∀ z, (∀ g ∈ F.fixingSubgroup, g z = z) → z ∈ F := fun z hz => by
    rw [← InfiniteGalois.fixedField_fixingSubgroup F]
    exact fun g => hz g.1 g.2
  have cj : ∀ g ∈ F.fixingSubgroup, γ⁻¹ * g * γ ∈ F.fixingSubgroup := fun g hg => (mf _).2 fun z hz => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (mf g).1 hg _ (hγ z hz)]
    exact γ.symm_apply_apply z
  have hxF : x' ∈ F.fixingSubgroup := (mf _).2 fun z hz => by rw [hx', (mf x).1 hx _ (hc.2.1 z hz), hc.1]
  let k : (Ω ≃ₐ[K] Ω) → ℤ_[p] := fun g => cy p K Ω γ * κ (γ⁻¹ * g * γ) - κ g
  suffices h : (classNumber F : ℤ_[p]) * (k x + k x') = 0 by
    have := (mul_eq_zero.1 h).resolve_left (by exact_mod_cast (classNumber_pos F).ne')
    simp only [k] at this
    linear_combination this
  refine PadicInt.ext_of_toZModPow.1 fun l => ?_
  obtain ⟨e, e1, e2, e3, e4, e5⟩ := exists_equivariant_rootsOfUnity_parametrization p K Ω l
  have hN : 0 < p ^ l := pow_pos (Fact.out : p.Prime).pos l
  have e0 : e 0 = 1 := by simpa using e2 0 0
  have e3' : ∀ t, (e t : Ω) ^ p ^ l = 1 := fun t => by rw [← Units.val_pow_eq_pow_val, e3, Units.val_one]
  have e6 : ∀ (n : ℕ) t, e (n * t) = e t ^ n := fun n t => by
    induction n with
    | zero => simp [e0]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, e2, ih, pow_succ]
  obtain ⟨b, hb, hb1⟩ := hKU K Ω F (e ∘ κ) (e1.comp_continuous hκ) fun g hg h hh => by
    simp only [Function.comp]
    rw [hco g hg h hh, e2, e5, Units.val_mul]
  simp only [Function.comp] at hb1
  have hγb : γ b ≠ 0 := (map_ne_zero γ).2 hb
  have hb2 : ∀ g ∈ F.fixingSubgroup, g (γ b / b) = e (k g) * (γ b / b) := fun g hg => by
    have h1 : g (γ b) = γ ((γ⁻¹ * g * γ) b) := by
      rw [← AlgEquiv.mul_apply γ, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, AlgEquiv.mul_apply]
    have h2 : (e (cy p K Ω γ * κ (γ⁻¹ * g * γ)) : Ω) = e (k g) * e (κ g) := by rw [← Units.val_mul, ← e2, sub_add_cancel]
    rw [map_div₀, h1, hb1 _ (cj g hg), hb1 g hg, map_mul, e5, h2]
    have := (e (κ g)).ne_zero
    field_simp
  have hbN : b ^ p ^ l ∈ F := fF _ fun g hg => by rw [map_pow, hb1 g hg, mul_pow, e3', one_mul]
  obtain ⟨d, ε, hε⟩ := hVA K Ω F (p ^ l) (γ b / b) hN (div_ne_zero hγb hb)
    (fF _ fun g hg => by rw [map_pow, hb2 g hg, mul_pow, e3', one_mul]) fun q hm => by
      by_cases hp : (p : 𝓞 Ω) ∈ q
      · right
        obtain ⟨g, hg, hg1⟩ := hw q hm hp
        obtain ⟨r, s, a1, a2, a3⟩ := exists_inertia_div_mul_eq_not_mem K Ω q hm g hg b hb
        have hgb : g b ≠ 0 := (map_ne_zero g).2 hb
        have h1 : (γ b / g b) ^ p ^ l = 1 := by
          rw [div_pow, ← map_pow, ← map_pow, hg1 _ hbN, div_self ((map_ne_zero γ).2 (pow_ne_zero _ hb))]
        have h2 : IsIntegral ℤ (γ b / g b) := IsIntegral.of_pow hN (h1 ▸ isIntegral_one)
        refine ⟨⟨_, h2⟩ * r, s, fun h => (hm.isPrime.mem_or_mem h).elim (fun h => hm.ne_top ?_) a1, a2, ?_⟩
        · have h3 : (⟨_, h2⟩ : 𝓞 Ω) ^ p ^ l = 1 := RingOfIntegers.ext h1
          exact (Ideal.eq_top_iff_one _).2 (h3 ▸ q.pow_mem_of_mem h _ hN)
        · change _ = γ b / g b * (r : Ω)
          rw [← a3]
          field_simp
      · left
        intro g hg hi
        have h1 : κ (γ⁻¹ * g * γ) = 0 := by
          refine hq (q.comap (MulSemiringAction.toRingEquiv _ (𝓞 Ω) γ)) (Ideal.comap_isMaximal_of_equiv _) (by simpa using hp) _ (cj g hg) fun y => ?_
          have : g • γ • y - γ • y ∈ q := hi _
          change γ • ((γ⁻¹ * g * γ) • y - y) ∈ q
          simpa [smul_sub, mul_smul] using this
        rw [hb2 g hg]
        simp [k, h1, hq q hm hp g hg hi, e0]
  set E : Ω := ((ε : 𝓞 Ω) : Ω) with hE
  have hE0 : E ≠ 0 := fun h => ε.ne_zero (RingOfIntegers.ext h)
  have hd0 : (d : Ω) ≠ 0 := fun h => pow_ne_zero _ (div_ne_zero hγb hb) (by rw [hε, h, zero_mul])
  have hE1 : ∀ g ∈ F.fixingSubgroup, g E = e (classNumber F * k g) * E := fun g hg => by
    have := congrArg g hε
    rw [map_pow, hb2 g hg, mul_pow, hε, map_mul, (mf g).1 hg _ d.2] at this
    rw [e6, Units.val_pow_eq_pow_val]
    apply mul_left_cancel₀ hd0
    rw [← this]
    ring
  have hEN : E ^ p ^ l ∈ F := fF _ fun g hg => by rw [map_pow, hE1 g hg, mul_pow, e3', one_mul]
  have hη : IsOfFinOrder (c E / E) := by
    have := (hCC K Ω F).2.2 c (ε ^ p ^ l) hc hEN
    change IsOfFinOrder (c (E ^ p ^ l) / E ^ p ^ l) at this
    rw [map_pow, ← div_pow] at this
    exact this.of_pow hN.ne'
  have hη1 := fixes_rootOfUnity_of_cyclotomicChar_eq_one p K Ω x hx1 l _ hη ((mf x).1 hx _ (by rw [div_pow, ← map_pow]; exact F.div_mem (hc.2.1 _ hEN) hEN))
  have h1 : x (c E) = e (classNumber F * k x) * c E := by
    rw [map_div₀, hE1 x hx, div_eq_iff (mul_ne_zero (Units.ne_zero _) hE0)] at hη1
    rw [hη1]
    field_simp
  have h2 := hE1 x' hxF
  rw [hx', h1, map_mul, hc.1, hc.2.2.2 _ (isOfFinOrder_iff_pow_eq_one.2 ⟨_, hN, e3' _⟩), mul_left_inj' hE0] at h2
  rw [map_zero]
  apply e4
  rw [mul_add, e2]
  apply Units.ext
  rw [Units.val_mul, ← h2, mul_inv_cancel₀ (Units.ne_zero _), Units.val_one]
end ProPGrothendieck.MeasureValuedCocycles
