import Gln.Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.ArithmeticStatement
section

namespace ImprimitiveImage

open NumberField IntermediateField

universe u

theorem notMem_of_coprime {S : Type*} [CommRing S] {P : Ideal S} (hP : P ≠ ⊤) {p n : ℕ}
    (hp : (p : S) ∈ P) (h : Nat.Coprime p n) : (n : S) ∉ P := fun hn => by
  obtain ⟨a, b, hab⟩ := Nat.Coprime.cast (R := S) h
  exact hP ((Ideal.eq_top_iff_one _).mpr
    (hab ▸ P.add_mem (P.mul_mem_left _ hp) (P.mul_mem_left _ hn)))

theorem eq_of_pow_eq {S : Type*} [CommRing S] [IsDomain S] {P : Ideal S} (hP : P.IsPrime)
    {a b : S} {n : ℕ} (h : a ^ n = b ^ n) (hab : a - b ∈ P) (hb : b ∉ P) (hn : (n : S) ∉ P) :
    a = b := by
  by_contra hne
  have h1 := geom_sum₂_mul a b n
  rw [h, sub_self, mul_eq_zero, sub_eq_zero] at h1
  have h2 := congrArg (Ideal.Quotient.mk P) (h1.resolve_right hne)
  simp only [map_sum, map_mul, map_pow, Ideal.Quotient.eq.mpr hab, map_zero] at h2
  rw [geom_sum₂_self, ← map_natCast (Ideal.Quotient.mk P), ← map_pow, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem] at h2
  exact (hP.mem_or_mem h2).elim hn fun h3 => hb (hP.mem_of_pow_mem _ h3)

variable {Ω : Type u} [Field Ω] [NumberField Ω]

omit [NumberField Ω] in
theorem exists_int {x : Ω} {n : ℕ} (hn : 0 < n) {c : ℤ} (h : x ^ n = c) : ∃ y : 𝓞 Ω, (y : Ω) = x :=
  ⟨⟨x, IsIntegral.of_pow hn (by rw [h]; exact isIntegral_algebraMap (R := ℤ) (x := c))⟩, rfl⟩

theorem coe_smul_int (σ : Ω ≃ₐ[ℚ] Ω) (y : 𝓞 Ω) : ((σ • y : 𝓞 Ω) : Ω) = σ y := rfl

theorem root_fix {P : Ideal (𝓞 Ω)} (hP : P.IsPrime) {σ : Ω ≃ₐ[ℚ] Ω} {ζ : Ω} {n k : ℕ} (hn : 0 < n)
    (hζ : ζ ^ n = 1) (hnP : (n : 𝓞 Ω) ∉ P) (h : ∀ x : 𝓞 Ω, σ • x - x ^ k ∈ P) : σ ζ = ζ ^ k := by
  obtain ⟨y, rfl⟩ := exists_int hn (c := 1) (by simpa using hζ)
  have hy : y ^ n = 1 := RingOfIntegers.ext (by simpa using hζ)
  have h1 : (y ^ k) ^ n = 1 := by rw [pow_right_comm, hy, one_pow]
  have := eq_of_pow_eq hP (a := σ • y) (b := y ^ k) (n := n) (by rw [← smul_pow', hy, h1, smul_one])
    (h y) (fun h2 => hP.ne_top ((Ideal.eq_top_iff_one _).mpr
      (h1 ▸ P.pow_mem_of_mem h2 n hn))) hnP
  rw [← coe_smul_int, this]
  simp

theorem frob_root {σ : Ω ≃ₐ[ℚ] Ω} {p n : ℕ} (h : IsFrobeniusAboveRationalPrime Ω σ p) (hn : 0 < n) (hc : Nat.Coprime p n)
    {ζ : Ω} (hζ : ζ ^ n = 1) : σ ζ = ζ ^ p := by
  obtain ⟨P, hP, hp, h⟩ := h
  exact root_fix hP hn hζ (notMem_of_coprime hP.ne_top hp hc) h

theorem sq_fix (σ : Ω ≃ₐ[ℚ] Ω) {δ : Ω} {d : ℕ} (h : δ ^ 2 = -(d : Ω)) : σ δ = δ ∨ σ δ = -δ :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, h, map_neg, map_natCast])

theorem exists_conj [IsGalois ℚ Ω] (φ : Ω →+* ℂ) :
    ∃ c : Ω ≃ₐ[ℚ] Ω, ∀ x, φ (c x) = star (φ x) := by
  obtain ⟨σ, h⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
    (ComplexEmbedding.conjugate φ) (Subsingleton.elim _ _)
  exact ⟨σ.symm, fun x => RingHom.congr_fun h x⟩

theorem t94 : SplitPrimesNonPowerResidue.{u} := by
  intro Ω _ _ _ m s p d δ ζ α hm hm2 hs hp hδ hζ hα
  have hms : 0 < m ^ s := pow_pos hm.pos s
  have hex : ∃ σ : Ω ≃ₐ[ℚ] Ω, σ δ = δ ∧ σ ζ = ζ ∧ σ α ≠ α := by
    by_contra! hfix
    have hcomm : ∀ σ τ : Ω ≃ₐ[ℚ] Ω, σ (τ α) = τ (σ α) := by
      intro σ τ
      have h1 : σ (τ δ) = τ (σ δ) := by
        rcases sq_fix σ hδ with a | a <;> rcases sq_fix τ hδ with b | b <;> simp [a, b]
      have : NeZero (m ^ s) := ⟨hms.ne'⟩
      have h2 : σ (τ ζ) = τ (σ ζ) := by
        obtain ⟨i, -, a⟩ := hζ.eq_pow_of_pow_eq_one (ξ := σ ζ) (by rw [← map_pow, hζ.1, map_one])
        obtain ⟨j, -, b⟩ := hζ.eq_pow_of_pow_eq_one (ξ := τ ζ) (by rw [← map_pow, hζ.1, map_one])
        rw [← a, ← b, map_pow, map_pow, ← a, ← b, pow_right_comm]
      have h3 := hfix ((τ * σ)⁻¹ * (σ * τ)) (by simp [h1]) (by simp [h2])
      simpa [AlgEquiv.symm_apply_eq] using h3
    obtain ⟨φ⟩ : Nonempty (Ω →+* ℂ) := inferInstance
    obtain ⟨c, hc⟩ := exists_conj φ
    have hn : ∀ τ : Ω ≃ₐ[ℚ] Ω, ‖φ (τ α)‖ = ‖φ α‖ := fun τ =>
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hm.ne_zero).mp (by
        rw [← norm_pow, ← norm_pow, ← map_pow, ← map_pow, ← map_pow, hα, map_natCast])
    have hβ : ∀ τ : Ω ≃ₐ[ℚ] Ω, τ (α * c α) = α * c α := fun τ => φ.injective (by
      rw [map_mul τ, hcomm τ c, map_mul, map_mul, hc, hc, Complex.star_def, Complex.mul_conj',
        Complex.mul_conj', hn])
    obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) _).mpr hβ
    have h1 : q ^ m = (p : ℚ) ^ 2 := (algebraMap ℚ Ω).injective (by
      rw [map_pow, hq, mul_pow, ← map_pow, hα, map_natCast, map_pow, map_natCast, sq])
    have := Fact.mk hp
    have h2 := congrArg (padicValRat p) h1
    rw [padicValRat.pow, padicValRat.pow, padicValRat.self hp.one_lt] at h2
    have h3 : (m : ℤ) ∣ (2 : ℕ) := ⟨_, by rw [h2, mul_one]⟩
    exact hm2 ((Nat.prime_dvd_prime_iff_eq hm Nat.prime_two).mp (by exact_mod_cast h3))
  obtain ⟨σ, h1, h2, h3⟩ := hex
  refine ⟨σ, h1, h2, fun t ht htm htp hF => ?_⟩
  have hc : Nat.Coprime t m := (Nat.coprime_primes ht hm).mpr htm
  have hmod : t ≡ 1 [MOD m ^ s] := by
    have h4 := frob_root hF hms (hc.pow_right s) hζ.1
    have hf : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hms, hζ.1⟩
    rw [hζ.eq_orderOf, ← hf.pow_eq_pow_iff_modEq, ← h4, h2, pow_one]
  refine ⟨hmod, fun ⟨x, hx⟩ => h3 ?_⟩
  obtain ⟨P, hP, htP, hF⟩ := hF
  obtain ⟨k, hk⟩ : m ∣ t - 1 :=
    (dvd_pow_self m (by omega)).trans ((Nat.modEq_iff_dvd' ht.one_le).mp hmod.symm)
  have := Fact.mk ht
  have hcp : Nat.Coprime t p := (Nat.coprime_primes ht hp).mpr htp
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne_zero, eq_comm, ZMod.natCast_eq_zero_iff] at hx
    exact htp ((Nat.prime_dvd_prime_iff_eq ht hp).mp hx)
  have h5 : (t : ℤ) ∣ (p : ℤ) ^ k - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← hx, ← pow_mul, ← hk, ZMod.pow_card_sub_one_eq_one hx0, sub_self]
  have h6 : (p : 𝓞 Ω) ^ k - 1 ∈ P := by
    have := map_dvd (Int.castRingHom (𝓞 Ω)) h5
    exact P.mem_of_dvd (by simpa using this) htP
  obtain ⟨y, rfl⟩ := exists_int hm.pos (c := p) (by simpa using hα)
  have hy : y ^ m = p := RingOfIntegers.ext (by simpa using hα)
  have h7 : σ • y - y ∈ P := by
    have : σ • y - y = (σ • y - y ^ t) + y * ((p : 𝓞 Ω) ^ k - 1) := by
      rw [← hy, ← pow_mul, ← hk, mul_sub, ← pow_succ', Nat.sub_add_cancel ht.one_le]
      ring
    rw [this]
    exact P.add_mem (hF y) (P.mul_mem_left _ h6)
  have h8 := eq_of_pow_eq hP (n := m)
    (RingOfIntegers.ext (by
      rw [← smul_pow', hy]
      exact map_natCast σ p)) h7
    (fun h => notMem_of_coprime hP.ne_top htP hcp (hy ▸ P.pow_mem_of_mem h m hm.pos))
    (notMem_of_coprime hP.ne_top htP hc)
  rw [← coe_smul_int, h8]

theorem zP0 : ExistsSplitPrimeNotOneMod.{u} := by
  intro Ω _ _ _ K _ d δ ζ hd h3 hK hδ hζ
  have := Fact.mk hd
  have hcyc : IsCyclotomicExtension {d} ℚ ℚ⟮ζ⟯ :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hnot : ζ ∉ K ⊔ ℚ⟮δ⟯ := by
    intro hmem
    have hdis : K.LinearDisjoint ℚ⟮ζ⟯ := by
      refine linearDisjoint_of_isGalois_isCoprime_discr _ K _ ?_
      rw [IsCyclotomicExtension.Rat.discr_prime d ℚ⟮ζ⟯]
      refine IsCoprime.mul_right ((isCoprime_one_right.neg_right).pow_right) (IsCoprime.pow_right ?_)
      exact ((Nat.prime_iff_prime_int.mp hd).irreducible.coprime_iff_not_dvd.mpr hK).symm
    have h1 := hdis.finrank_sup
    rw [IsCyclotomicExtension.Rat.finrank d ℚ⟮ζ⟯, Nat.totient_prime hd] at h1
    have h2 : K ⊔ ℚ⟮ζ⟯ ≤ K ⊔ ℚ⟮δ⟯ := sup_le le_sup_left (adjoin_simple_le_iff.mpr hmem)
    have h4 : Module.finrank ℚ ℚ⟮δ⟯ ≤ 2 := by
      rw [adjoin.finrank (Algebra.IsIntegral.isIntegral δ)]
      have hm := Polynomial.monic_X_pow_add_C (d : ℚ) two_ne_zero
      have := Polynomial.natDegree_le_natDegree (minpoly.min ℚ δ hm (by simp [hδ]))
      rwa [Polynomial.natDegree_X_pow_add_C] at this
    have h5 := (finrank_le_of_le_right h2).trans (finrank_sup_le K ℚ⟮δ⟯)
    have h6 : 0 < Module.finrank ℚ K := Module.finrank_pos
    have h7 : 3 ≤ d - 1 := by omega
    rw [h1] at h5
    nlinarith
  rw [← IsGalois.fixedField_fixingSubgroup (K ⊔ ℚ⟮δ⟯), mem_fixedField_iff] at hnot
  push Not at hnot
  obtain ⟨σ, h1, h2⟩ := hnot
  rw [IntermediateField.mem_fixingSubgroup_iff] at h1
  refine ⟨σ, fun x hx => h1 x (le_sup_left (a := K) hx),
    h1 δ (le_sup_right (b := ℚ⟮δ⟯) (mem_adjoin_simple_self ℚ δ)), fun p hp hpd hF hmod => h2 ?_⟩
  have hf : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hd.pos, hζ.1⟩
  rw [hζ.eq_orderOf, ← hf.pow_eq_pow_iff_modEq, pow_one] at hmod
  rw [frob_root hF hd.pos ((Nat.coprime_primes hp hd).mpr hpd) hζ.1, hmod]

end ImprimitiveImage
end
section

namespace ImprimitiveImage

open NumberField IntermediateField

universe u

variable {Ω : Type u} [Field Ω] [NumberField Ω] [IsGalois ℚ Ω]

theorem card_inertia_tower (F : IntermediateField ℚ Ω) {d : ℕ} (hd : d.Prime) (P : Ideal (𝓞 Ω))
    [P.IsPrime] [P.LiesOver (Ideal.span {(d : ℤ)})] :
    Nat.card (P.inertia (Ω ≃ₐ[ℚ] Ω)) = (P.under (𝓞 F)).ramificationIdx ℤ *
      Nat.card ↥(P.inertia (Ω ≃ₐ[ℚ] Ω) ⊓ fixingSubgroup (Ω ≃ₐ[ℚ] Ω) (F : Set Ω) :
        Subgroup (Ω ≃ₐ[ℚ] Ω)) := by
  have hp : Prime (d : ℤ) := Nat.prime_iff_prime_int.mp hd
  have : (Ideal.span {(d : ℤ)}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hne : Ideal.span {(d : ℤ)} ≠ ⊥ := by simpa using hd.ne_zero
  have hP : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hne P
  have : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  have : (Ideal.span {(d : ℤ)}).IsMaximal := Ideal.IsPrime.isMaximal inferInstance hne
  have g1 : IsGaloisGroup (fixingSubgroup (Ω ≃ₐ[ℚ] Ω) (F : Set Ω)) F Ω :=
    IsGaloisGroup.intermediateField (Ω ≃ₐ[ℚ] Ω) ℚ Ω F
  have g2 : IsGaloisGroup (fixingSubgroup (Ω ≃ₐ[ℚ] Ω) (F : Set Ω)) (𝓞 F) (𝓞 Ω) :=
    IsGaloisGroup.of_isFractionRing _ (𝓞 F) (𝓞 Ω) F Ω
  have h1 := Ideal.card_inertia_eq_ramificationIdxIn (G := Ω ≃ₐ[ℚ] Ω) (Ideal.span {(d : ℤ)}) P
  have h2 := Ideal.card_inertia_eq_ramificationIdxIn
    (G := fixingSubgroup (Ω ≃ₐ[ℚ] Ω) (F : Set Ω)) (P.under (𝓞 F)) P
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ P (Ω ≃ₐ[ℚ] Ω)] at h1
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ P
    (fixingSubgroup (Ω ≃ₐ[ℚ] Ω) (F : Set Ω))] at h2
  rw [h1, Ideal.ramificationIdx_tower (P.under (𝓞 F)) P, ← h2]
  congr 1
  rw [← AddSubgroup.inertia_map_subtype, Subgroup.card_subtype]

theorem inertia_le_iff (F : IntermediateField ℚ Ω) {d : ℕ} (hd : d.Prime) (P : Ideal (𝓞 Ω))
    [P.IsPrime] [P.LiesOver (Ideal.span {(d : ℤ)})] :
    (∀ τ ∈ P.inertia (Ω ≃ₐ[ℚ] Ω), ∀ x ∈ F, τ x = x) ↔ (P.under (𝓞 F)).ramificationIdx ℤ = 1 := by
  have h := card_inertia_tower F hd P
  constructor
  · intro h1
    rw [inf_of_le_left (fun τ hτ => (_root_.mem_fixingSubgroup_iff _).mpr (h1 τ hτ))] at h
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos (by rw [← h, one_mul])).symm
  · intro h1 τ hτ
    rw [h1, one_mul] at h
    have := Subgroup.eq_of_le_of_card_ge inf_le_left h.le
    exact (_root_.mem_fixingSubgroup_iff _).mp (inf_eq_left.mp this hτ)

theorem zP1 : ExistsPrimeConjugationFrobenius.{u} := by
  intro Ω _ _ _ K _ _ d n δ ζ hd hK hδ hn hdn hζ
  have hp : Prime (d : ℤ) := Nat.prime_iff_prime_int.mp hd
  have : (Ideal.span {(d : ℤ)}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hne : Ideal.span {(d : ℤ)} ≠ ⊥ := by simpa using hd.ne_zero
  obtain ⟨⟨P, hP, hlo⟩⟩ : Nonempty ((Ideal.span {(d : ℤ)}).primesOver (𝓞 Ω)) := inferInstance
  have hdP : (d : 𝓞 Ω) ∈ P := by
    have : (d : ℤ) ∈ P.under ℤ := hlo.over ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.under_def, Ideal.mem_comap] using this
  have hIK := (inertia_le_iff K hd P).mpr
    (((not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) hp).mp hK).ramificationIdx_eq_one inferInstance)
  obtain ⟨τ, hτ, hτδ⟩ : ∃ τ ∈ P.inertia (Ω ≃ₐ[ℚ] Ω), τ δ ≠ δ := by
    by_contra! h
    have h1 := (inertia_le_iff ℚ⟮δ⟯ hd P).mp (fun τ hτ x hx => by
      have : ℚ⟮δ⟯ ≤ fixedField (Subgroup.zpowers τ) := by
        rw [adjoin_simple_le_iff, mem_fixedField_iff]
        intro g hg
        exact h g (Subgroup.zpowers_le.mpr hτ hg)
      exact (mem_fixedField_iff _ _).mp (this hx) τ (Subgroup.mem_zpowers τ))
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(d : ℤ)}) _ hne] at h1
    have h2 : (AdjoinSimple.gen ℚ δ) ^ 2 = ((-d : ℤ) : ℚ⟮δ⟯) := Subtype.ext (by simpa using hδ)
    obtain ⟨y, hy⟩ := exists_int two_pos h2
    have h3 : y ^ 2 = -(d : 𝓞 ℚ⟮δ⟯) := RingOfIntegers.ext (by simpa [hy] using h2)
    have h4 : (d : 𝓞 ℚ⟮δ⟯) ∈ P.under (𝓞 ℚ⟮δ⟯) := by
      simpa [Ideal.under_def, Ideal.mem_comap] using hdP
    have h5 : y ∈ P.under (𝓞 ℚ⟮δ⟯) :=
      Ideal.IsPrime.mem_of_pow_mem inferInstance 2 (h3 ▸ neg_mem h4)
    refine (Ideal.ramificationIdx'_ne_one_iff ?_).mpr ?_ h1
    · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
      simpa using h4
    · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
      have := neg_mem (Ideal.pow_mem_pow h5 2)
      rw [h3, neg_neg] at this
      simpa using this
  have hτζ : τ ζ = ζ := by
    simpa using root_fix hP (k := 1) hn hζ.1
      (notMem_of_coprime hP.ne_top hdP ((Nat.Prime.coprime_iff_not_dvd hd).mpr hdn))
      (fun x => by simpa using hτ x)
  obtain ⟨φ⟩ : Nonempty (Ω →+* ℂ) := inferInstance
  obtain ⟨c, hc⟩ := exists_conj φ
  have hcK : ∀ x ∈ K, c x = x := fun x hx => φ.injective (by
    rw [hc]
    exact RingHom.congr_fun
      (IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap K Ω))) ⟨x, hx⟩)
  have hcδ : c δ = -δ := by
    refine (sq_fix c hδ).resolve_left fun h => ?_
    have h1 := hc δ
    rw [h] at h1
    have h2 : φ δ * star (φ δ) = -(d : ℂ) := by rw [← h1, ← sq, ← map_pow, hδ]; simp
    rw [Complex.star_def, Complex.mul_conj] at h2
    have h3 : Complex.normSq (φ δ) = -(d : ℝ) := by exact_mod_cast h2
    have h4 := Complex.normSq_nonneg (φ δ)
    have h5 : (0 : ℝ) < d := by exact_mod_cast hd.pos
    linarith
  have hcζ : c ζ = ζ⁻¹ := φ.injective (by
    rw [hc, map_inv₀, Complex.inv_eq_conj
      (Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ.1, map_one]) hn.ne')]
    rfl)
  have hσζ : (c * τ) ζ = ζ⁻¹ := by rw [AlgEquiv.mul_apply, hτζ, hcζ]
  refine ⟨c * τ, fun x hx => by rw [AlgEquiv.mul_apply, hIK τ hτ x hx, hcK x hx], ?_, hσζ,
    fun p hpp hpn hF => ?_⟩
  · rw [AlgEquiv.mul_apply, (sq_fix τ hδ).resolve_left hτδ, map_neg, hcδ, neg_neg]
  · refine hζ.dvd_of_pow_eq_one _ ?_
    rw [pow_succ, ← frob_root hF hn ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpn) hζ.1, hσζ,
      inv_mul_cancel₀ (hζ.ne_zero hn.ne')]

end ImprimitiveImage
end
section

namespace ImprimitiveImage

universe u

section
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {m : ℕ}

theorem eigenbasis (A : Module.End F V) (μ : Fin m → F) (hm : 1 ≤ m) (hV : Module.finrank F V = m)
    (hμ : Function.Injective μ) (h : ∀ j, A.HasEigenvalue (μ j)) :
    ∃ u : Module.Basis (Fin m) F V, ∀ j, A (u j) = μ j • u j := by
  choose w hw using fun j => (h j).exists_hasEigenvector
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank (A.eigenvectors_linearIndependent' μ hμ w hw)
    (by simp [hV]), fun j => ?_⟩
  simpa using (hw j).apply_eq_smul

theorem repr_apply_eig {A : Module.End F V} {μ : Fin m → F} {u : Module.Basis (Fin m) F V}
    (hu : ∀ j, A (u j) = μ j • u j) (w : V) (i : Fin m) :
    u.repr (A w) i = μ i * u.repr w i := by
  have : (u.coord i) ∘ₗ A = μ i • u.coord i := u.ext fun j => by
    by_cases h : j = i <;> simp [hu, h]
  simpa using LinearMap.congr_fun this w

theorem eig_coord {A : Module.End F V} {μ : Fin m → F} {u : Module.Basis (Fin m) F V}
    (hu : ∀ j, A (u j) = μ j • u j) {w : V} {c : F} (hw : A w = c • w) (i : Fin m)
    (hi : μ i ≠ c) : u.repr w i = 0 := by
  have := repr_apply_eig hu w i
  rw [hw, map_smul, Finsupp.smul_apply, smul_eq_mul] at this
  by_contra h
  exact hi (mul_right_cancel₀ h this).symm

theorem eig_line {A : Module.End F V} {μ : Fin m → F} {u : Module.Basis (Fin m) F V}
    (hμ : Function.Injective μ) (hu : ∀ j, A (u j) = μ j • u j) {w : V} {j : Fin m}
    (hw : A w = μ j • w) : ∃ c : F, w = c • u j := by
  refine ⟨u.repr w j, u.ext_elem fun i => ?_⟩
  by_cases h : i = j
  · simp [h]
  · rw [eig_coord hu hw i (hμ.ne h)]
    simp [Ne.symm h]

theorem line_uniq (v : Module.Basis (Fin m) F V) {x : V} {a b : Fin m} (hx : x ≠ 0)
    (ha : x ∈ Submodule.span F {v a}) (hb : x ∈ Submodule.span F {v b}) : a = b := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨c', h⟩ := Submodule.mem_span_singleton.mp hb
  by_contra hab
  have := congrArg (fun y => v.repr y a) h
  simp [Ne.symm hab] at this
  exact hx (by rw [← this, zero_smul])

theorem rep_ne_zero {Γ : Type*} [Group Γ] (r : Representation F Γ V) (g : Γ) {w : V} (hw : w ≠ 0) :
    r g w ≠ 0 := fun h => hw (by
  have := congrArg (r g⁻¹) h
  simpa using this)

end

theorem perm_eq_one {m n : ℕ} (τ : Equiv.Perm (Fin m)) (h : τ ^ n = 1)
    (hc : Nat.Coprime n m.factorial) : τ = 1 := by
  rw [← orderOf_eq_one_iff]
  refine Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_of_pow_eq_one h) ?_
  simpa [Fintype.card_perm] using orderOf_dvd_card (x := τ)

theorem reductionInducedFromUnramified_holds : ReductionInducedFromUnramified.{u} := by
  intro k V _ _ _ m β z A hm hV hβ hz h
  have hμ : Function.Injective fun j : Fin m => β * z ^ j.val := fun i j hij =>
    Fin.ext (pow_injOn_Iio_orderOf (x := z) (by simp [hz]) (by simp [hz]) (mul_left_cancel₀ hβ hij))
  obtain ⟨u, hu⟩ := eigenbasis A _ hm hV hμ fun j => h j
  have hpow : ∀ n j, (A ^ n) (u j) = (β * z ^ j.val) ^ n • u j := by
    intro n j
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hu, smul_smul, pow_succ]
  have hli : LinearIndependent k fun i : Fin m => (A ^ i.val) (∑ j, u j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h2 : ∀ j : Fin m, ∑ i : Fin m, c i * (β * z ^ j.val) ^ i.val = 0 := by
      intro j
      have := congrArg (fun y => u.repr y j) hc
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
        map_zero, Finsupp.zero_apply, hpow, u.repr_self, Finsupp.single_apply] at this
      simpa using this
    exact congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hμ h2)
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨∑ j, u j, basisOfLinearIndependentOfCardEqFinrank hli (by simp [hV]), fun i => by simp,
    u.ext fun j => ?_⟩
  rw [hpow, mul_pow, ← pow_mul, mul_comm j.val, pow_mul, show z ^ m = 1 from hz ▸ pow_orderOf_eq_one z,
    Module.algebraMap_end_apply, one_pow, mul_one]

theorem step3Tame : TameInertiaFixesLines.{u} := by
  intro I _ m t σ ht hmt h
  ext1 g
  refine perm_eq_one (n := t) _ ?_ ((Nat.coprime_factorial_iff ht.one_lt.ne').mpr
    (by rwa [ht.minFac_eq]))
  have h1 : g ^ Nat.card I = 1 := pow_card_eq_one'
  rw [← map_pow]
  rcases h with h | h
  · rw [h, pow_one] at h1
    simp [h1]
  · rw [← h, h1, map_one]

theorem step1 : FrobeniusPermutesEigenlines.{u} := by
  intro F V Γ _ _ _ _ r m t q ζ x φ hV ht hmt hq hm hζ hx heig hφ
  have hν : ∀ a b : ℕ, ζ ^ q ^ a = ζ ^ q ^ b ↔ a ≡ b [MOD m] := by
    intro a b
    have hf : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨t, ht.pos, hζ.pow_eq_one⟩
    have hf' : IsOfFinOrder (q : ZMod t) := orderOf_pos_iff.mp (by omega)
    rw [hf.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow,
      Nat.cast_pow, hf'.pow_eq_pow_iff_modEq, hq]
  have hμ : Function.Injective fun j : Fin m => ζ ^ q ^ j.val := fun i j hij =>
    Fin.ext (Nat.ModEq.eq_of_lt_of_lt ((hν _ _).mp hij) i.2 j.2)
  obtain ⟨u, hu⟩ := eigenbasis (r x) _ hm hV hμ fun j => heig j
  have step : ∀ (w : V) (c : F), r x w = c • w → r x (r φ⁻¹ w) = c ^ q • r φ⁻¹ w := by
    intro w c hw
    have h1 : ∀ n : ℕ, r (x ^ n) w = c ^ n • w := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_smul, hw, smul_smul, pow_succ]
    have h2 : x * φ⁻¹ = φ⁻¹ * x ^ q := by rw [← hφ]; group
    rw [← Module.End.mul_apply, ← map_mul, h2, map_mul, Module.End.mul_apply, h1, map_smul]
  have steps : ∀ (w : V) (a k : ℕ), r x w = ζ ^ q ^ a • w →
      r x (r (φ⁻¹ ^ k) w) = ζ ^ q ^ (a + k) • r (φ⁻¹ ^ k) w := by
    intro w a k hw
    induction k with
    | zero => simpa using hw
    | succ k ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, step _ _ ih, ← pow_mul, ← pow_succ, add_assoc]
  have move : ∀ (w : V) (a b : Fin m), r x w = ζ ^ q ^ a.val • w →
      ∃ (k : ℕ) (c : F), r (φ⁻¹ ^ k) w = c • u b := by
    intro w a b hw
    have h := steps w a (m - a + b) hw
    rw [(hν _ b).mpr (by
      rw [show a.val + (m - a + b) = m + b by have := a.2; omega]; simp [Nat.ModEq])] at h
    exact ⟨_, eig_line hμ hu h⟩
  refine ⟨fun W hW => ?_, fun v σ hσ => ?_⟩
  · by_cases h0 : W = ⊥
    · exact Or.inl h0
    right
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨j, hj⟩ : ∃ j, u.repr w j ≠ 0 := by
      by_contra! h
      exact hw0 (u.ext_elem fun i => by simp [h])
    have hS : ∀ S : Finset (Fin m), ∃ w' ∈ W, ∀ i, u.repr w' i =
        (∏ a ∈ S, (ζ ^ q ^ i.val - ζ ^ q ^ a.val)) * u.repr w i := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨w, hwW, by simp⟩
      | insert a S ha ih =>
        obtain ⟨w', h1, h2⟩ := ih
        refine ⟨r x w' - ζ ^ q ^ a.val • w', W.sub_mem (hW _ _ h1) (W.smul_mem _ h1), fun i => ?_⟩
        rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, repr_apply_eig hu, h2,
          Finset.prod_insert ha, smul_eq_mul]
        ring
    obtain ⟨w', h1, h2⟩ := hS (Finset.univ.erase j)
    have h3 : w' ≠ 0 := by
      rintro rfl
      have := h2 j
      rw [map_zero, Finsupp.zero_apply] at this
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr ?_) hj this.symm
      exact hμ.ne (Finset.ne_of_mem_erase ha).symm
    have h4 : r x w' = ζ ^ q ^ j.val • w' := u.ext_elem fun i => by
      rw [repr_apply_eig hu, map_smul, Finsupp.smul_apply, smul_eq_mul]
      by_cases h : i = j
      · rw [h]
      · rw [h2, Finset.prod_eq_zero (i := i) (by simp [h]) (sub_self _)]
        simp
    rw [eq_top_iff, ← u.span_eq, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    obtain ⟨k, c, hc⟩ := move w' j b h4
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact rep_ne_zero r _ h3 (by rw [hc, zero_smul])
    exact (W.smul_mem_iff hc0).mp (hc ▸ hW _ _ h1)
  · have hx1 : σ x = 1 := perm_eq_one (n := t) _ (by rw [← map_pow, hx, map_one])
      ((Nat.coprime_factorial_iff ht.one_lt.ne').mpr (by rwa [ht.minFac_eq]))
    have hv : ∀ i, ∃ a : Fin m, r x (v i) = ζ ^ q ^ a.val • v i := by
      intro i
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hσ x i)
      rw [hx1, Equiv.Perm.one_apply] at hc
      by_contra! h
      refine v.ne_zero i (u.ext_elem fun a => ?_)
      rw [eig_coord hu hc.symm a (fun e => h a (by rw [← hc, ← e]))]
      simp
    refine ⟨hx1, fun i j => ?_⟩
    obtain ⟨a, ha⟩ := hv i
    obtain ⟨b, hb⟩ := hv j
    obtain ⟨k, c, hc⟩ := move _ a b ha
    obtain ⟨c', hc'⟩ := eig_line hμ hu hb
    have hc0 : c' ≠ 0 := by
      rintro rfl
      exact v.ne_zero j (by rw [hc', zero_smul])
    refine ⟨-(k : ℤ), ?_⟩
    rw [← map_zpow, zpow_neg, zpow_natCast, ← inv_pow]
    refine line_uniq v (rep_ne_zero r _ (v.ne_zero i)) (hσ _ i) ?_
    exact Submodule.mem_span_singleton.mpr ⟨c / c', by
      rw [hc, hc', smul_smul, div_mul_cancel₀ _ hc0]⟩

end ImprimitiveImage
end
section

namespace ImprimitiveImage

universe u

theorem digit_bound {m l e h c : ℕ} (hl : m * (e * (m - 1)) + 1 < l) (hh : 1 ≤ h) (hc : c ≤ m)
    (n : ℕ → ℕ) (hn : ∀ j, n j ≤ e * (m - 1)) :
    c * ∑ j ∈ Finset.range h, n j * l ^ j < l ^ h - 1 := by
  obtain ⟨x, rfl⟩ : ∃ x, l = x + 1 := ⟨l - 1, by omega⟩
  have h1 := geom_sum_mul_add x h
  have h2 : ∑ j ∈ Finset.range h, n j * (x + 1) ^ j ≤
      e * (m - 1) * ∑ j ∈ Finset.range h, (x + 1) ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hn j)
  have h3 : 0 < ∑ j ∈ Finset.range h, (x + 1) ^ j :=
    Finset.sum_pos (fun j _ => by positivity) ⟨0, Finset.mem_range.mpr hh⟩
  calc _ ≤ m * (e * (m - 1) * ∑ j ∈ Finset.range h, (x + 1) ^ j) := Nat.mul_le_mul hc h2
    _ = (m * (e * (m - 1))) * ∑ j ∈ Finset.range h, (x + 1) ^ j := by ring
    _ < x * ∑ j ∈ Finset.range h, (x + 1) ^ j := Nat.mul_lt_mul_of_pos_right (by omega) h3
    _ = _ := by rw [← h1, mul_comm]; rfl

theorem step3Wild : WildInertiaDigitBound.{u} := by
  intro F V I _ _ _ _ _ r m l e h _ P s ω v σ hl hle hh hP hI hω hdig hσ
  have hmm : m ≤ m ^ 2 := Nat.le_self_pow (by omega) m
  have hsq : m * (m - 1) + m = m ^ 2 := by
    cases m with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have hml : m < l ∧ m * (e * (m - 1)) + 1 < l ∧ Nat.Coprime e m.factorial := by
    rcases hle with ⟨rfl, h1⟩ | ⟨he, h1, h2⟩
    · exact ⟨by omega, by rw [one_mul]; omega, by simp⟩
    · have h3 := he.two_le
      refine ⟨by nlinarith, ?_, (Nat.coprime_factorial_iff he.one_lt.ne').mpr
        (by rwa [he.minFac_eq])⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa using hl.one_lt
      · rw [← hsq] at h2
        nlinarith
  obtain ⟨hml, hbd, hco⟩ := hml
  have huniq : ∀ g g', r g = r g' → σ g = σ g' := fun g g' hg => Equiv.ext fun i =>
    line_uniq v (rep_ne_zero r g (v.ne_zero i)) (hσ g i) (hg ▸ hσ g' i)
  have hPσ : ∀ g ∈ P, σ g = 1 := by
    intro g hg
    obtain ⟨k, hk⟩ := hP g hg
    refine perm_eq_one (n := l ^ k) _ ?_ (Nat.Coprime.pow_left k
      ((Nat.coprime_factorial_iff hl.one_lt.ne').mpr (by rwa [hl.minFac_eq])))
    rw [← map_pow, huniq (g ^ l ^ k) 1 (by rw [map_pow, hk, map_one]), map_one]
  have hse : σ (s ^ e) = 1 := by
    generalize s ^ e = g at hdig
    ext1 i
    by_contra hi
    set c := Function.minimalPeriod (σ g) i with hc
    have hper : i ∈ Function.periodicPts (σ g) := (σ g).injective.mem_periodicPts i
    have hc0 : 0 < c := Function.minimalPeriod_pos_of_mem_periodicPts hper
    have hc1 : c ≠ 1 := fun h1 => hi (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)
    have hcm : c ≤ m := by simpa using Function.minimalPeriod_le_card (f := σ g) (x := i)
    have hit : ∀ k, σ (g ^ k) i = (σ g)^[k] i := fun k => by rw [map_pow, Equiv.Perm.coe_pow]
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hσ (g ^ c) i)
    rw [hit, hc, Function.iterate_minimalPeriod, ← hc] at ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact rep_ne_zero r _ (v.ne_zero i) (by rw [← ha, zero_smul])
    have heig : ∀ μ : F, μ ^ c = a → Module.End.HasEigenvalue (r g) μ := by
      intro μ hμ
      have hμ0 : μ ≠ 0 := by
        rintro rfl
        exact ha0 (by rw [← hμ, zero_pow hc0.ne'])
      let w := ∑ k ∈ Finset.range c, μ ^ (c - 1 - k) • r (g ^ k) (v i)
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := w)
        ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h0 => ?_⟩
      · have h1 := Finset.sum_range_sub (fun k => μ ^ (c - k) • r (g ^ k) (v i)) c
        simp only [Nat.sub_self, pow_zero, one_smul, Nat.sub_zero, map_one,
          Module.End.one_apply, ← ha, hμ, sub_self] at h1
        rw [← sub_eq_zero, ← h1, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have := Finset.mem_range.mp hk
        rw [map_smul, smul_smul, ← pow_succ', pow_succ' g, map_mul, Module.End.mul_apply,
          show c - 1 - k + 1 = c - k by omega, show c - 1 - k = c - (k + 1) by omega]
      · have h1 := congrArg (fun y => v.repr y i) h0
        simp only [w, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
          map_zero, Finsupp.zero_apply] at h1
        rw [Finset.sum_eq_single 0] at h1
        · simp [hμ0] at h1
        · intro k hk hk0
          obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hσ (g ^ k) i)
          have hne : σ (g ^ k) i ≠ i := by
            rw [hit]
            exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod hk0 (Finset.mem_range.mp hk)
          rw [← hb]
          simp [hne, -map_pow]
        · intro h2
          exact absurd (Finset.mem_range.mpr hc0) h2
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq a hc0
    have hcF : NeZero (c : F) := ⟨fun h0 => by
      have := Nat.le_of_dvd hc0 ((CharP.cast_eq_zero_iff F l c).mp h0)
      omega⟩
    have : NeZero c := ⟨hc0.ne'⟩
    obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F c
    have hμ' : (μ * ξ) ^ c = a := by rw [mul_pow, hμ, hξ.pow_eq_one, mul_one]
    obtain ⟨n, hn, e1⟩ := hdig μ (heig μ hμ)
    obtain ⟨n', hn', e2⟩ := hdig _ (heig _ hμ')
    have e3 := hω.pow_inj (digit_bound hbd hh hcm n hn) (digit_bound hbd hh hcm n' hn')
      (by rw [pow_mul', pow_mul', ← e1, ← e2, hμ, hμ'])
    rw [← Nat.eq_of_mul_eq_mul_left hc0 e3, ← e1] at e2
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      exact ha0 (by rw [← hμ, zero_pow hc0.ne'])
    exact hξ.ne_one (by omega) (mul_left_cancel₀ hμ0 (by rw [e2, mul_one]))
  have hs : σ s = 1 := perm_eq_one _ (by rw [← map_pow, hse]) hco
  ext1 g
  obtain ⟨a, ha, n, hn⟩ := hI g
  rw [huniq g (a * s ^ n) (by rw [hn, map_mul, map_pow]), map_mul, map_pow, hs, hPσ a ha]
  simp

end ImprimitiveImage
end
