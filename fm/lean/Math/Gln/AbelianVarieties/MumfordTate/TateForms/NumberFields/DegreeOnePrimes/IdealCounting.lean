import Mathlib

open Filter
noncomputable section
namespace MumfordTateTateForms.LG

section LGEPbAux
open NumberField Ideal UniqueFactorizationMonoid
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

def CountedIdealFinset (n : ℕ) : Finset (Ideal (𝓞 K)) := (Ideal.finite_setOfPred_absNorm_eq n).toFinset

def IdealVonMangoldt (I : Ideal (𝓞 K)) : ℝ :=
  if IsPrimePow I then Real.log (absNorm (Ideal.radical I)) else 0

def IdealCountingSequence (n : ℕ) : ℝ := ∑ I ∈ CountedIdealFinset K n, IdealVonMangoldt K I

variable {K}

theorem mem_idealsOfNorm_iff {n : ℕ} {I : Ideal (𝓞 K)} : I ∈ CountedIdealFinset K n ↔ absNorm I = n := by
  simp [CountedIdealFinset]

theorem two_le_absNorm_of_prime {P : Ideal (𝓞 K)} (hP : Prime P) : 2 ≤ absNorm P := by
  have h0 : absNorm P ≠ 0 := by
    rw [Ne, absNorm_eq_zero_iff]; exact hP.ne_zero
  have h1 : absNorm P ≠ 1 := by
    rw [Ne, absNorm_eq_one_iff]; exact (isPrime_of_prime hP).ne_top
  omega

theorem radical_prime_ideal_pow {P : Ideal (𝓞 K)} (hP : Prime P) {k : ℕ} (hk : 0 < k) :
    Ideal.radical (P ^ k) = P := by
  rw [Ideal.radical_pow P hk.ne', (isPrime_of_prime hP).radical]

theorem idealVonMangoldt_nonneg (I : Ideal (𝓞 K)) : 0 ≤ IdealVonMangoldt K I := by
  unfold IdealVonMangoldt
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem prime_ideal_pow_inj {P Q : Ideal (𝓞 K)} (hP : Prime P) (hQ : Prime Q) {k m : ℕ} (hk : 0 < k)
    (hm : 0 < m) (h : P ^ k = Q ^ m) : P = Q ∧ k = m := by
  have hPQ : P = Q := by
    rw [← radical_prime_ideal_pow hP hk, ← radical_prime_ideal_pow hQ hm, h]
  subst hPQ
  refine ⟨rfl, ?_⟩
  have h2 := congrArg absNorm h
  rw [map_pow, map_pow] at h2
  exact Nat.pow_right_injective (two_le_absNorm_of_prime hP) h2

theorem sum_idealVonMangoldt_divisors_eq_log_absNorm {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (D : Finset (Ideal (𝓞 K)))
    (hD : ∀ J, J ∈ D ↔ J ∣ I) : ∑ J ∈ D, IdealVonMangoldt K J = Real.log (absNorm I) := by
  have hI0 : I ≠ 0 := hI
  have hprod : (normalizedFactors I).prod = I := by
    rw [← associated_iff_eq]; exact prod_normalizedFactors hI0
  have hcnt : ∀ P ∈ normalizedFactors I, ∀ k : ℕ,
      P ^ k ∣ I ↔ k ≤ (normalizedFactors I).count P := by
    intro P hP k
    have hirr := (prime_of_normalized_factor P hP).irreducible
    rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hirr hI0,
      normalize_eq]
    exact Nat.cast_le
  have hL : ∑ J ∈ D, IdealVonMangoldt K J =
      ∑ J ∈ D.filter IsPrimePow, Real.log (absNorm (Ideal.radical J)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun J _ => ?_
    unfold IdealVonMangoldt
    by_cases h : IsPrimePow J <;> simp [h]
  have hR : Real.log (absNorm I) = ∑ P ∈ (normalizedFactors I).toFinset,
      ((normalizedFactors I).count P : ℝ) * Real.log (absNorm P) := by
    conv_lhs => rw [← hprod, Finset.prod_multiset_count]
    rw [map_prod, Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun P _ => ?_
      rw [map_pow, Nat.cast_pow, Real.log_pow]
    · intro P hP
      have h2 := two_le_absNorm_of_prime (prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP))
      simp only [map_pow, Nat.cast_pow]
      exact pow_ne_zero _ (by exact_mod_cast (by omega : absNorm P ≠ 0))
  have hR2 : ∑ P ∈ (normalizedFactors I).toFinset,
      ((normalizedFactors I).count P : ℝ) * Real.log (absNorm P) =
      ∑ x ∈ (normalizedFactors I).toFinset.sigma
        (fun P => Finset.Icc 1 ((normalizedFactors I).count P)), Real.log (absNorm x.1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [hL, hR, hR2]
  symm
  refine Finset.sum_bij (fun x _ => x.1 ^ x.2) ?_ ?_ ?_ ?_
  · rintro ⟨P, k⟩ hx
    rw [Finset.mem_sigma, Multiset.mem_toFinset, Finset.mem_Icc] at hx
    dsimp only at hx
    rw [Finset.mem_filter, hD]
    exact ⟨(hcnt P hx.1 k).2 hx.2.2,
      ⟨P, k, prime_of_normalized_factor P hx.1, by omega, rfl⟩⟩
  · rintro ⟨P, k⟩ hx ⟨Q, m⟩ hy h
    rw [Finset.mem_sigma, Multiset.mem_toFinset, Finset.mem_Icc] at hx hy
    dsimp only at hx hy
    obtain ⟨rfl, rfl⟩ := prime_ideal_pow_inj (prime_of_normalized_factor P hx.1)
      (prime_of_normalized_factor Q hy.1) hx.2.1 hy.2.1 h
    rfl
  · intro J hJ
    rw [Finset.mem_filter, hD] at hJ
    obtain ⟨hdvd, P, k, hP, hk, rfl⟩ := hJ
    have hPI : P ∣ I := (dvd_pow_self P hk.ne').trans hdvd
    obtain ⟨q, hq, hPq⟩ := exists_mem_normalizedFactors_of_dvd hI0 hP.irreducible hPI
    rw [associated_iff_eq] at hPq
    subst hPq
    exact ⟨⟨P, k⟩, Finset.mem_sigma.2 ⟨Multiset.mem_toFinset.2 hq,
      Finset.mem_Icc.2 ⟨hk, (hcnt P hq k).1 hdvd⟩⟩, rfl⟩
  · rintro ⟨P, k⟩ hx
    rw [Finset.mem_sigma, Multiset.mem_toFinset, Finset.mem_Icc] at hx
    dsimp only at hx
    show Real.log (absNorm P) = Real.log (absNorm (Ideal.radical (P ^ k)))
    rw [radical_prime_ideal_pow (prime_of_normalized_factor P hx.1) (by omega)]

theorem card_idealsOfNorm_div_eq_card_filter_dvd {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) {J : Ideal (𝓞 K)} (hJ : absNorm J = d) :
    (CountedIdealFinset K (n / d)).card = ((CountedIdealFinset K n).filter (J ∣ ·)).card := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
  have hJ0 : J ≠ 0 := fun h => by rw [h, map_zero] at hJ; omega
  refine Finset.card_bij (fun L _ => J * L) ?_ ?_ ?_
  · intro L hL
    rw [mem_idealsOfNorm_iff] at hL
    rw [Finset.mem_filter, mem_idealsOfNorm_iff, map_mul, hJ, hL]
    exact ⟨Nat.mul_div_cancel' hd, dvd_mul_right J L⟩
  · intro L1 _ L2 _ h
    exact mul_left_cancel₀ hJ0 h
  · intro I hI
    rw [Finset.mem_filter, mem_idealsOfNorm_iff] at hI
    obtain ⟨hIn, L, rfl⟩ := hI
    refine ⟨L, ?_, rfl⟩
    rw [mem_idealsOfNorm_iff]
    rw [map_mul, hJ] at hIn
    rw [← hIn, Nat.mul_div_cancel_left _ hd0]

theorem card_idealsOfNorm_mul_log_eq_convolution {n : ℕ} (hn : n ≠ 0) :
    ((CountedIdealFinset K n).card : ℝ) * Real.log n =
      ∑ d ∈ n.divisorsAntidiagonal, IdealCountingSequence K d.1 * ((CountedIdealFinset K d.2).card : ℝ) := by
  have hmemU : ∀ J, J ∈ n.divisors.biUnion (CountedIdealFinset K) ↔ absNorm J ∣ n := by
    intro J
    simp only [Finset.mem_biUnion, Nat.mem_divisors, mem_idealsOfNorm_iff]
    constructor
    · rintro ⟨d, ⟨hd, -⟩, rfl⟩; exact hd
    · intro h; exact ⟨_, ⟨h, hn⟩, rfl⟩
  have hR : ∑ i ∈ n.divisors, IdealCountingSequence K i * ((CountedIdealFinset K (n / i)).card : ℝ) =
      ∑ J ∈ n.divisors.biUnion (CountedIdealFinset K),
        ∑ I ∈ (CountedIdealFinset K n).filter (J ∣ ·), IdealVonMangoldt K J := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun d hd => ?_
      rw [IdealCountingSequence, Finset.sum_mul]
      refine Finset.sum_congr rfl fun J hJ => ?_
      rw [mem_idealsOfNorm_iff] at hJ
      rw [Finset.sum_const, nsmul_eq_mul, card_idealsOfNorm_div_eq_card_filter_dvd hn (Nat.dvd_of_mem_divisors hd) hJ]
      ring
    · intro d1 _ d2 _ hne
      show Disjoint (CountedIdealFinset K d1) (CountedIdealFinset K d2)
      rw [Finset.disjoint_left]
      intro J h1 h2
      rw [mem_idealsOfNorm_iff] at h1 h2
      exact hne (h1.symm.trans h2)
  have hswap : ∑ J ∈ n.divisors.biUnion (CountedIdealFinset K),
        ∑ I ∈ (CountedIdealFinset K n).filter (J ∣ ·), IdealVonMangoldt K J =
      ∑ I ∈ CountedIdealFinset K n, ∑ J ∈ (n.divisors.biUnion (CountedIdealFinset K)).filter (· ∣ I),
        IdealVonMangoldt K J := by
    apply Finset.sum_comm'
    intro J I
    simp only [Finset.mem_filter]
    tauto
  have hL : ((CountedIdealFinset K n).card : ℝ) * Real.log n = ∑ I ∈ CountedIdealFinset K n,
      ∑ J ∈ (n.divisors.biUnion (CountedIdealFinset K)).filter (· ∣ I), IdealVonMangoldt K J := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [mem_idealsOfNorm_iff] at hI
    have hI0 : I ≠ ⊥ := fun h => by rw [h, absNorm_bot] at hI; exact hn hI.symm
    rw [sum_idealVonMangoldt_divisors_eq_log_absNorm hI0 _ ?_, hI]
    intro J
    rw [Finset.mem_filter, hmemU]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [← hI]
      exact map_dvd absNorm h
  rw [hL, Nat.sum_divisorsAntidiagonal (fun i j => IdealCountingSequence K i * ((CountedIdealFinset K j).card : ℝ)), hR,
    hswap]

theorem exists_absNorm_prime_eq_prime_pow {P : Ideal (𝓞 K)} (hP : Prime P) :
    ∃ p f : ℕ, p.Prime ∧ 0 < f ∧ absNorm P = p ^ f := by
  have hmax : P.IsMaximal := (isPrime_of_prime hP).isMaximal hP.ne_zero
  letI := Ideal.Quotient.field P
  have hfin : Finite (𝓞 K ⧸ P) :=
    (absNorm_ne_zero_iff P).1 (by rw [Ne, absNorm_eq_zero_iff]; exact hP.ne_zero)
  letI := Fintype.ofFinite (𝓞 K ⧸ P)
  obtain ⟨p, -, f, hp, hcard⟩ := FiniteField.card' (𝓞 K ⧸ P)
  refine ⟨p, f, hp, f.pos, ?_⟩
  have hc : Nat.card (𝓞 K ⧸ P) = p ^ (f : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
  rw [absNorm_apply, Submodule.cardQuot_apply]
  exact hc

theorem nonempty_ringHom_zmod_of_absNorm_prime {P : Ideal (𝓞 K)} {q : ℕ} (hq : q.Prime) (hP0 : P ≠ ⊥) (hN : absNorm P = q) :
    Nonempty (𝓞 K →+* ZMod q) := by
  have hfin : Finite (𝓞 K ⧸ P) :=
    (absNorm_ne_zero_iff P).1 (by rw [Ne, absNorm_eq_zero_iff]; exact hP0)
  letI := Fintype.ofFinite (𝓞 K ⧸ P)
  have hc : Fintype.card (𝓞 K ⧸ P) = q := by
    rw [← Nat.card_eq_fintype_card, ← hN, absNorm_apply, Submodule.cardQuot_apply]
  exact ⟨(ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hq hc).symm.toRingHom.comp (Ideal.Quotient.mk P)⟩

theorem normVonMangoldt_le_finrank_mul_vonMangoldt (n : ℕ) :
    IdealCountingSequence K n ≤ Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n := by
  have hvm : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hL : IdealCountingSequence K n = ∑ I ∈ (CountedIdealFinset K n).filter IsPrimePow,
      Real.log (absNorm (Ideal.radical I)) := by
    rw [IdealCountingSequence, Finset.sum_filter]
    refine Finset.sum_congr rfl fun J _ => ?_
    unfold IdealVonMangoldt
    by_cases h : IsPrimePow J <;> simp [h]
  have hmemF : ∀ I ∈ (CountedIdealFinset K n).filter IsPrimePow,
      ∃ P k, Prime P ∧ 0 < k ∧ P ^ k = I ∧ absNorm I = n := by
    intro I hI
    rw [Finset.mem_filter, mem_idealsOfNorm_iff] at hI
    obtain ⟨hIn, P, k, hP, hk, rfl⟩ := hI
    exact ⟨P, k, hP, hk, rfl, hIn⟩
  rcases ((CountedIdealFinset K n).filter IsPrimePow).eq_empty_or_nonempty with hE | ⟨I0, hI0⟩
  · rw [hL, hE, Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) hvm
  obtain ⟨P0, k0, hP0, hk0, rfl, hn0⟩ := hmemF I0 hI0
  obtain ⟨p, f, hp, hf, hNP0⟩ := exists_absNorm_prime_eq_prime_pow hP0
  have hn : n = p ^ (f * k0) := by rw [← hn0, map_pow, hNP0, ← pow_mul]
  have hvmn : ArithmeticFunction.vonMangoldt n = Real.log p := by
    rw [hn, ArithmeticFunction.vonMangoldt_apply_pow (Nat.mul_pos hf hk0).ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hdvdp : ∀ I ∈ (CountedIdealFinset K n).filter IsPrimePow,
      Ideal.radical I ∣ Ideal.span {(p : 𝓞 K)} := by
    intro I hI
    obtain ⟨P, k, hP, hk, rfl, hIn⟩ := hmemF I hI
    rw [radical_prime_ideal_pow hP hk, Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
    have h1 : absNorm P ∣ p ^ (f * k0) := by
      rw [← hn, ← hIn, map_pow]; exact dvd_pow_self _ hk.ne'
    obtain ⟨j, -, hj'⟩ := (Nat.dvd_prime_pow hp).1 h1
    have hmem := absNorm_mem P
    rw [hj', Nat.cast_pow] at hmem
    exact (isPrime_of_prime hP).mem_of_pow_mem j hmem
  have hinj : Set.InjOn (fun I => Ideal.radical I)
      (((CountedIdealFinset K n).filter IsPrimePow : Finset (Ideal (𝓞 K))) : Set (Ideal (𝓞 K))) := by
    intro I hI J hJ hIJ
    obtain ⟨P, k, hP, hk, rfl, hIn⟩ := hmemF I hI
    obtain ⟨Q, m, hQ, hm, rfl, hJn⟩ := hmemF J hJ
    simp only [radical_prime_ideal_pow hP hk, radical_prime_ideal_pow hQ hm] at hIJ
    subst hIJ
    rw [map_pow] at hIn hJn
    rw [Nat.pow_right_injective (two_le_absNorm_of_prime hP) (hIn.trans hJn.symm)]
  have hprod : ∏ I ∈ (CountedIdealFinset K n).filter IsPrimePow, Ideal.radical I ∣
      Ideal.span {(p : 𝓞 K)} := by
    apply Finset.prod_dvd_of_coprime
    · intro I hI J hJ hne
      have hne' : Ideal.radical I ≠ Ideal.radical J := fun h => hne (hinj hI hJ h)
      obtain ⟨P, k, hP, hk, rfl, -⟩ := hmemF I hI
      obtain ⟨Q, m, hQ, hm, rfl, -⟩ := hmemF J hJ
      rw [radical_prime_ideal_pow hP hk, radical_prime_ideal_pow hQ hm] at hne'
      show IsCoprime (Ideal.radical (P ^ k)) (Ideal.radical (Q ^ m))
      rw [radical_prime_ideal_pow hP hk, radical_prime_ideal_pow hQ hm, Ideal.isCoprime_iff_sup_eq]
      exact Ideal.IsMaximal.coprime_of_ne ((isPrime_of_prime hP).isMaximal hP.ne_zero)
        ((isPrime_of_prime hQ).isMaximal hQ.ne_zero) hne'
    · exact hdvdp
  have hpos : 0 < ∏ I ∈ (CountedIdealFinset K n).filter IsPrimePow, absNorm (Ideal.radical I) := by
    refine Finset.prod_pos fun I hI => ?_
    obtain ⟨P, k, hP, hk, rfl, -⟩ := hmemF I hI
    rw [radical_prime_ideal_pow hP hk]
    have := two_le_absNorm_of_prime hP
    omega
  have hle : ∏ I ∈ (CountedIdealFinset K n).filter IsPrimePow, absNorm (Ideal.radical I) ≤
      p ^ Module.finrank ℚ K := by
    have h := map_dvd absNorm hprod
    rw [map_prod, absNorm_span_natCast, NumberField.RingOfIntegers.rank] at h
    exact Nat.le_of_dvd (pow_pos hp.pos _) h
  rw [hL, hvmn]
  calc ∑ I ∈ (CountedIdealFinset K n).filter IsPrimePow, Real.log (absNorm (Ideal.radical I))
      = Real.log ((∏ I ∈ (CountedIdealFinset K n).filter IsPrimePow, absNorm (Ideal.radical I) : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod]
        intro I hI
        obtain ⟨P, k, hP, hk, rfl, -⟩ := hmemF I hI
        rw [radical_prime_ideal_pow hP hk]
        have := two_le_absNorm_of_prime hP
        exact Nat.cast_ne_zero.2 (by omega)
    _ ≤ Real.log ((p ^ Module.finrank ℚ K : ℕ) : ℝ) := by
        apply Real.log_le_log
        · exact_mod_cast hpos
        · exact_mod_cast hle
    _ = Module.finrank ℚ K * Real.log p := by rw [Nat.cast_pow, Real.log_pow]

variable (K) in
theorem tendsto_card_idealsOfNorm_div_dedekindZeta_residue : Tendsto (fun x : ℕ => (∑ n ∈ Finset.Icc 1 x, ((CountedIdealFinset K n).card : ℝ)) / x)
    atTop (nhds (dedekindZeta_residue K)) := by
  have hc : ∀ n, ((CountedIdealFinset K n).card : ℝ) =
      (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) := fun n =>
    congrArg Nat.cast (Nat.card_eq_card_finite_toFinset (Ideal.finite_setOfPred_absNorm_eq n)).symm
  simp_rw [hc]
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

end LGEPbAux

theorem idealData (K : Type) [Field K] [NumberField K] : ∃ (a Λ : ℕ → ℝ) (ρ : ℝ), 0 < ρ ∧ (∀ n, 0 ≤ a n) ∧ (∀ n, 0 ≤ Λ n) ∧
    (∀ n, n ≠ 0 → a n * Real.log n = ∑ d ∈ n.divisorsAntidiagonal, Λ d.1 * a d.2) ∧
    Tendsto (fun x : ℕ => (∑ n ∈ Finset.Icc 1 x, a n) / x) atTop (nhds ρ) ∧
    (∀ n, Λ n ≤ Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n) ∧
    ∀ q, q.Prime → Λ q ≠ 0 → Nonempty (NumberField.RingOfIntegers K →+* ZMod q) := by
  refine ⟨fun n => ((CountedIdealFinset K n).card : ℝ), IdealCountingSequence K, NumberField.dedekindZeta_residue K,
    NumberField.dedekindZeta_residue_pos K, fun n => Nat.cast_nonneg _,
    fun n => Finset.sum_nonneg fun I _ => idealVonMangoldt_nonneg I, fun n hn => card_idealsOfNorm_mul_log_eq_convolution hn,
    tendsto_card_idealsOfNorm_div_dedekindZeta_residue K, fun n => normVonMangoldt_le_finrank_mul_vonMangoldt n, ?_⟩
  intro q hq hne
  obtain ⟨I, hI, hIne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [mem_idealsOfNorm_iff] at hI
  unfold IdealVonMangoldt at hIne
  split_ifs at hIne with h
  · obtain ⟨P, k, hP, hk, rfl⟩ := h
    rw [map_pow] at hI
    obtain ⟨hPq, -⟩ := (Nat.Prime.pow_eq_iff hq).1 hI
    exact nonempty_ringHom_zmod_of_absNorm_prime hq hP.ne_zero hPq
  · exact absurd rfl hIne

end MumfordTateTateForms.LG
