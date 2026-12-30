import Gln.ForMathlib.NumberTheory.PrimeIdealTheorem.Defs
import Gln.ForMathlib.NumberTheory.Nagell.PrimeIdeals

open NumberField Finset ArithmeticFunction
open scoped LSeries.notation

namespace Science.PrimeIdealTheorem

open Science.HeckeCharacters (idealsUpTo)
open Science.HeckeL Science.Nagell

variable {K : Type*} [Field K] [NumberField K]

private theorem exists_of_idealMangoldt_ne_zero {a : Ideal (𝓞 K)} (h : idealMangoldt a ≠ 0) :
    ∃ (P : Ideal (𝓞 K)) (k : ℕ), P.IsPrime ∧ P ≠ ⊥ ∧ k ≠ 0 ∧ P ^ k = a := by
  unfold idealMangoldt at h
  split_ifs at h with h1
  · obtain ⟨P, k, hP, hk, e⟩ := h1
    exact ⟨P, k, Ideal.isPrime_of_prime hP, hP.ne_zero, hk.ne', e⟩
  · exact absurd rfl h

open scoped Classical in
theorem idealCoeff_eq_sum (f : Ideal (𝓞 K) → ℂ) {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : (n : ℝ) ≤ x) :
    idealCoeff f n = ∑ a ∈ (idealsUpTo K x).filter (fun a => Ideal.absNorm a = n), f a := by
  rw [idealCoeff, ← finsum_mem_coe_finset]
  refine finsum_mem_congr (Set.ext fun a => ?_) fun _ _ => rfl
  simp only [Set.mem_ofPred_eq, coe_filter, mem_idealsUpTo_iff]
  refine ⟨fun h => ⟨⟨?_, h ▸ hx⟩, h⟩, fun h => h.2⟩
  rintro rfl
  exact hn (by simpa using h.symm)

theorem idealCoeff_zero (f : Ideal (𝓞 K) → ℂ) : idealCoeff f 0 = f ⊥ := by
  have : {a : Ideal (𝓞 K) | Ideal.absNorm a = 0} = {⊥} := by
    ext a; simp [Ideal.absNorm_eq_zero_iff]
  rw [idealCoeff, this, finsum_mem_singleton]

theorem idealCoeff_one (f : Ideal (𝓞 K) → ℂ) : idealCoeff f 1 = f ⊤ := by
  have : {a : Ideal (𝓞 K) | Ideal.absNorm a = 1} = {⊤} := by
    ext a; simp [Ideal.absNorm_eq_one_iff]
  rw [idealCoeff, this, finsum_mem_singleton]

theorem absNorm_mem_Icc {x : ℝ} {a : Ideal (𝓞 K)} (h : a ∈ idealsUpTo K x) :
    Ideal.absNorm a ∈ Icc 1 ⌊x⌋₊ := by
  obtain ⟨h1, h2⟩ := mem_idealsUpTo_iff.1 h
  exact mem_Icc.2 ⟨Nat.pos_of_ne_zero fun h => h1 (Ideal.absNorm_eq_zero_iff.1 h), Nat.le_floor h2⟩

theorem sum_idealCoeff_mul (f : Ideal (𝓞 K) → ℂ) (g : ℕ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, idealCoeff f n * g n = ∑ a ∈ idealsUpTo K x, f a * g (Ideal.absNorm a) := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := idealsUpTo K x) (t := Icc 1 ⌊x⌋₊) (g := fun a => Ideal.absNorm a)
    fun a h => absNorm_mem_Icc h]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨h1, h2⟩ := mem_Icc.1 hn
  rw [idealCoeff_eq_sum f (by omega) ((Nat.le_floor_iff hx).1 h2), sum_mul]
  refine sum_congr (by congr) fun a ha => ?_
  rw [(mem_filter.1 ha).2]

theorem sum_idealMangoldt_le (S : Finset (Ideal (𝓞 K))) {n : ℕ} (hS : ∀ a ∈ S, Ideal.absNorm a = n) :
    ∑ a ∈ S, idealMangoldt a ≤ Module.finrank ℚ K * vonMangoldt n := by
  classical
  rw [← sum_filter_ne_zero]
  set T := S.filter (fun a => idealMangoldt a ≠ 0) with hT
  rcases T.eq_empty_or_nonempty with h | ⟨a₀, ha₀⟩
  · rw [h, sum_empty]; exact mul_nonneg (Nat.cast_nonneg _) vonMangoldt_nonneg
  have key : ∀ a ∈ T, ∃ (k p m : ℕ), a.radical.IsPrime ∧ a.radical ≠ ⊥ ∧ k ≠ 0 ∧ a.radical ^ k = a ∧
      (p : 𝓞 K) ∈ a.radical ∧ p.Prime ∧ m ≠ 0 ∧ n = p ^ m := by
    intro a ha
    obtain ⟨h1, h2⟩ := mem_filter.1 ha
    obtain ⟨P, k, hP, h0, hk, rfl⟩ := exists_of_idealMangoldt_ne_zero h2
    have := hP.isMaximal h0
    obtain ⟨p, m, hm, hmem, hp, e⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    rw [Ideal.radical_pow _ hk, hP.radical]
    refine ⟨k, p, m * k, hP, h0, hk, rfl, hmem, hp, by positivity, ?_⟩
    rw [← hS _ h1, map_pow, e, pow_mul]
  obtain ⟨-, p, m, -, -, -, -, -, hp, hm, hn⟩ := key a₀ ha₀
  have hinj : Set.InjOn (fun a : Ideal (𝓞 K) => a.radical) T := by
    intro a ha b hb e
    obtain ⟨k, -, -, h1, h2, -, h3, -⟩ := key a ha
    obtain ⟨l, -, -, -, -, -, h4, -⟩ := key b hb
    have e' : a.radical = b.radical := e
    have : Ideal.absNorm a = Ideal.absNorm b := by
      rw [hS a (mem_filter.1 ha).1, hS b (mem_filter.1 hb).1]
    rw [← h3, ← h4, ← e', map_pow, map_pow] at this
    rw [← h3, ← h4, ← e',
      Nat.pow_right_injective (HeightOneSpectrum.one_lt_absNorm ⟨_, h1, h2⟩) this]
  have hd : ∏ P ∈ T.image (fun a => a.radical), P ∣ Ideal.span {(p : 𝓞 K)} := by
    refine Finset.prod_primes_dvd _ (fun P hP => ?_) (fun P hP => ?_)
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hP
      obtain ⟨-, -, -, h1, h2, -⟩ := key a ha
      exact Ideal.prime_of_isPrime h2 h1
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hP
      obtain ⟨-, q, l, -, -, -, -, h3, hq, hl, e⟩ := key a ha
      have h1 : q ∣ p ^ m := by rw [← hn, e]; exact dvd_pow_self _ hl
      rw [Ideal.dvd_span_singleton, ← (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h1)]
      exact h3
  have h2 := map_dvd Ideal.absNorm hd
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank, prod_image hinj] at h2
  have h3 : ((∏ a ∈ T, Ideal.absNorm a.radical : ℕ) : ℝ) ≤ (p : ℝ) ^ Module.finrank ℚ K := by
    exact_mod_cast Nat.le_of_dvd (pow_pos hp.pos _) h2
  have hpos : ∀ a ∈ T, (0 : ℝ) < Ideal.absNorm a.radical := fun a ha => by
    obtain ⟨-, -, -, -, h2, -⟩ := key a ha
    exact absNorm_pos h2
  rw [hn, vonMangoldt_apply_pow hm, vonMangoldt_apply_prime hp, ← Real.log_pow]
  rw [Nat.cast_prod] at h3
  refine le_trans (le_of_eq ?_) (Real.log_le_log (prod_pos hpos) h3)
  rw [Real.log_prod fun a ha => (hpos a ha).ne']
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨k, -, -, h1, h2, hk, h3, -⟩ := key a ha
  conv_lhs => rw [← h3]
  exact idealMangoldt_pow h1 h2 hk

open scoped Classical in
theorem sum_dvd_idealMangoldt {x : ℝ} {I : Ideal (𝓞 K)} (hI : I ∈ idealsUpTo K x) :
    ∑ D ∈ (idealsUpTo K x).filter (· ∣ I), idealMangoldt D = Real.log (Ideal.absNorm I) := by
  obtain ⟨h0, hx⟩ := mem_idealsUpTo_iff.1 hI
  have hn0 : Ideal.absNorm I ≠ 0 := fun e => h0 (Ideal.absNorm_eq_zero_iff.1 e)
  have hle : ∀ D : Ideal (𝓞 K), D ∣ I → Ideal.absNorm D ≤ Ideal.absNorm I := fun D hD =>
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (map_dvd _ hD)
  have hmem : ∀ D : Ideal (𝓞 K), D ∣ I → D ∈ idealsUpTo K x := fun D hD =>
    mem_idealsUpTo_iff.2 ⟨ne_zero_of_dvd_ne_zero h0 hD, (Nat.cast_le.2 (hle D hD)).trans hx⟩
  rw [log_absNorm_eq_sum hI, ← sum_product', ← sum_filter, ← sum_filter_ne_zero]
  symm
  refine sum_bij (fun z _ => z.1 ^ (z.2 + 1)) ?_ ?_ ?_ ?_
  · rintro ⟨P, k⟩ hz
    simp only [mem_filter, mem_product] at hz ⊢
    have hP0 := (mem_idealsUpTo_iff.1 hz.1.1.1).1
    refine ⟨⟨hmem _ hz.2, hz.2⟩, ?_⟩
    rw [idealMangoldt_pow hz.1.1.2 hP0 (by omega)]
    have : (2 : ℝ) ≤ Ideal.absNorm P := by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm ⟨_, hz.1.1.2, hP0⟩ : 2 ≤ _)
    exact (Real.log_pos (by linarith)).ne'
  · rintro ⟨P, k⟩ hz ⟨Q, l⟩ hw e
    simp only [mem_filter, mem_product] at hz hw e
    have e1 : P = Q := by
      have := congrArg Ideal.radical e
      rwa [Ideal.radical_pow _ (by omega), Ideal.radical_pow _ (by omega), hz.1.1.2.radical,
        hw.1.1.2.radical] at this
    subst e1
    have := congrArg Ideal.absNorm e
    rw [map_pow, map_pow] at this
    have := Nat.pow_right_injective
      (HeightOneSpectrum.one_lt_absNorm ⟨_, hz.1.1.2, (mem_idealsUpTo_iff.1 hz.1.1.1).1⟩) this
    simpa using this
  · intro D hD
    simp only [mem_filter] at hD
    obtain ⟨P, k, hP, hP0, hk, rfl⟩ := exists_of_idealMangoldt_ne_zero hD.2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    refine ⟨(P, k), ?_, rfl⟩
    simp only [mem_filter, mem_product, mem_range]
    refine ⟨⟨⟨hmem _ ((dvd_pow_self P hk).trans hD.1.2), hP⟩, ?_⟩, hD.1.2⟩
    have h1 := (hle _ hD.1.2).trans (Nat.le_floor hx)
    rw [map_pow] at h1
    have : k.succ < Ideal.absNorm P ^ k.succ := Nat.lt_pow_self (HeightOneSpectrum.one_lt_absNorm ⟨_, hP, hP0⟩)
    omega
  · rintro ⟨P, k⟩ hz
    simp only [mem_filter, mem_product] at hz ⊢
    exact (idealMangoldt_pow hz.1.1.2 (mem_idealsUpTo_iff.1 hz.1.1.1).1 (by omega)).symm

theorem convolution_mangoldtCoeff (χ : Ideal (𝓞 K) →*₀ ℂ) :
    mangoldtCoeff χ ⍟ idealCoeff χ = LSeries.logMul (idealCoeff χ) := by
  classical
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.convolution_map_zero, LSeries.logMul]
  set S := idealsUpTo K (n : ℝ) with hS
  set U := (S ×ˢ S).filter (fun z => Ideal.absNorm (z.1 * z.2) = n) with hU
  have e1 : (mangoldtCoeff χ ⍟ idealCoeff χ) n = ∑ z ∈ U, χ (z.1 * z.2) * (idealMangoldt z.1 : ℂ) := by
    rw [LSeries.convolution_def, ← sum_fiberwise_of_maps_to (s := U) (t := n.divisorsAntidiagonal)
      (g := fun z => (Ideal.absNorm z.1, Ideal.absNorm z.2))
      fun z hz => Nat.mem_divisorsAntidiagonal.2 ⟨by simpa using (mem_filter.1 hz).2, hn⟩]
    refine sum_congr rfl fun w hw => ?_
    obtain ⟨hw1, -⟩ := Nat.mem_divisorsAntidiagonal.1 hw
    have h1 : w.1 ≠ 0 := by rintro h; simp [h] at hw1; omega
    have h2 : w.2 ≠ 0 := by rintro h; simp [h] at hw1; omega
    have h3 : (w.1 : ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨_, hw1.symm⟩
    have h4 : (w.2 : ℝ) ≤ n := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨w.1, by rw [mul_comm]; exact hw1.symm⟩
    rw [mangoldtCoeff, idealCoeff_eq_sum _ h1 h3, idealCoeff_eq_sum _ h2 h4, sum_mul_sum, ← sum_product']
    refine sum_congr ?_ fun z _ => by rw [map_mul]; ring
    ext z
    simp only [hU, mem_filter, mem_product, map_mul, Prod.ext_iff, ← hS]
    exact ⟨fun h => ⟨⟨⟨h.1.1, h.2.1⟩, by rw [h.1.2, h.2.2, hw1]⟩, h.1.2, h.2.2⟩,
      fun h => ⟨⟨h.1.1.1, h.2.1⟩, h.1.1.2, h.2.2⟩⟩
  rw [e1, LSeries.logMul, idealCoeff_eq_sum _ hn le_rfl, mul_sum,
    ← sum_fiberwise_of_maps_to (s := U) (t := S.filter (fun a => Ideal.absNorm a = n)) (g := fun z => z.1 * z.2)]
  · refine sum_congr rfl fun I hI => ?_
    obtain ⟨hI1, hI2⟩ := mem_filter.1 hI
    rw [← hI2, ← Complex.natCast_log, ← sum_dvd_idealMangoldt hI1, Complex.ofReal_sum, sum_mul]
    have hI0 := (mem_idealsUpTo_iff.1 hI1).1
    refine sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [hU, mem_filter, mem_product] at hz ⊢
      exact ⟨hz.1.1.1, ⟨_, hz.2.symm⟩⟩
    · intro z hz w hw e
      have hz2 := (mem_filter.1 hz).2
      have hw2 := (mem_filter.1 hw).2
      refine Prod.ext e (mul_left_cancel₀ (a := z.1) (left_ne_zero_of_mul (hz2 ▸ hI0)) ?_)
      rw [hz2, e, hw2]
    · intro D hD
      obtain ⟨h1, J, rfl⟩ := mem_filter.1 hD
      refine ⟨(D, J), ?_, rfl⟩
      simp only [hU, mem_filter, mem_product, and_true]
      refine ⟨⟨h1, mem_idealsUpTo_iff.2 ⟨right_ne_zero_of_mul hI0, ?_⟩⟩, hI2⟩
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (hI2 ▸ map_dvd _ (dvd_mul_left J D))
    · intro z hz
      rw [(mem_filter.1 hz).2, mul_comm]
  · intro z hz
    simp only [hU, mem_filter, mem_product] at hz ⊢
    exact ⟨mem_idealsUpTo_iff.2 ⟨mul_ne_zero (mem_idealsUpTo_iff.1 hz.1.1).1 (mem_idealsUpTo_iff.1 hz.1.2).1,
      by rw [hz.2]⟩, hz.2⟩

end Science.PrimeIdealTheorem
