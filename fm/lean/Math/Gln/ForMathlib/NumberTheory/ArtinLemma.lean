import Mathlib

noncomputable section
namespace AlgebraicNumberTheory

theorem exists_prime_orderOf_eq_prime_pow (l c j : ℕ) (hl : l.Prime) (hc : 2 ≤ c) (hj : 1 ≤ j) :
    ∃ q : ℕ, q.Prime ∧ orderOf (c : ZMod q) = l ^ (j + 1) := by
  set C := c ^ l ^ j with hC
  set S := ∑ i ∈ Finset.range l, C ^ i with hS
  have hC2 : 2 ≤ C := hc.trans (Nat.le_self_pow (pow_pos hl.pos _).ne' c)
  have hSl : l < S := by
    calc l = ∑ i ∈ Finset.range l, 1 := by simp
      _ < S := Finset.sum_lt_sum (fun i _ => Nat.one_le_pow _ _ (by omega))
          ⟨1, Finset.mem_range.2 hl.one_lt, by rw [pow_one]; omega⟩
  have hgeom : (∑ i ∈ Finset.range l, (C : ℤ) ^ i) * ((C : ℤ) - 1) = (C : ℤ) ^ l - 1 :=
    geom_sum_mul _ _
  have key : ∃ q : ℕ, q.Prime ∧ q ∣ S ∧ q ≠ l := by
    by_contra h
    push Not at h
    have hpow : S = l ^ S.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun {d} hd hdS => h d hd hdS)
    have h2 : 2 ≤ S.primeFactorsList.length := by
      by_contra h2
      interval_cases hlen : S.primeFactorsList.length
      · rw [pow_zero] at hpow; have := hl.two_le; omega
      · rw [pow_one] at hpow; omega
    have hsq : l ^ 2 ∣ S := by rw [hpow]; exact pow_dvd_pow l h2
    rcases hl.eq_two_or_odd' with rfl | hodd
    · have : S = 1 + (c ^ 2 ^ (j - 1)) * (c ^ 2 ^ (j - 1)) := by
        rw [hS, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, hC, ← pow_add,
          ← two_mul, ← pow_succ', Nat.sub_add_cancel hj]
      rw [this] at hsq
      have h0 := (ZMod.natCast_eq_zero_iff _ _).2 hsq
      push_cast at h0
      generalize ((c : ZMod (2 ^ 2)) ^ 2 ^ (j - 1)) = z at h0
      revert z
      decide
    · have : Fact l.Prime := ⟨hl⟩
      have hS0 : ((S : ℕ) : ZMod l) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 ((dvd_pow_self l two_ne_zero).trans hsq)
      have hC1 : (C : ZMod l) = 1 := by
        have := geom_sum_mul (C : ZMod l) l
        rw [ZMod.pow_card] at this
        have hS' : (∑ i ∈ Finset.range l, (C : ZMod l) ^ i) = 0 := by simpa [hS] using hS0
        rw [hS', zero_mul] at this
        exact sub_eq_zero.1 this.symm
      obtain ⟨u, hu⟩ : (l : ℤ) ∣ (C : ℤ) - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp [hC1]
      have h1 := odd_sq_dvd_geom_sum₂_sub (1 : ℤ) u hodd
      rw [← hu] at h1
      simp only [add_sub_cancel, one_pow, mul_one] at h1
      have h2' : (l : ℤ) ^ 2 ∣ ∑ i ∈ Finset.range l, (C : ℤ) ^ i := by
        have := Int.natCast_dvd_natCast.2 hsq
        rw [hS] at this
        simpa using this
      have h3 : l ^ 2 ∣ l := by
        have := dvd_sub h2' h1
        rw [sub_sub_cancel] at this
        exact_mod_cast this
      have := Nat.le_of_dvd hl.pos h3
      nlinarith [hl.two_le]
  obtain ⟨q, hq, hqS, hql⟩ := key
  have : Fact q.Prime := ⟨hq⟩
  have : Fact l.Prime := ⟨hl⟩
  refine ⟨q, hq, orderOf_eq_prime_pow ?_ ?_⟩
  · intro h
    have hS0 : ((S : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hqS
    rw [hS, hC] at hS0
    simp [h] at hS0
    exact hql ((Nat.prime_dvd_prime_iff_eq hq hl).1 ((ZMod.natCast_eq_zero_iff _ _).1 hS0))
  · have hS0 : (∑ i ∈ Finset.range l, ((C : ℕ) : ZMod q) ^ i) = 0 := by
      have h0 : ((S : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hqS
      simpa [hS] using h0
    have := geom_sum_mul ((C : ℕ) : ZMod q) l
    rw [hS0, zero_mul, eq_comm, sub_eq_zero, hC] at this
    rw [pow_succ, pow_mul]
    simpa using this

theorem exists_prime_gt_pow_modEq_imp (l r c B : ℕ) (hl : l.Prime) (hc : 2 ≤ c) :
    ∃ q : ℕ, q.Prime ∧ B < q ∧ ∀ y y' : ℕ, c ^ y ≡ c ^ y' [MOD q] → y ≡ y' [MOD l ^ r] := by
  obtain ⟨q, hq, hord⟩ := exists_prime_orderOf_eq_prime_pow l c (B + r + 1) hl hc (by omega)
  have : Fact q.Prime := ⟨hq⟩
  have h0 : (c : ZMod q) ≠ 0 := by
    intro h
    rw [h, orderOf_zero] at hord
    exact (pow_pos hl.pos (B + r + 1 + 1)).ne hord
  refine ⟨q, hq, ?_, fun y y' h => ?_⟩
  · have h1 : orderOf (c : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one h0
    rw [hord] at h1
    have := Nat.le_of_dvd (by have := hq.two_le; omega) h1
    have := Nat.lt_pow_self (n := B + r + 1 + 1) hl.one_lt
    omega
  · have h1 : (Units.mk0 _ h0) ^ y = (Units.mk0 _ h0) ^ y' := by
      apply Units.ext
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    rw [pow_eq_pow_iff_modEq, ← orderOf_units, Units.val_mk0, hord] at h1
    exact h1.of_dvd (pow_dvd_pow l (by omega))

theorem exists_modulus_pow_modEq_imp (n c B : ℕ) (hn : 0 < n) (hc : 2 ≤ c) :
    ∃ k : ℕ, 0 < k ∧ (∀ p, p.Prime → p ∣ k → B < p) ∧
      ∀ y y' : ℕ, c ^ y ≡ c ^ y' [MOD k] → y ≡ y' [MOD n] := by
  choose q hq hB hmod using fun l : n.primeFactors =>
    exists_prime_gt_pow_modEq_imp l (n.factorization l) c B (Nat.prime_of_mem_primeFactors l.2) hc
  refine ⟨∏ l, q l, Finset.prod_pos fun l _ => (hq l).pos, fun p hp hdvd => ?_, fun y y' h => ?_⟩
  · obtain ⟨l, -, hl⟩ := (hp.prime.dvd_finsetProd_iff q).1 hdvd
    rw [(Nat.prime_dvd_prime_iff_eq hp (hq l)).1 hl]
    exact hB l
  · rw [Nat.modEq_iff_dvd, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p i hp hdvd
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    have hmem : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.2 ⟨hp, (dvd_pow_self p hi.ne').trans hdvd, hn.ne'⟩
    have h1 := (hmod ⟨p, hmem⟩ y y' (h.of_dvd (Finset.dvd_prod_of_mem q (Finset.mem_univ _)))).of_dvd
      (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hn.ne').1 hdvd))
    rwa [Nat.modEq_iff_dvd, Int.natCast_dvd] at h1

theorem modEq_and_modEq_of_pow_mul_pow_modEq (n q k₁ t c : ℕ) [Fact q.Prime] (hnq : n ∣ q - 1) (hc : ¬ q ∣ c) (g : (ZMod q)ˣ)
    (hg : orderOf g = q - 1) (htg : (t : ZMod q) = g) (ht1 : t ≡ 1 [MOD k₁])
    (hk : ∀ y y' : ℕ, c ^ y ≡ c ^ y' [MOD k₁] → y ≡ y' [MOD n]) (x y x' y' : ℕ)
    (h : t ^ x * c ^ y ≡ t ^ x' * c ^ y' [MOD k₁ * q]) : x ≡ x' [MOD n] ∧ y ≡ y' [MOD n] := by
  have hy : y ≡ y' [MOD n] := by
    apply hk
    have h1 : ∀ i j, t ^ i * c ^ j ≡ c ^ j [MOD k₁] := fun i j => by
      simpa using (ht1.pow i).mul_right (c ^ j)
    exact (h1 x y).symm.trans ((h.of_dvd (dvd_mul_right _ _)).trans (h1 x' y'))
  refine ⟨?_, hy⟩
  have h0 : (c : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  obtain ⟨e, he⟩ := hnq
  set u := Units.mk0 _ h0 with hu
  have h2 : g ^ x * u ^ y = g ^ x' * u ^ y' := by
    apply Units.ext
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (h.of_dvd (dvd_mul_left q k₁))
    simpa [hu, htg] using this
  have hun : (u ^ e) ^ n = 1 := by
    rw [← pow_mul, mul_comm, ← he, ZMod.units_pow_card_sub_one_eq_one]
  have h3 : (g ^ e) ^ x * (u ^ e) ^ y = (g ^ e) ^ x' * (u ^ e) ^ y' := by
    simp only [← pow_mul, mul_comm e]
    simp only [pow_mul, ← mul_pow, h2]
  have h4 : (u ^ e) ^ y = (u ^ e) ^ y' :=
    pow_eq_pow_iff_modEq.2 (hy.of_dvd (orderOf_dvd_of_pow_eq_one hun))
  rw [h4, mul_left_inj, pow_eq_pow_iff_modEq] at h3
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | h; · have := (Fact.out : q.Prime).two_le; omega
    exact h
  rwa [orderOf_pow_of_dvd he0.ne' ⟨n, by rw [hg, he, mul_comm]⟩, hg, he, Nat.mul_div_cancel _ he0] at h3

theorem artin_lemma (n a b D : ℕ) (hn : 0 < n) (ha : 2 ≤ a) (hb : 2 ≤ b) (hD : 0 < D) :
    ∃ k : ℕ, 0 < k ∧ k.Coprime D ∧ k.Coprime a ∧ k.Coprime b ∧ ∃ t : ℕ, t.Coprime k ∧
      (∀ x y x' y' : ℕ, t ^ x * a ^ y ≡ t ^ x' * a ^ y' [MOD k] → x ≡ x' [MOD n] ∧ y ≡ y' [MOD n]) ∧
      (∀ x y x' y' : ℕ, t ^ x * b ^ y ≡ t ^ x' * b ^ y' [MOD k] → x ≡ x' [MOD n] ∧ y ≡ y' [MOD n]) := by
  obtain ⟨ka, hka, hka', hmoda⟩ := exists_modulus_pow_modEq_imp n a (a + b + D) hn ha
  obtain ⟨kb, hkb, hkb', hmodb⟩ := exists_modulus_pow_modEq_imp n b (a + b + D) hn hb
  obtain ⟨q, hq, hqB, hqn⟩ := Nat.exists_prime_gt_modEq_one (a + b + D + ka * kb) hn.ne'
  have : Fact q.Prime := ⟨hq⟩
  have hnq : n ∣ q - 1 := (Nat.modEq_iff_dvd' hq.one_lt.le).1 hqn.symm
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hgo : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hcop : (ka * kb).Coprime q :=
    (hq.coprime_iff_not_dvd.2 fun h => by
      have := Nat.le_of_dvd (Nat.mul_pos hka hkb) h
      omega).symm
  obtain ⟨t, ht1, ht2⟩ := Nat.chineseRemainder hcop 1 (g : ZMod q).val
  have htg : (t : ZMod q) = g := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 ht2, ZMod.natCast_zmod_val]
  have norms_le_uniformBound : ∀ X, 0 < X → X ≤ a + b + D → (ka * kb * q).Coprime X := fun X hX hle => by
    refine Nat.coprime_of_dvd fun p hp hpk hpX => ?_
    have hle' := Nat.le_of_dvd hX hpX
    rcases hp.dvd_mul.1 hpk with h | h
    · rcases hp.dvd_mul.1 h with h | h
      · have := hka' p hp h; omega
      · have := hkb' p hp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).1 h; omega
  refine ⟨ka * kb * q, Nat.mul_pos (Nat.mul_pos hka hkb) hq.pos, norms_le_uniformBound D hD (by omega),
    norms_le_uniformBound a (by omega) (by omega), norms_le_uniformBound b (by omega) (by omega), t, ?_,
    modEq_and_modEq_of_pow_mul_pow_modEq n q _ t a hnq (fun h => ?_) g hgo htg ht1 (fun y y' h => hmoda y y' (h.of_dvd (dvd_mul_right _ _))),
    modEq_and_modEq_of_pow_mul_pow_modEq n q _ t b hnq (fun h => ?_) g hgo htg ht1 (fun y y' h => hmodb y y' (h.of_dvd (dvd_mul_left _ _)))⟩
  · refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, ht1.gcd_eq, Nat.gcd_one_left]
    · refine (hq.coprime_iff_not_dvd.2 fun h => g.ne_zero ?_).symm
      rw [← htg, ZMod.natCast_eq_zero_iff]
      exact h
  · have := Nat.le_of_dvd (by omega) h; omega
  · have := Nat.le_of_dvd (by omega) h; omega

end AlgebraicNumberTheory
