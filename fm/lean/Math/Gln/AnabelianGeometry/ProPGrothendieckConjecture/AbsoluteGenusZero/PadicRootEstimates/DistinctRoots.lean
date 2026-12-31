import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.BinomialSum

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open scoped Classical
open Polynomial Finset

theorem polesAndResidues_holds : PolesAndResidues := by
  intro K _ _ _ p k c a t η hp hp2 hc1 hck hη ht0 ht1 hpa
  set n := p ^ k with harderNarasimhan_def
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hn : 0 < n := pow_pos hp.pos k
  set j := p - 2 with hj
  have hj1 : 1 ≤ j := by omega
  have hpj : p - 1 = j + 1 := by omega
  have hpc : p - 1 < p ^ c :=
    lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) p)
  have ha0 : a ≠ 0 := by rintro rfl; exact hpa (dvd_zero p)
  obtain ⟨T, hT, hTcard, hTprod, hTsum⟩ : ∃ T : Finset K, (∀ u, u ∈ T ↔ u ^ n = t) ∧
      T.card = n ∧ (∀ z, ∏ u ∈ T, (z - u) = z ^ n - t) ∧
      (∀ z, z ^ n ≠ t → ∑ u ∈ T, 1 / (z - u) = n * z ^ (n - 1) / (z ^ n - t)) :=
    ⟨nthRootsFinset n t, fun u => mem_nthRootsFinset hn t, card_nthRootsFinset_of_isAlgClosed hn ht0,
      prod_sub_nthRootsFinset_eq hn ht0, sum_one_div_sub_nthRootsFinset hn ht0⟩
  have hη0 : η ≠ 0 := hη.ne_zero (pow_pos hp.pos c).ne'
  have hηn : ∀ i, (η ^ i) ^ n = 1 := by
    intro i
    have h1 : η ^ n = 1 := (hη.pow_eq_one_iff_dvd n).mpr (pow_dvd_pow p hck)
    rw [← pow_mul, mul_comm, pow_mul, h1, one_pow]
  have hinj : Set.InjOn (fun i => η ^ i) (range (p - 1) : Set ℕ) := by
    intro i hi i' hi' h
    have hi2 : i < p - 1 := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hi2' : i' < p - 1 := Finset.mem_range.mp (Finset.mem_coe.mp hi')
    exact hη.pow_inj (lt_trans hi2 hpc) (lt_trans hi2' hpc) h
  have hTU : Disjoint T ((range (p - 1)).image (fun i => η ^ i)) := by
    rw [Finset.disjoint_left]
    intro u huT huU
    obtain ⟨i, -, rfl⟩ := mem_image.mp huU
    exact ht1 (((hT _).mp huT).symm.trans (hηn i))
  have h0 : (0 : K) ∉ T ∪ (range (p - 1)).image (fun i => η ^ i) := by
    intro h
    rcases mem_union.mp h with h | h
    · exact ht0 (((hT 0).mp h).symm.trans (zero_pow hn.ne'))
    · obtain ⟨i, -, hi⟩ := mem_image.mp h
      exact pow_ne_zero i hη0 hi
  obtain ⟨D, hDmem, hDcard, hDsumZ, hDsumK, hDprod⟩ : ∃ D : Finset K,
      (∀ u, u ∈ D ↔ (u = 0 ∨ u ∈ T ∨ ∃ i ∈ range (p - 1), η ^ i = u)) ∧ D.card = n + p ∧
      (∀ F : K → ℤ, ∑ u ∈ D, F u = F 0 + (∑ u ∈ T, F u + ∑ i ∈ range (p - 1), F (η ^ i))) ∧
      (∀ F : K → K, ∑ u ∈ D, F u = F 0 + (∑ u ∈ T, F u + ∑ i ∈ range (p - 1), F (η ^ i))) ∧
      (∀ F : K → K, ∏ u ∈ D, F u = F 0 * ((∏ u ∈ T, F u) * ∏ i ∈ range (p - 1), F (η ^ i))) := by
    refine ⟨insert 0 (T ∪ (range (p - 1)).image (fun i => η ^ i)), ?_, ?_, ?_, ?_, ?_⟩
    · intro u
      simp only [mem_insert, mem_union, mem_image]
    · have hcu := card_union_add_card_inter T ((range (p - 1)).image (fun i => η ^ i))
      rw [disjoint_iff_inter_eq_empty.mp hTU, card_empty, add_zero] at hcu
      rw [card_insert_of_notMem h0, hcu, card_image_of_injOn hinj, hTcard, card_range]
      omega
    · intro F
      rw [sum_insert h0, sum_union hTU, sum_image hinj]
    · intro F
      rw [sum_insert h0, sum_union hTU, sum_image hinj]
    · intro F
      rw [prod_insert h0, prod_union hTU, prod_image hinj]
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℤ, ∀ i, b i = (-1) ^ i * (j.choose i : ℤ) +
      p * (if i = 0 then -((j : ℤ) * 2 ^ j) else 2 ^ j) := ⟨_, fun _ => rfl⟩
  have hpZ : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  have hjZ : (1 : ℤ) ≤ j := by exact_mod_cast hj1
  have h2j : (1 : ℤ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hb0 : b 0 < 0 := by
    rw [hb]
    simp only [pow_zero, Nat.choose_zero_right]
    push_cast
    have hx : (1 : ℤ) ≤ j * 2 ^ j := one_le_mul_of_one_le_of_one_le hjZ h2j
    nlinarith
  have hbpos : ∀ i, i ≠ 0 → 0 < b i := by
    intro i hi
    rw [hb, if_neg hi]
    have hc : ((j.choose i : ℕ) : ℤ) ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow j i
    have hc0 : (0 : ℤ) ≤ ((j.choose i : ℕ) : ℤ) := Nat.cast_nonneg _
    rcases neg_one_pow_eq_or ℤ i with h | h <;> rw [h] <;> nlinarith
  have hbne : ∀ i, b i ≠ 0 := by
    intro i
    by_cases hi : i = 0
    · subst hi; exact hb0.ne
    · exact (hbpos i hi).ne'
  have hbsum : ∑ i ∈ range (p - 1), b i = 0 := by
    rw [hpj, sum_congr rfl (fun i _ => hb i)]
    exact sum_alternating_choose_add_mul_eq_zero j p (by omega)
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  obtain ⟨e, he0, heT, heU⟩ : ∃ e : K → ℤ, e 0 = n ∧ (∀ u ∈ T, e u = a) ∧
      (∀ i ∈ range (p - 1), e (η ^ i) = n * b i) := by
    refine ⟨fun u => if u = 0 then (n : ℤ) else if u ^ n = t then (a : ℤ) else
      (n : ℤ) * ∑ i ∈ range (p - 1), if u = η ^ i then b i else 0, ?_, ?_, ?_⟩
    · simp
    · intro u hu
      have hu0 : u ≠ 0 := fun h => h0 (h ▸ mem_union_left _ hu)
      simp [hu0, (hT u).mp hu]
    · intro i hi
      have h1 : η ^ i ≠ 0 := pow_ne_zero i hη0
      have h2 : (η ^ i) ^ n ≠ t := fun h => ht1 (h.symm.trans (hηn i))
      simp only [h1, h2, if_false]
      congr 1
      rw [sum_eq_single i]
      · simp
      · intro i' hi' hne
        rw [if_neg]
        intro h
        exact hne (hinj hi' hi h.symm)
      · intro h
        exact absurd hi h
  have hmem1 : (1 : K) ∈ D :=
    (hDmem 1).mpr (Or.inr (Or.inr ⟨0, mem_range.mpr (by omega), pow_zero η⟩))
  refine ⟨D, e, b, (hDmem 0).mpr (Or.inl rfl), hmem1,
    fun u hu => (hDmem u).mpr (Or.inr (Or.inl ((hT u).mpr hu))), ?_, ?_, ?_, ?_, hDcard,
    fun i hi => (hDmem _).mpr (Or.inr (Or.inr ⟨i, hi, rfl⟩)), ?_, hbsum, ?_, ?_⟩
  · intro u hu
    rcases (hDmem u).mp hu with rfl | huT | ⟨i, hi, rfl⟩
    · exact ⟨by rw [he0]; exact hnZ.ne', Or.inl rfl⟩
    · exact ⟨by rw [heT u huT]; exact_mod_cast ha0, Or.inr (Or.inl ((hT u).mp huT))⟩
    · exact ⟨by rw [heU i hi]; exact mul_ne_zero hnZ.ne' (hbne i), Or.inr (Or.inr (hηn i))⟩
  · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq t hn
    refine ⟨u, (hDmem u).mpr (Or.inr (Or.inl ((hT u).mpr hu))), ?_⟩
    rw [heT u ((hT u).mpr hu)]
    exact_mod_cast hpa
  · have he1 : e 1 = n * b 0 := by
      have := heU 0 (mem_range.mpr (by omega))
      rwa [pow_zero] at this
    refine ⟨1, ⟨hmem1, by rw [he1]; exact mul_neg_of_pos_of_neg hnZ hb0⟩, ?_⟩
    rintro u ⟨hu, hneg⟩
    rcases (hDmem u).mp hu with rfl | huT | ⟨i, hi, rfl⟩
    · rw [he0] at hneg; exact absurd hneg (not_lt.mpr hnZ.le)
    · rw [heT u huT] at hneg
      exact absurd hneg (not_lt.mpr (Nat.cast_nonneg a))
    · rw [heU i hi] at hneg
      have hi0 : i = 0 := by
        by_contra hi0
        exact absurd hneg (not_lt.mpr (mul_pos hnZ (hbpos i hi0)).le)
      rw [hi0, pow_zero]
  · rw [hDsumZ e, he0, sum_congr rfl heT, sum_congr rfl heU, ← mul_sum, hbsum, sum_const,
      hTcard, nsmul_eq_mul, mul_zero, add_zero]
    have haZ : (0 : ℤ) ≤ a := Nat.cast_nonneg a
    nlinarith
  · intro i
    rw [hb]
    exact ⟨if i = 0 then -((j : ℤ) * 2 ^ j) else 2 ^ j, by ring⟩
  · intro z hz
    have hz0 : z ≠ 0 := fun h => hz ((hDmem z).mpr (Or.inl h))
    have hzt : z ^ n ≠ t := fun h => hz ((hDmem z).mpr (Or.inr (Or.inl ((hT z).mpr h))))
    rw [hDsumK (fun u => (e u : K) / (z - u)), sub_zero, he0,
      sum_congr rfl (fun u hu => show ((e u : ℤ) : K) / (z - u) = ((a : ℤ) : K) / (z - u) by
        rw [heT u hu]),
      sum_congr rfl (fun i hi => show ((e (η ^ i) : ℤ) : K) / (z - η ^ i) =
        (((n : ℤ) * b i : ℤ) : K) / (z - η ^ i) by rw [heU i hi])]
    have hs1 : ∑ u ∈ T, (((a : ℤ) : K) / (z - u)) = (a : K) * ((n : K) * z ^ (n - 1) / (z ^ n - t)) := by
      rw [← hTsum z hzt, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      push_cast
      ring
    have hs2 : ∑ i ∈ range (p - 1), ((((n : ℤ) * b i : ℤ) : K) / (z - η ^ i)) =
        (n : K) * ∑ i ∈ range (p - 1), ((b i : K) / (z - η ^ i)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      push_cast
      ring
    have hnK : (n : K) = (p : K) ^ k := by rw [harderNarasimhan_def]; push_cast; rfl
    rw [hs1, hs2]
    push_cast
    rw [hnK]
    ring
  · intro z z'
    rw [hDprod (fun u => ((z - u) / (z' - u)) ^ e u), sub_zero, sub_zero, he0,
      prod_congr rfl (fun u hu => show ((z - u) / (z' - u)) ^ e u =
        ((z - u) / (z' - u)) ^ ((a : ℕ) : ℤ) by rw [heT u hu]),
      prod_congr rfl (fun i hi => show ((z - η ^ i) / (z' - η ^ i)) ^ e (η ^ i) =
        ((z - η ^ i) / (z' - η ^ i)) ^ ((n : ℤ) * b i) by rw [heU i hi])]
    have hp1 : ∏ u ∈ T, ((z - u) / (z' - u)) ^ ((a : ℕ) : ℤ) = ((z ^ n - t) / (z' ^ n - t)) ^ a := by
      simp only [zpow_natCast]
      rw [prod_pow, prod_div_distrib, hTprod, hTprod]
    have hp2 : ∏ i ∈ range (p - 1), ((z - η ^ i) / (z' - η ^ i)) ^ ((n : ℤ) * b i) =
        (∏ i ∈ range (p - 1), ((z - η ^ i) / (z' - η ^ i)) ^ b i) ^ n := by
      rw [← prod_pow]
      refine prod_congr rfl fun i _ => ?_
      rw [mul_comm, zpow_mul, zpow_natCast]
    rw [zpow_natCast, hp1, hp2]
    ring

end ProPGrothendieck.AbsoluteGenusZero
