import Gln.ForMathlib.NumberTheory.Nagell.Smooth
import Gln.ForMathlib.NumberTheory.Nagell.PrimeIdeals
import Gln.ForMathlib.NumberTheory.Nagell.Roots

open NumberField Polynomial Finset

namespace Science.Nagell

open Science.HeckeCharacters (idealsUpTo)

section Mertens

open Module ArithmeticFunction

private theorem sum_range_div_pow_le {q x : ℝ} (hq : 2 ≤ q) (hx : 0 ≤ x) (M : ℕ) :
    ∑ k ∈ range M, x / q ^ (k + 1 + 1) ≤ 2 * x / q ^ 2 := by
  have h : ∀ k : ℕ, x / q ^ (k + 1 + 1) ≤ x / q ^ 2 * (1 / 2) ^ k := fun k => by
    have : (2 : ℝ) ^ k ≤ q ^ k := by gcongr
    rw [show q ^ (k + 1 + 1) = q ^ 2 * q ^ k by ring, ← div_div, one_div, inv_pow, ← div_eq_mul_inv]
    gcongr
  calc _ ≤ ∑ k ∈ range M, x / q ^ 2 * (1 / 2) ^ k := sum_le_sum fun k _ => h k
    _ = x / q ^ 2 * ∑ k ∈ range M, (1 / 2) ^ k := by rw [mul_sum]
    _ ≤ x / q ^ 2 * 2 := by gcongr; exact sum_geometric_two_le M
    _ = _ := by ring

open scoped Classical in
theorem sum_log_absNorm_div (K : Type*) [Field K] [NumberField K] : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    |∑ P ∈ (idealsUpTo K x).filter (fun P => P.IsPrime),
      Real.log (Ideal.absNorm P) / Ideal.absNorm P - Real.log x| ≤ C := by
  obtain ⟨W, c, C, hc, hW0, hW1, hT⟩ := exists_smooth_count K
  set n : ℝ := (finrank ℚ K : ℝ) with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast finrank_pos
  set θ : ℝ := 1 - n⁻¹ with hθ
  have hi0 : 0 < n⁻¹ := by positivity
  have hθ1 : θ < 1 := by linarith
  have hθ0 : 0 ≤ θ := by have := inv_le_one_of_one_le₀ hn1; linarith
  set T : ℝ → ℝ := fun y => ∑ I ∈ idealsUpTo K y, W (Ideal.absNorm I / y) with hTd
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hT 1 le_rfl)
  have hT0 : ∀ y, 0 ≤ T y := fun y => sum_nonneg fun _ _ => hW0 _
  have hTle : ∀ y, 0 ≤ y → T y ≤ (c + C) * y := fun y hy => by
    rcases lt_or_ge y 1 with h | h
    · have : T y = 0 := sum_eq_zero fun I hI => by
        obtain ⟨h1, h2⟩ := mem_idealsUpTo_iff.1 hI
        have h3 : Ideal.absNorm I ≠ 0 := fun e => h1 (Ideal.absNorm_eq_zero_iff.1 e)
        have : (1 : ℝ) ≤ Ideal.absNorm I := by exact_mod_cast Nat.pos_of_ne_zero h3
        linarith
      rw [this]; positivity
    · have h1 := (abs_le.1 (hT y h)).2
      have h2 : y ^ θ ≤ y := by simpa using Real.rpow_le_rpow_of_exponent_le h hθ1.le
      have h3 := mul_le_mul_of_nonneg_left h2 hC0
      change T y - c * y ≤ _ at h1
      linarith
  obtain ⟨C1, hC1, H1⟩ := sum_vonMangoldt_rpow_le hθ0 hθ1
  obtain ⟨C2, H2⟩ := sum_vonMangoldt_div_sq_le
  refine ⟨((c + C) + C * n + C * (n ^ 2 * C1) + (c + C) * 2 * (n ^ 2 * C2)) / c, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set Pr := (idealsUpTo K x).filter (fun P => P.IsPrime) with hPr
  have hP : ∀ P ∈ Pr, P ≠ ⊥ ∧ (2 : ℝ) ≤ Ideal.absNorm P ∧ (Ideal.absNorm P : ℝ) ≤ x := fun P hP => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hP
    obtain ⟨h3, h4⟩ := mem_idealsUpTo_iff.1 h1
    exact ⟨h3, by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm ⟨_, h2, h3⟩ : 2 ≤ _), h4⟩
  obtain ⟨M, hM⟩ : ∃ M, ⌊x⌋₊ = M + 1 := ⟨⌊x⌋₊ - 1, by have := (Nat.one_le_floor_iff x).2 hx; omega⟩
  set S : ℝ := ∑ I ∈ idealsUpTo K x, W (Ideal.absNorm I / x) * Real.log (Ideal.absNorm I) with hS
  have e1 : S = ∑ P ∈ Pr, Real.log (Ideal.absNorm P) * T (x / Ideal.absNorm P) +
      ∑ P ∈ Pr, Real.log (Ideal.absNorm P) *
        ∑ k ∈ range M, T (x / (Ideal.absNorm P : ℝ) ^ (k + 1 + 1)) := by
    rw [hS, sum_congr rfl fun I hI => by rw [log_absNorm_eq_sum hI, mul_sum], sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun P hP' => ?_
    have : ∀ k : ℕ, ∑ I ∈ idealsUpTo K x, W (Ideal.absNorm I / x) *
        (if P ^ (k + 1) ∣ I then Real.log (Ideal.absNorm P) else 0) =
        Real.log (Ideal.absNorm P) * T (x / (Ideal.absNorm P : ℝ) ^ (k + 1)) := fun k => by
      have := sum_dvd_eq W (pow_ne_zero (k + 1) (hP P hP').1) x
      rw [map_pow, Nat.cast_pow] at this
      simp only [hTd]
      rw [← this, mul_sum]
      exact sum_congr rfl fun I _ => by split_ifs <;> ring
    simp only [mul_sum]
    rw [sum_comm, sum_congr rfl fun k _ => this k, hM, sum_range_succ', add_comm]
    simp
  have b1 : |S - Real.log x * T x| ≤ (c + C) * x := by
    refine le_trans ?_ (hTle x hx0.le)
    simp only [hS, hTd, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I hI => ?_)
    obtain ⟨h1, h2⟩ := mem_idealsUpTo_iff.1 hI
    have h3 := absNorm_pos h1
    rcases le_or_gt ((Ideal.absNorm I : ℝ) / x) (1 / 2) with h | h
    · simp [hW1 _ (Or.inl h)]
    · have h4 : Real.log (Ideal.absNorm I) ≤ Real.log x := Real.log_le_log h3 h2
      have h5 : Real.log x ≤ Real.log (Ideal.absNorm I) + 1 := by
        have h6 : x / Ideal.absNorm I ≤ 2 := by
          rw [lt_div_iff₀ hx0] at h; rw [div_le_iff₀ h3]; linarith
        have h7 := Real.log_le_sub_one_of_pos (div_pos hx0 h3)
        rw [Real.log_div hx0.ne' h3.ne'] at h7
        linarith
      have := hW0 (Ideal.absNorm I / x)
      rw [abs_le]; constructor <;> nlinarith
  have b2 : |Real.log x * T x - c * x * Real.log x| ≤ C * n * x := by
    have h1 := hT x hx
    have h2 : Real.log x ≤ x ^ n⁻¹ / n⁻¹ := Real.log_le_rpow_div hx0.le hi0
    have h3 : x ^ n⁻¹ * x ^ θ = x := by rw [← Real.rpow_add hx0, hθ]; simp
    have h4 := Real.log_nonneg hx
    calc _ = Real.log x * |T x - c * x| := by
          rw [← abs_of_nonneg h4, ← abs_mul, abs_of_nonneg h4]; congr 1; ring
      _ ≤ (x ^ n⁻¹ / n⁻¹) * (C * x ^ θ) := by gcongr
      _ = C * n * (x ^ n⁻¹ * x ^ θ) := by rw [div_inv_eq_mul]; ring
      _ = _ := by rw [h3]
  have b3 : |∑ P ∈ Pr, Real.log (Ideal.absNorm P) * T (x / Ideal.absNorm P) -
      c * x * ∑ P ∈ Pr, Real.log (Ideal.absNorm P) / Ideal.absNorm P| ≤ C * (n ^ 2 * C1) * x := by
    rw [mul_sum, ← sum_sub_distrib]
    have h1 := sum_prime_log_mul_le (K := K) x (fun m => (m : ℝ) ^ (-θ)) fun m => by positivity
    have h2 : ((⌊x⌋₊ : ℕ) : ℝ) ^ (1 - θ) ≤ x ^ (1 - θ) :=
      Real.rpow_le_rpow (by positivity) (Nat.floor_le hx0.le) (by linarith)
    have h3 : x ^ θ * x ^ (1 - θ) = x := by rw [← Real.rpow_add hx0]; simp
    calc _ ≤ ∑ P ∈ Pr, C * x ^ θ * (Real.log (Ideal.absNorm P) * (Ideal.absNorm P : ℝ) ^ (-θ)) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun P hP' => ?_)
          obtain ⟨-, h5, h6⟩ := hP P hP'
          have h7 : (0 : ℝ) < Ideal.absNorm P := by linarith
          have h8 := hT (x / Ideal.absNorm P) ((one_le_div h7).2 h6)
          have h9 : 0 ≤ Real.log (Ideal.absNorm P) := Real.log_nonneg (by linarith)
          calc _ = Real.log (Ideal.absNorm P) * |T (x / Ideal.absNorm P) - c * (x / Ideal.absNorm P)| := by
                rw [← abs_of_nonneg h9, ← abs_mul, abs_of_nonneg h9]; congr 1; ring
            _ ≤ Real.log (Ideal.absNorm P) * (C * (x / Ideal.absNorm P) ^ θ) := by gcongr
            _ = _ := by rw [Real.div_rpow hx0.le h7.le, Real.rpow_neg h7.le]; ring
      _ ≤ C * x ^ θ * (n ^ 2 * (C1 * x ^ (1 - θ))) := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left ((H1 _).trans (mul_le_mul_of_nonneg_left h2 hC1)) (by positivity)
      _ = C * (n ^ 2 * C1) * (x ^ θ * x ^ (1 - θ)) := by ring
      _ = _ := by rw [h3]
  have b4 : |∑ P ∈ Pr, Real.log (Ideal.absNorm P) *
      ∑ k ∈ range M, T (x / (Ideal.absNorm P : ℝ) ^ (k + 1 + 1))| ≤ (c + C) * 2 * (n ^ 2 * C2) * x := by
    have h1 := sum_prime_log_mul_le (K := K) x (fun m => 1 / (m : ℝ) ^ 2) fun m => by positivity
    rw [abs_of_nonneg (sum_nonneg fun P hP' => mul_nonneg (Real.log_natCast_nonneg _)
      (sum_nonneg fun _ _ => hT0 _))]
    calc _ ≤ ∑ P ∈ Pr, (c + C) * 2 * x * (Real.log (Ideal.absNorm P) * (1 / (Ideal.absNorm P : ℝ) ^ 2)) := by
          refine sum_le_sum fun P hP' => ?_
          obtain ⟨-, h5, -⟩ := hP P hP'
          calc _ ≤ Real.log (Ideal.absNorm P) * ((c + C) * (2 * x / (Ideal.absNorm P : ℝ) ^ 2)) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
                refine le_trans (sum_le_sum fun k _ => hTle _ (by positivity)) ?_
                rw [← mul_sum]
                exact mul_le_mul_of_nonneg_left (sum_range_div_pow_le h5 hx0.le M) (by positivity)
            _ = _ := by ring
      _ ≤ (c + C) * 2 * x * (n ^ 2 * C2) := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (H2 _) (by positivity)
      _ = _ := by ring
  rw [le_div_iff₀ hc]
  refine le_of_mul_le_mul_right ?_ hx0
  rw [mul_assoc, ← abs_of_pos (mul_pos hc hx0), ← abs_mul]
  rw [abs_le] at b1 b2 b3 b4 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

private theorem sum_not_prime_vonMangoldt_div_le : ∃ C : ℝ, ∀ N : ℕ,
    ∑ m ∈ Icc 1 N, vonMangoldt m * (if m.Prime then 0 else (1 : ℝ) / m) ≤ C := by
  have hs : Summable fun m : ℕ => vonMangoldt m * (if m.Prime then 0 else (1 : ℝ) / m) := by
    refine (vonMangoldt.summable_residueClass_non_primes_div (q := 1) 0).congr fun m => ?_
    rw [vonMangoldt.residueClass, Set.indicator_of_mem (by exact Subsingleton.elim _ _)]
    split_ifs <;> simp [div_eq_mul_inv]
  exact ⟨_, fun N => hs.sum_le_tsum _ fun m _ => mul_nonneg vonMangoldt_nonneg (by split_ifs <;> positivity)⟩

end Mertens

open scoped Classical in
private theorem sum_card_prime_absNorm (K : Type*) [Field K] [NumberField K] : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    |∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
      (((idealsUpTo K x).filter fun P => P.IsPrime ∧ Ideal.absNorm P = p).card : ℝ) * Real.log p / p -
        Real.log x| ≤ C := by
  obtain ⟨C₁, h₁⟩ := sum_log_absNorm_div K
  obtain ⟨C₂, h₂⟩ := sum_not_prime_vonMangoldt_div_le
  refine ⟨C₁ + (Module.finrank ℚ K : ℝ) ^ 2 * C₂, fun x hx => ?_⟩
  set S := (idealsUpTo K x).filter (fun P => P.IsPrime) with hS
  have hB := sum_prime_log_mul_le (K := K) x (fun m => if m.Prime then 0 else (1 : ℝ) / m)
    (fun m => by split_ifs <;> positivity)
  have hB0 : 0 ≤ ∑ P ∈ S, Real.log (Ideal.absNorm P) *
      (if (Ideal.absNorm P).Prime then 0 else (1 : ℝ) / Ideal.absNorm P) :=
    sum_nonneg fun P _ => mul_nonneg (Real.log_natCast_nonneg _) (by split_ifs <;> positivity)
  have hB1 := hB.trans (mul_le_mul_of_nonneg_left (h₂ _) (by positivity))
  have e1 : ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
      (((idealsUpTo K x).filter fun P => P.IsPrime ∧ Ideal.absNorm P = p).card : ℝ) * Real.log p / p =
      ∑ P ∈ S.filter (fun P => (Ideal.absNorm P).Prime), Real.log (Ideal.absNorm P) / Ideal.absNorm P := by
    rw [← sum_fiberwise_of_maps_to (s := S.filter (fun P => (Ideal.absNorm P).Prime))
      (t := (Icc 1 ⌊x⌋₊).filter Nat.Prime) (g := fun P => Ideal.absNorm P)]
    · refine sum_congr rfl fun p hp => ?_
      have hp' := (mem_filter.1 hp).2
      rw [sum_congr rfl (g := fun _ => Real.log p / p) fun P hP => by rw [(mem_filter.1 hP).2],
        sum_const, nsmul_eq_mul, mul_div_assoc]
      congr 3
      ext P
      simp only [hS, mem_filter]
      exact ⟨fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2 ▸ hp'⟩, h.2.2⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.2⟩⟩
    · intro P hP
      obtain ⟨h1, h2⟩ := mem_filter.1 hP
      exact mem_filter.2 ⟨mem_Icc.2 ⟨h2.one_le, Nat.le_floor (mem_idealsUpTo_iff.1 (mem_filter.1 h1).1).2⟩, h2⟩
  have e2 : ∑ P ∈ S, Real.log (Ideal.absNorm P) / Ideal.absNorm P =
      ∑ P ∈ S.filter (fun P => (Ideal.absNorm P).Prime), Real.log (Ideal.absNorm P) / Ideal.absNorm P +
      ∑ P ∈ S, Real.log (Ideal.absNorm P) *
        (if (Ideal.absNorm P).Prime then 0 else (1 : ℝ) / Ideal.absNorm P) := by
    rw [sum_filter (s := S), ← sum_add_distrib]
    refine sum_congr rfl fun P _ => ?_
    split_ifs <;> simp [div_eq_mul_inv]
  have a := abs_le.1 (h₁ x hx)
  rw [e1, abs_le]
  constructor <;> linarith [a.1, a.2]

theorem sum_card_roots_mul_log_div (f : ℤ[X]) (hf : Irreducible f) (hd : 1 ≤ f.natDegree) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
        (Nat.card {y : ZMod p // aeval y f = 0} : ℝ) * Real.log p / p - Real.log x| ≤ C := by
  classical
  obtain ⟨K, _, _, N, hN, hK⟩ := exists_field_card_roots_eq f hf hd
  obtain ⟨C, hC⟩ := sum_card_prime_absNorm K
  refine ⟨C + ∑ p ∈ N.primeFactors, ((p : ℝ) + Module.finrank ℚ K) * (Real.log p / p), fun x hx => ?_⟩
  rw [add_comm C]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (hC x hx))
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hl : ∀ p : ℕ, 0 ≤ Real.log p / p := fun p => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  calc _ ≤ ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
        if p ∈ N.primeFactors then ((p : ℝ) + Module.finrank ℚ K) * (Real.log p / p) else 0 := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
        rw [mul_div_assoc, mul_div_assoc, ← sub_mul, abs_mul, abs_of_nonneg (hl p)]
        split_ifs with h
        · refine mul_le_mul_of_nonneg_right ?_ (hl p)
          have a : (Nat.card {y : ZMod p // aeval y f = 0} : ℝ) ≤ p := by
            have := Fact.mk hp2
            exact_mod_cast (Finite.card_subtype_le _).trans (Nat.card_zmod p).le
          have b : (((idealsUpTo K x).filter fun P => P.IsPrime ∧ Ideal.absNorm P = p).card : ℝ) ≤
              Module.finrank ℚ K := by exact_mod_cast card_prime_absNorm_eq_le x p
          refine (abs_sub _ _).trans ?_
          rw [Nat.abs_cast, Nat.abs_cast]
          exact add_le_add a b
        · have h' : ¬ p ∣ N := fun hd => h (Nat.mem_primeFactors.2 ⟨hp2, hd, hN⟩)
          have : Nat.card {P : Ideal (𝓞 K) // P.IsPrime ∧ Ideal.absNorm P = p} =
              ((idealsUpTo K x).filter fun P => P.IsPrime ∧ Ideal.absNorm P = p).card := by
            refine Nat.subtype_card _ fun P => ?_
            rw [mem_filter, mem_idealsUpTo_iff]
            refine ⟨fun h => h.2, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
            · rintro rfl
              exact hp2.ne_zero (by simpa using h.2.symm)
            · rw [h.2]
              exact (Nat.le_floor_iff (by linarith)).1 (mem_Icc.1 hp1).2
          rw [hK p hp2 h', this]
          simp
    _ ≤ _ := by
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.1 hp).2)
          fun p _ _ => mul_nonneg (by positivity) (hl p)

end Science.Nagell
