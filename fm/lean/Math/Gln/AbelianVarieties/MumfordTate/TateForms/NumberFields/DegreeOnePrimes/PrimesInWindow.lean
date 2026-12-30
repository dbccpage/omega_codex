import Gln.AbelianVarieties.MumfordTate.TateForms.Statements.AbelianFamily.ArithmeticLemmas
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.DegreeOnePrimes.MertensEstimate
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.DegreeOnePrimes.IdealCounting

noncomputable section
namespace MumfordTateTateForms.LG

open Filter Finset

theorem eventually_exists_dyadic_window_increment (S : ℕ → ℝ) (hmono : Monotone S)
    (h : Tendsto (fun x : ℕ => S x / Real.log x) atTop (nhds 1)) :
    ∀ᶠ X : ℕ in atTop, ∃ i ≤ Nat.log 2 X, Real.log 2 / 4 ≤ S (2 * (2 ^ i * X)) - S (2 ^ i * X) := by
  have h1 := (tendsto_order.1 h).1 (5 / 6) (by norm_num)
  have h2 := (tendsto_order.1 h).2 (7 / 6) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
  filter_upwards [eventually_ge_atTop (max N 2)] with X hX
  have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX
  have hXN : N ≤ X := le_trans (le_max_left _ _) hX
  have hXX : N ≤ X ^ 2 := le_trans hXN (Nat.le_self_pow (by norm_num) X)
  have hlogX : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX2)
  have hA : 5 / 6 < S (X ^ 2) / Real.log ((X ^ 2 : ℕ) : ℝ) := (hN _ hXX).1
  have hB : S X / Real.log X < 7 / 6 := (hN _ hXN).2
  have hlog2 : Real.log ((X ^ 2 : ℕ) : ℝ) = 2 * Real.log X := by
    push_cast; rw [Real.log_pow]; push_cast; ring
  rw [hlog2, lt_div_iff₀ (by positivity)] at hA
  rw [div_lt_iff₀ hlogX] at hB
  have norms_le_uniformBound : S (X ^ 2) ≤ S (2 ^ (Nat.log 2 X + 1) * X) := by
    apply hmono
    rw [pow_two]
    exact Nat.mul_le_mul_right X (Nat.lt_pow_succ_log_self (by norm_num) X).le
  have htel : ∑ i ∈ range (Nat.log 2 X + 1), (S (2 ^ (i + 1) * X) - S (2 ^ i * X)) =
      S (2 ^ (Nat.log 2 X + 1) * X) - S X := by
    have := Finset.sum_range_sub (fun i => S (2 ^ i * X)) (Nat.log 2 X + 1)
    simp only [pow_zero, one_mul] at this
    exact this
  have hk2 : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log X := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hl2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
  obtain ⟨i, hi, hle⟩ := Finset.exists_le_of_sum_le (s := range (Nat.log 2 X + 1))
    (f := fun _ => Real.log 2 / 4) (g := fun i => S (2 ^ (i + 1) * X) - S (2 ^ i * X))
    ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ (by
      rw [htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; nlinarith)
  refine ⟨i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), ?_⟩
  have e : 2 * (2 ^ i * X) = 2 ^ (i + 1) * X := by ring
  rw [e]; exact hle

theorem degreeOnePlacePrimes_holds : DegreeOnePlacePrimes := by
  intro K _ _
  classical
  obtain ⟨a, L, ρ, hρ, ha, hL, conv, hA, hLv, hgood⟩ := idealData K
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Module.finrank ℚ K := ⟨_, rfl⟩
  rw [← hd] at hLv
  have hdpos : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hIcc : ∀ x : ℕ, Finset.Icc 1 x = Finset.Ioc 0 x := fun x => by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hψ : ∀ x : ℕ, ∑ n ∈ Icc 1 x, L n ≤ d * (Real.log 4 + 4) * x := by
    intro x
    calc ∑ n ∈ Icc 1 x, L n ≤ ∑ n ∈ Icc 1 x, d * ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum fun n _ => hLv n
      _ = d * Chebyshev.psi x := by
          rw [← Finset.mul_sum, hIcc, Chebyshev.psi, Nat.floor_natCast]
      _ ≤ d * ((Real.log 4 + 4) * x) :=
          mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg x)) hdpos.le
      _ = _ := by ring
  have hM := mertensOf a L ρ _ hρ ha hL conv hA hψ
  have hmono : Monotone (fun x : ℕ => ∑ n ∈ Icc 1 x, L n / n) := fun x y hxy =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hxy)
      (fun n _ _ => div_nonneg (hL n) (Nat.cast_nonneg n))
  have hW := eventually_exists_dyadic_window_increment (fun x : ℕ => ∑ n ∈ Icc 1 x, L n / n) hmono hM
  obtain ⟨C0, hC0⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = max C0 1 := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁d⟩ : ∃ c : ℝ, c = Real.log 2 / 4 := ⟨_, rfl⟩
  have hc₁ : 0 < c₁ := by rw [hc₁d]; exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = c₁ / (4 * d) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδd]; exact div_pos hc₁ (mul_pos (by norm_num) hdpos)
  have hdδ : d * δ = c₁ / 4 := by rw [hδd]; field_simp
  obtain ⟨good, hgd⟩ : ∃ g : ℕ → Prop,
      g = fun q => q.Prime ∧ Nonempty (NumberField.RingOfIntegers K →+* ZMod q) := ⟨_, rfl⟩
  have hgood' : ∀ q, q.Prime → L q ≠ 0 → good q := fun q h1 h2 => by
    rw [hgd]; exact ⟨h1, hgood q h1 h2⟩
  have hgp : ∀ q, good q → q.Prime := fun q h => by rw [hgd] at h; exact h.1
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hW, eventually_ge_atTop (max 2 ⌈(C' / δ) ^ 2⌉₊)] with X hXw hXb
  obtain ⟨i, hik, hi⟩ := hXw
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 ^ i * X := ⟨_, rfl⟩
  rw [← hQ] at hi
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hXb
  have hQX : X ≤ Q := by rw [hQ]; exact Nat.le_mul_of_pos_left X (by positivity)
  have hQ2 : 2 ≤ Q := le_trans hX2 hQX
  have hQPositive : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  refine ⟨Q, ⟨hQX, ?_⟩, ?_⟩
  · rw [hQ, pow_two]
    exact Nat.mul_le_mul_right _
      (le_trans (Nat.pow_le_pow_right (by norm_num) hik) (Nat.pow_log_le_self 2 (by omega)))
  have hwin : (∑ n ∈ Icc 1 (2 * Q), L n / n) - ∑ n ∈ Icc 1 Q, L n / n =
      ∑ n ∈ Ioc Q (2 * Q), L n / n := by
    rw [hIcc, hIcc, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le Q) (by omega : Q ≤ 2 * Q)]; ring
  have hdiv : ∑ n ∈ Ioc Q (2 * Q), L n / n ≤ (∑ n ∈ Ioc Q (2 * Q), L n) / Q := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro n hn
    rw [Finset.mem_Ioc] at hn
    exact div_le_div_of_nonneg_left (hL n) hQPositive (by exact_mod_cast hn.1.le)
  have hlow : c₁ * Q ≤ ∑ n ∈ Ioc Q (2 * Q), L n := by
    rw [← le_div_iff₀ hQPositive]; rw [hc₁d]; linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ((2 * Q : ℕ) : ℝ) := ⟨_, rfl⟩
  have hy2 : y = 2 * (Q : ℝ) := by rw [hy]; push_cast; ring
  have hy0 : 0 ≤ y := by rw [hy2]; positivity
  have hup : ∑ n ∈ Ioc Q (2 * Q), L n ≤
      (((Ioc Q (2 * Q)).filter good).card : ℝ) * (d * Real.log y) + d * (C' * √y) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Ioc Q (2 * Q)) Nat.Prime]
    apply add_le_add
    · calc ∑ n ∈ (Ioc Q (2 * Q)).filter Nat.Prime, L n
          = ∑ n ∈ ((Ioc Q (2 * Q)).filter Nat.Prime).filter (fun n => L n ≠ 0), L n :=
            (Finset.sum_filter_ne_zero _).symm
        _ ≤ ∑ n ∈ (Ioc Q (2 * Q)).filter good, L n := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro n hn
              simp only [Finset.mem_filter] at hn ⊢
              exact ⟨hn.1.1, hgood' n hn.1.2 hn.2⟩
            · intro n _ _; exact hL n
        _ ≤ ∑ n ∈ (Ioc Q (2 * Q)).filter good, d * Real.log y := by
            apply Finset.sum_le_sum
            intro n hn
            simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
            calc L n ≤ d * ArithmeticFunction.vonMangoldt n := hLv n
              _ = d * Real.log n := by
                  rw [ArithmeticFunction.vonMangoldt_apply_prime (hgp n hn.2)]
              _ ≤ d * Real.log y := by
                  apply mul_le_mul_of_nonneg_left _ hdpos.le
                  apply Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
                  rw [hy]; exact_mod_cast hn.1.2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    · calc ∑ n ∈ (Ioc Q (2 * Q)).filter (fun n => ¬ Nat.Prime n), L n
          ≤ ∑ n ∈ (Ioc Q (2 * Q)).filter (fun n => ¬ Nat.Prime n),
              d * ArithmeticFunction.vonMangoldt n := Finset.sum_le_sum fun n _ => hLv n
        _ ≤ ∑ n ∈ (Ioc 0 (2 * Q)).filter (fun n => ¬ Nat.Prime n),
              d * ArithmeticFunction.vonMangoldt n := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_left (Nat.zero_le _))
            · intro n _ _; exact mul_nonneg hdpos.le ArithmeticFunction.vonMangoldt_nonneg
        _ = d * (Chebyshev.psi y - Chebyshev.theta y) := by
            rw [hy, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.mul_sum]
        _ ≤ d * (C' * √y) := by
            apply mul_le_mul_of_nonneg_left _ hdpos.le
            exact le_trans (hC0 y)
              (mul_le_mul_of_nonneg_right (by rw [hC']; exact le_max_left _ _) (Real.sqrt_nonneg _))
  have hsq : C' * √y ≤ δ * y := by
    have hyb : (C' / δ) ^ 2 ≤ y := by
      have h1 : ⌈(C' / δ) ^ 2⌉₊ ≤ X := le_trans (le_max_right _ _) hXb
      have h2 : X ≤ 2 * Q := by omega
      calc (C' / δ) ^ 2 ≤ (⌈(C' / δ) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ y := by rw [hy]; exact_mod_cast le_trans h1 h2
    have hs : C' / δ ≤ √y := le_trans (le_abs_self _) (Real.abs_le_sqrt hyb)
    rw [div_le_iff₀ hδ] at hs
    calc C' * √y ≤ (√y * δ) * √y := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
      _ = δ * (√y * √y) := by ring
      _ = δ * y := by rw [Real.mul_self_sqrt hy0]
  have hlogQ : 0 < Real.log Q := Real.log_pos (by exact_mod_cast hQ2)
  have hlogy : Real.log y ≤ 2 * Real.log Q := by
    rw [hy2, Real.log_mul (by norm_num) hQPositive.ne']
    have : Real.log 2 ≤ Real.log Q := Real.log_le_log (by norm_num) (by exact_mod_cast hQ2)
    linarith
  have hcard : (((Ioc Q (2 * Q)).filter good).card : ℝ) ≤
      (Set.ncard {q ∈ Set.Icc Q (2 * Q) | q.Prime ∧
        Nonempty (NumberField.RingOfIntegers K →+* ZMod q)} : ℝ) := by
    have e : {q ∈ Set.Icc Q (2 * Q) | q.Prime ∧ Nonempty (NumberField.RingOfIntegers K →+* ZMod q)} =
        ↑((Icc Q (2 * Q)).filter good) := by
      ext q; simp [hgd]
    rw [e, Set.ncard_coe_finset]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ Finset.Ioc_subset_Icc_self)
  obtain ⟨Nc, hNc⟩ : ∃ N : ℝ, N = (((Ioc Q (2 * Q)).filter good).card : ℝ) := ⟨_, rfl⟩
  rw [← hNc] at hup hcard
  have hN0 : 0 ≤ Nc := by rw [hNc]; positivity
  have e1 : d * (δ * y) = c₁ / 2 * Q := by rw [← mul_assoc, hdδ, hy2]; ring
  have e2 : Nc * (d * Real.log y) ≤ Nc * (d * (2 * Real.log Q)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogy hdpos.le) hN0
  have e3 : d * (C' * √y) ≤ d * (δ * y) := mul_le_mul_of_nonneg_left hsq hdpos.le
  have key : c₁ * Q ≤ 4 * d * (Nc * Real.log Q) := by nlinarith
  calc δ * Q / Real.log Q ≤ Nc := by
        rw [div_le_iff₀ hlogQ, hδd, div_mul_eq_mul_div, div_le_iff₀ (mul_pos (by norm_num) hdpos)]
        linarith
    _ ≤ _ := hcard

end MumfordTateTateForms.LG
