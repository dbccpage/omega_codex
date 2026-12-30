import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {K : Type} [NontriviallyNormedField K] {si : K ≃+* K}
variable {R : Type} [Ring R] {co : R →+ ℕ → K}

theorem Nul_coeff_of_isSkewTateAlgebra (T : IsSkewTateAlgebra si co) (f : R) : IsNullSequence₃ (co f) := (T.2.1 _).1 ⟨f, rfl⟩

theorem exists_last_max_norm_of_isNullSequence {m : ℕ → K} (h : IsNullSequence₃ m) (h0 : m ≠ 0) :
    ∃ d, m d ≠ 0 ∧ (∀ n, ‖m n‖ ≤ ‖m d‖) ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ n, d < n → ‖m n‖ ≤ ρ * ‖m d‖ := by
  have key : ∀ {m : ℕ → K}, IsNullSequence₃ m → ∃ d, ∀ n, ‖m n‖ ≤ ‖m d‖ := by
    intro m h
    by_cases h0 : m = 0
    · exact ⟨0, by simp [h0]⟩
    obtain ⟨k, hk⟩ := Function.ne_iff.1 h0
    obtain ⟨N, hN⟩ := Nul_iff_eventually_norm_le.1 h ‖m k‖ (norm_pos_iff.2 hk)
    obtain ⟨d, _, hd⟩ := Finset.exists_max_image (Finset.range (N + k + 1)) (fun n => ‖m n‖) ⟨0, by simp⟩
    refine ⟨d, fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact (hN n hn).trans (hd k (Finset.mem_range.2 (by omega)))
    · exact hd n (Finset.mem_range.2 (by omega))
  obtain ⟨d0, hd0⟩ := key h
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h0
  have hp : 0 < ‖m d0‖ := (norm_pos_iff.2 hk).trans_le (hd0 k)
  obtain ⟨N, hN⟩ := Nul_iff_eventually_norm_le.1 h (‖m d0‖ / 2) (by positivity)
  have hle : ∀ n, ‖m n‖ = ‖m d0‖ → n ≤ N := fun n hn => by
    by_contra hc
    have := hN n (by omega); linarith
  set d := Nat.findGreatest (fun n => ‖m n‖ = ‖m d0‖) N
  have hd : ‖m d‖ = ‖m d0‖ := Nat.findGreatest_spec (P := fun n => ‖m n‖ = ‖m d0‖) (hle _ rfl) rfl
  have hlt : ∀ n, d < n → ‖m n‖ < ‖m d0‖ := fun n hn =>
    lt_of_le_of_ne (hd0 n) fun he => Nat.findGreatest_is_greatest hn (hle n he) he
  obtain ⟨e, he⟩ := key (m := fun n => m (n + (d + 1))) ((tendsto_add_atTop_iff_nat _).2 h)
  have h1 := hlt (e + (d + 1)) (by omega)
  refine ⟨d, norm_pos_iff.1 (hd ▸ hp), fun n => hd ▸ hd0 n, max (1 / 2) (‖m (e + (d + 1))‖ / ‖m d0‖),
    by positivity, max_lt (by norm_num) ((div_lt_one hp).2 h1), fun n hn => ?_⟩
  have := he (n - (d + 1))
  simp only [show n - (d + 1) + (d + 1) = n by omega] at this
  rw [hd, ← div_le_iff₀ hp]
  exact le_max_of_le_right (by gcongr)

private theorem mono (T : IsSkewTateAlgebra si co) (g x : R) (k : ℕ) (c : K) (hx : co x = Pi.single k c) (n : ℕ) :
    co (g * x) n = if k ≤ n then co g (n - k) * si^[n - k] c else 0 := by
  rw [T.2.2.2, hx]
  split_ifs with h
  · rw [Finset.sum_eq_single (n - k)]
    · rw [show n - (n - k) = k by omega, Pi.single_eq_same]
    · intro i hi hne
      have := Finset.mem_range.1 hi
      rw [Pi.single_eq_of_ne (by omega), iterate_map_zero, mul_zero]
    · intro h'; exact absurd (Finset.mem_range.2 (by omega)) h'
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [Pi.single_eq_of_ne (by omega), iterate_map_zero, mul_zero]

private theorem step [IsUltrametricDist K] (hs : ∀ x, ‖si x‖ = ‖x‖) (T : IsSkewTateAlgebra si co) (g : R) (d : ℕ) (ρ : ℝ)
    (h0 : co g d ≠ 0) (h1 : ∀ n, ‖co g n‖ ≤ ‖co g d‖) (hρ : 0 < ρ)
    (h2 : ∀ n, d < n → ‖co g n‖ ≤ ρ * ‖co g d‖) (B : ℝ) (hB : 0 ≤ B) (N : ℕ) :
    ∀ f : R, (∀ n, ‖co f n‖ ≤ B) → (∀ n, d + N ≤ n → ‖co f n‖ ≤ ρ * B) →
      ∃ q r f', f = g * q + r + f' ∧ (∀ n, d ≤ n → co r n = 0) ∧
        ∀ n, ‖co q n‖ ≤ ‖co g d‖⁻¹ * B ∧ ‖co r n‖ ≤ B ∧ ‖co f' n‖ ≤ ρ * B := by
  have hp : 0 < ‖co g d‖ := norm_pos_iff.2 h0
  induction N with
  | zero =>
    intro f hf hf'
    obtain ⟨r, hr⟩ := (T.2.1 (fun n => if n < d then co f n else 0)).2
      (Nul_iff_eventually_norm_le.2 fun ε he => ⟨d, fun n hn => by rw [if_neg (by omega)]; simpa using he.le⟩)
    refine ⟨0, r, f - r, by simp, fun n hn => by rw [hr]; exact if_neg (by omega), fun n => ⟨?_, ?_, ?_⟩⟩
    · simp only [map_zero, Pi.zero_apply, norm_zero]; positivity
    · rw [hr]; dsimp only; split_ifs
      · exact hf n
      · simpa using hB
    · rw [map_sub, hr, Pi.sub_apply]; split_ifs
      · simp only [sub_self, norm_zero]; positivity
      · rw [sub_zero]; exact hf' n (by omega)
  | succ N ih =>
    intro f hf hf'
    obtain ⟨c, hc⟩ := (si.surjective.iterate d) ((co g d)⁻¹ * co f (d + N))
    have hcn : ‖c‖ ≤ ‖co g d‖⁻¹ * B := by
      rw [← norm_iterate_eq hs d, hc, norm_mul, norm_inv]; gcongr; exact hf _
    obtain ⟨x, hx⟩ := (T.2.1 _).2 (isNullSequence_single N c)
    have hm := mono T g x N c hx
    have hsub : ∀ (a b : K) (t : ℝ), ‖a‖ ≤ t → ‖b‖ ≤ t → ‖a - b‖ ≤ t := fun a b t ha hb => by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rwa [norm_neg]))
    obtain ⟨q, r, f', e, hr, hb⟩ := ih (f - g * x) (fun n => by
      rw [map_sub, Pi.sub_apply, hm]
      refine hsub _ _ _ (hf n) ?_
      split_ifs
      · rw [norm_mul, norm_iterate_eq hs]
        calc _ ≤ ‖co g d‖ * (‖co g d‖⁻¹ * B) := mul_le_mul (h1 _) hcn (norm_nonneg _) hp.le
          _ = B := by field_simp
      · simpa using hB) (fun n hn => by
      rw [map_sub, Pi.sub_apply, hm, if_pos (by omega)]
      rcases hn.eq_or_lt with rfl | hn
      · rw [show d + N - N = d by omega, hc, mul_inv_cancel_left₀ h0, sub_self, norm_zero]; positivity
      refine hsub _ _ _ (hf' n (by omega)) ?_
      rw [norm_mul, norm_iterate_eq hs]
      calc _ ≤ ρ * ‖co g d‖ * (‖co g d‖⁻¹ * B) :=
            mul_le_mul (h2 _ (by omega)) hcn (norm_nonneg _) (by positivity)
        _ = ρ * B := by field_simp)
    refine ⟨q + x, r, f', ?_, hr, fun n => ⟨?_, (hb n).2⟩⟩
    · rw [sub_eq_iff_eq_add.1 e, mul_add]; abel
    · rw [map_add, Pi.add_apply]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hb n).1 ?_)
      rw [hx, Pi.single_apply]; split_ifs
      · exact hcn
      · rw [norm_zero]; positivity

private theorem ser [IsUltrametricDist K] [CompleteSpace K] (T : IsSkewTateAlgebra si co) (x : ℕ → R) (ρ B : ℝ)
    (h0 : 0 < ρ) (h1 : ρ < 1) (hB : 0 ≤ B) (hx : ∀ k n, ‖co (x k) n‖ ≤ ρ ^ k * B) :
    ∃ y, ∀ n, HasSum (fun k => co (x k) n) (co y n) ∧ ‖co y n‖ ≤ B := by
  have hsum : Summable fun k => ρ ^ k * B := (summable_geometric_of_lt_one h0.le h1).mul_right B
  obtain ⟨y, hy⟩ := (T.2.1 (fun n => ∑' k, co (x k) n)).2 (by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun n k => co (x k) n)
      (g := fun _ => (0 : K)) hsum (fun k => Nul_coeff_of_isSkewTateAlgebra T (x k)) (Eventually.of_forall fun n k => hx k n)
    simpa [IsNullSequence₃] using this)
  refine ⟨y, fun n => ?_⟩
  rw [hy]
  refine ⟨(Summable.of_norm_bounded hsum fun k => hx k n).hasSum,
    IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hB fun k => (hx k n).trans ?_⟩
  exact mul_le_of_le_one_left hB (pow_le_one₀ h0.le h1.le)

private theorem dv [IsUltrametricDist K] [CompleteSpace K] (hs : ∀ x, ‖si x‖ = ‖x‖) (T : IsSkewTateAlgebra si co) (g : R) (d : ℕ) (ρ : ℝ)
    (h0 : co g d ≠ 0) (h1 : ∀ n, ‖co g n‖ ≤ ‖co g d‖) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (h2 : ∀ n, d < n → ‖co g n‖ ≤ ρ * ‖co g d‖) (B : ℝ) (hB : 0 < B) (f : R) (hf : ∀ n, ‖co f n‖ ≤ B) :
    ∃ q r, f = g * q + r ∧ (∀ n, d ≤ n → co r n = 0) ∧
        ∀ n, ‖co q n‖ ≤ ‖co g d‖⁻¹ * B ∧ ‖co r n‖ ≤ B := by
  have st : ∀ (k : ℕ) (f : R), ∃ q r f', (∀ n, ‖co f n‖ ≤ ρ ^ k * B) → f = g * q + r + f' ∧ (∀ n, d ≤ n → co r n = 0) ∧
        ∀ n, ‖co q n‖ ≤ ‖co g d‖⁻¹ * (ρ ^ k * B) ∧ ‖co r n‖ ≤ ρ ^ k * B ∧ ‖co f' n‖ ≤ ρ * (ρ ^ k * B) := by
    intro k f
    by_cases hf : ∀ n, ‖co f n‖ ≤ ρ ^ k * B
    · obtain ⟨N, hN⟩ := Nul_iff_eventually_norm_le.1 (Nul_coeff_of_isSkewTateAlgebra T f) (ρ * (ρ ^ k * B)) (by positivity)
      obtain ⟨q, r, f', h⟩ := step hs T g d ρ h0 h1 hρ h2 _ (by positivity) N f hf (fun n hn => hN n (by omega))
      exact ⟨q, r, f', fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hf⟩
  choose Q Rr F hF using st
  let s : ℕ → R := fun k => Nat.rec f (fun k x => F k x) k
  have s1 : ∀ k, s (k + 1) = F k (s k) := fun _ => rfl
  have sb : ∀ k n, ‖co (s k) n‖ ≤ ρ ^ k * B := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_mul]; exact hf
    | succ k ih => intro n; rw [s1, pow_succ', mul_assoc]; exact ((hF k _ ih).2.2 n).2.2
  obtain ⟨q, hq⟩ := ser T (fun k => Q k (s k)) ρ (‖co g d‖⁻¹ * B) hρ hρ1 (by positivity)
    (fun k n => by rw [mul_left_comm]; exact ((hF k _ (sb k)).2.2 n).1)
  obtain ⟨r, hr⟩ := ser T (fun k => Rr k (s k)) ρ B hρ hρ1 hB.le
    (fun k n => ((hF k _ (sb k)).2.2 n).2.1)
  refine ⟨q, r, T.1 (funext fun n => ?_), fun n hn => ?_, fun n => ⟨(hq n).2, (hr n).2⟩⟩
  · have hi : ∀ i (a : ℕ → K) b, HasSum a b → HasSum (fun k => si^[i] (a k)) (si^[i] b) := by
      intro i a b h
      induction i with
      | zero => exact h
      | succ i ih =>
        simp only [Function.iterate_succ_apply']
        exact ih.map si (AddMonoidHomClass.isometry_of_norm si hs).continuous
    have e1 : HasSum (fun k => co (g * Q k (s k)) n + co (Rr k (s k)) n) (co (g * q + r) n) := by
      rw [map_add, Pi.add_apply]
      refine HasSum.add ?_ (hr n).1
      simp only [T.2.2.2]
      exact hasSum_sum fun i _ => (hi i _ _ (hq _).1).mul_left _
    have e2 : ∀ k, co (g * Q k (s k)) n + co (Rr k (s k)) n = co (s k) n - co (s (k + 1)) n := by
      intro k
      have := congrArg (fun x => co x n) (hF k _ (sb k)).1
      simp only [map_add, Pi.add_apply] at this
      rw [s1, eq_sub_iff_add_eq]; exact this.symm
    have e3 := e1.tendsto_sum_nat
    simp only [e2, Finset.sum_range_sub' (fun k => co (s k) n)] at e3
    have e4 : Tendsto (fun k => co (s k) n) atTop (nhds 0) :=
      squeeze_zero_norm (fun k => sb k n)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1).mul_const B)
    have := tendsto_nhds_unique (e4.const_sub (co (s 0) n)) e3
    rw [sub_zero] at this; exact this
  · have := (hr n).1
    simp only [fun k => (hF k _ (sb k)).2.1 n hn] at this
    exact this.unique hasSum_zero

theorem s2_holds : S2 := by
  intro K _ _ _ si hs R _ co T
  have hne : ∀ g : R, g ≠ 0 → co g ≠ 0 := fun g hg h => hg (T.1 (by rw [h, map_zero]))
  have : ∀ g : R, ∃ d : ℕ, g ≠ 0 → co g d ≠ 0 ∧ ∃ C : ℝ, ∀ f, ∃ q r, f = g * q + r ∧ (∀ n, d ≤ n → co r n = 0) ∧
      ∀ B, (∀ n, ‖co f n‖ ≤ B) → ∀ n, ‖co q n‖ ≤ C * B ∧ ‖co r n‖ ≤ B := by
    intro g
    by_cases hg : g = 0
    · exact ⟨0, fun h => absurd hg h⟩
    obtain ⟨d, h0, h1, ρ, hρ, hρ1, h2⟩ := exists_last_max_norm_of_isNullSequence (Nul_coeff_of_isSkewTateAlgebra T g) (hne g hg)
    refine ⟨d, fun _ => ⟨h0, ‖co g d‖⁻¹, fun f => ?_⟩⟩
    by_cases hf : f = 0
    · refine ⟨0, 0, by simp [hf], by simp, fun B hB n => ?_⟩
      have := (norm_nonneg _).trans (hB 0)
      simp only [map_zero, Pi.zero_apply, norm_zero]
      exact ⟨by positivity, this⟩
    obtain ⟨e, e0, e1, -⟩ := exists_last_max_norm_of_isNullSequence (Nul_coeff_of_isSkewTateAlgebra T f) (hne f hf)
    obtain ⟨q, r, a, b, c⟩ := dv hs T g d ρ h0 h1 hρ hρ1 h2 _ (norm_pos_iff.2 e0) f e1
    exact ⟨q, r, a, b, fun B hB n => ⟨(c n).1.trans (by gcongr; exact hB e), (c n).2.trans (hB e)⟩⟩
  choose dg h using this
  exact ⟨dg, h⟩

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
