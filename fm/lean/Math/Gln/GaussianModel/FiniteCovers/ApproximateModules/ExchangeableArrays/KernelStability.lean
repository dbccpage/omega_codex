import Gln.GaussianModel.FiniteCovers.ApproximateModules.ExchangeableArrays.SampleSpectrum

noncomputable section
namespace FiniteCoverTheory.ApproximateModules.Arrays
open Finset Function MeasureTheory Filter Topology
open scoped BigOperators

def Exchangeable (μ : Measure Arr) : Prop := ∀ ⦃f : ℕ → ℕ⦄, Injective f → MeasurePreserving (res f) μ μ

variable {μ : Measure Arr} {g g' : Arr → ℝ} {ε : ℝ} {p q : ℝ → ℝ} {N : ℕ}

theorem Exchangeable.integral_res (x : Exchangeable μ) {f : ℕ → ℕ} (i : Injective f) (g : Arr → ℝ) (c : Continuous g := by fun_prop) :
    ∫ ω, g (res f ω) ∂μ = ∫ ω, g ω ∂μ := by
  rw [← integral_map (measurable_res f).aemeasurable c.aestronglyMeasurable, (x i).map_eq]

theorem Sample.expect_eq_le (s : Sample) (l : N < s.n) (i) : 𝔼 a, (if s a = i then 1 else 0 : ℝ) ≤ 1 / (N + 1) := by
  rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fin]; gcongr <;> norm_cast
  exact card_le_one.2 fun a h b k => s.inj (by simp_all)

variable [IsProbabilityMeasure μ]

theorem integrable (c : Continuous g := by fun_prop) : Integrable g μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_expect {n} {g : Arr → Fin n → ℝ} (c : ∀ a, Continuous (g · a) := by fun_prop) : ∫ ω, 𝔼 a, g ω a ∂μ = 𝔼 a, ∫ ω, g ω a ∂μ := by
  simp only [Fintype.expect_eq_sum_div_card, integral_div]; rw [integral_finsetSum _ fun a _ => integrable (c a)]

theorem abs_integral_le (h : ∀ ω, |g ω| ≤ ε) : |∫ ω, g ω ∂μ| ≤ ε := by simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := g) (.of_forall h)

theorem integral_le_add {k : Arr → ℝ} (g g' : Arr → ℝ) (h : ∀ ω, k ω ≤ g ω + g' ω) (a : Continuous k := by fun_prop) (b : Continuous g := by fun_prop)
    (c : Continuous g' := by fun_prop) : ∫ ω, k ω ∂μ ≤ ∫ ω, g ω ∂μ + ∫ ω, g' ω ∂μ := by
  rw [← integral_add integrable integrable]; exact integral_mono integrable integrable h

theorem integral_abs_le (e0 : 0 < ε) (g : Arr → ℝ) (c : Continuous g := by fun_prop) : ∫ ω, |g ω| ∂μ ≤ ε + (∫ ω, g ω ^ 2 ∂μ) / ε := by
  rw [← integral_div]
  simpa using integral_le_add (μ := μ) (k := (|g ·|)) (fun _ => ε) (g · ^ 2 / ε) fun ω => by
    field_simp; nlinarith [sq_abs (g ω), sq_nonneg (|g ω| - ε)]

theorem Exchangeable.integral_common (x : Exchangeable μ) (i k) :
    ∃ c, ∀ s t : Sample, N < s.n → N < t.n → |∫ ω, s.common ω i k * t.common ω i k ∂μ - c| ≤ 10 * (1 / (N + 1)) := by
  let I (a b) := ∫ ω, edge ω i a * edge ω k a * (edge ω i b * edge ω k b) ∂μ
  have one a b : |I a b| ≤ 1 := abs_integral_le fun ω => by unfold edge; split_ifs <;> simp
  let d (a b : ℕ) : ℝ := if a = b then 1 else 0
  have key a b : |I a b - I (i + k + 1) (i + k + 2)| ≤ 2 * (d a i + d a k + d b i + d b k + d b a) := by
    by_cases h : a ≠ i ∧ a ≠ k ∧ b ≠ i ∧ b ≠ k ∧ b ≠ a
    · obtain ⟨f, inj, e⟩ : ∃ f : ℕ → ℕ, Injective f ∧ f i = i ∧ f k = k ∧ f (i + k + 1) = a ∧ f (i + k + 2) = b :=
        ⟨fun n => if n = i ∨ n = k then n else if n = i + k + 1 then a else if n = i + k + 2 then b else n + i + k + a + b + 1,
          fun m n => by dsimp; split_ifs <;> omega, by grind⟩
      have := x.integral_res inj fun ω => edge ω i (i + k + 1) * edge ω k (i + k + 1) * (edge ω i (i + k + 2) * edge ω k (i + k + 2))
      simp only [edge_res, e] at this
      simp [I, d, this, h]
    · refine (abs_sub ..).trans ((add_le_add (one ..) (one ..)).trans ?_)
      simp only [d]; split_ifs <;> first | (norm_num; done) | tauto
  refine ⟨I (i + k + 1) (i + k + 2), fun s t l m => ?_⟩
  calc _ = |𝔼 a, 𝔼 b, (I (s a) (t b) - I (i + k + 1) (i + k + 2))| := by
        simp only [Sample.common, expect_mul_expect, expect_sub_distrib, Fintype.expect_const]
        rw [integral_expect]; congr! 3; rw [integral_expect]
    _ ≤ 𝔼 a, 𝔼 b, 2 * (d (s a) i + d (s a) k + d (t b) i + d (t b) k + d (t b) (s a)) :=
        (abs_expect_le ..).trans (expect_le_expect fun _ _ => (abs_expect_le ..).trans (expect_le_expect fun _ _ => key ..))
    _ ≤ _ := by
        simp only [← mul_expect, expect_add_distrib, Fintype.expect_const, d]
        linarith [s.expect_eq_le l i, s.expect_eq_le l k, t.expect_eq_le m i, t.expect_eq_le m k,
          expect_le univ_nonempty fun a _ => t.expect_eq_le m (s a)]

variable (μ) in
def Stable (p : ℝ → ℝ) : Prop := ∀ ε > 0, ∃ N, ∀ s t : Sample, N < s.n → N < t.n → ∀ i k, ∫ ω, |s.ker p ω i k - t.ker p ω i k| ∂μ ≤ ε

theorem Exchangeable.stable_one (x : Exchangeable μ) : Stable μ fun _ => 1 := fun ε e0 => by
  obtain ⟨N, n⟩ := exists_nat_one_div_lt (ε := ε ^ 2 / 160) (by positivity)
  refine ⟨N, fun s t l m i k => (integral_abs_le (half_pos e0) _).trans ?_⟩
  obtain ⟨c, h⟩ := x.integral_common (N := N) i k
  rw [← le_sub_iff_add_le', div_le_iff₀ (half_pos e0)]
  simp only [Sample.ker_one, show ∀ a b : ℝ, (a - b) ^ 2 = a * a + b * b - 2 * (a * b) by intros; ring]
  rw [integral_sub integrable integrable, integral_add integrable integrable, integral_const_mul]
  linarith [abs_le.1 (h s s l l), abs_le.1 (h s t l m), abs_le.1 (h t t m m)]

theorem Sample.abs_pow_sub (s t : Sample) (m : ℕ) (i k ω) : |s.ker (· ^ (m + 1)) ω i k - t.ker (· ^ (m + 1)) ω i k| ≤
    𝔼 a, |s.ker (· ^ m) ω (s a) k - t.ker (· ^ m) ω (s a) k| + 𝔼 b, |s.ker (fun _ => 1) ω i (t b) - t.ker (fun _ => 1) ω i (t b)| := by
  obtain ⟨G, one, e⟩ : ∃ G : _ → ℝ, (∀ b, |G b| ≤ 1) ∧ ∀ a, t.ker (· ^ m) ω a k = 𝔼 b, edge ω a (t b) * G b := by
    obtain _ | m := m
    · exact ⟨fun b => edge ω k (t b), fun _ => abs_edge .., fun a => t.ker_one ω a k⟩
    · exact ⟨_, fun _ => t.abs_ker _ _ _ fun x h => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h, fun a => t.ker_mul (· ^ m) ω a k⟩
  have key (u : Sample) : 𝔼 a, edge ω i (u a) * t.ker (· ^ m) ω (u a) k = 𝔼 b, u.ker (fun _ => 1) ω i (t b) * G b := by
    simp only [e, ker_one, common, mul_expect, expect_mul, mul_assoc, edge_comm ω (u _) (t _)]; exact expect_comm ..
  calc _ = |𝔼 a, (s.ker (· ^ m) ω (s a) k - t.ker (· ^ m) ω (s a) k) * edge ω i (s a) +
          𝔼 b, (s.ker (fun _ => 1) ω i (t b) - t.ker (fun _ => 1) ω i (t b)) * G b| := by
        simp only [pow_succ, ker_mul, sub_mul, expect_sub_distrib, mul_comm _ (edge ..), mul_sub, key s, key t, sub_add_sub_cancel]
    _ ≤ _ := (abs_add_le ..).trans (add_le_add ((abs_expect_le ..).trans (expect_le_expect fun _ _ => abs_mul_le_left (abs_edge ..)))
        ((abs_expect_le ..).trans (expect_le_expect fun _ _ => abs_mul_le_left (one _))))

theorem Exchangeable.stable_pow (x : Exchangeable μ) : ∀ m : ℕ, Stable μ (· ^ m)
  | 0 => x.stable_one
  | m + 1 => fun ε e0 => by
    obtain ⟨N, h⟩ := x.stable_pow m _ (half_pos e0)
    obtain ⟨M, h'⟩ := x.stable_one _ (half_pos e0)
    refine ⟨N + M, fun s t _ _ i k => (integral_le_add _ _ (s.abs_pow_sub t m i k)).trans ?_⟩
    rw [integral_expect, integral_expect, ← add_halves ε]
    exact add_le_add (expect_le univ_nonempty fun _ _ => h s t (by omega) (by omega) ..) (expect_le univ_nonempty fun _ _ => h' s t (by omega) (by omega) ..)

theorem Stable.add (h : Stable μ p) (h' : Stable μ q) : Stable μ fun x => p x + q x := fun ε e0 => by
  obtain ⟨N, h⟩ := h _ (half_pos e0)
  obtain ⟨M, h'⟩ := h' _ (half_pos e0)
  refine ⟨N + M, fun s t _ _ i k => le_trans ?_ ((add_le_add (h s t (by omega) (by omega) i k) (h' s t (by omega) (by omega) i k)).trans (by simp))⟩
  exact integral_le_add _ _ fun ω => by simpa only [Sample.ker_add, add_sub_add_comm] using abs_add_le ..

omit [IsProbabilityMeasure μ] in
theorem Stable.smul (h : Stable μ p) (c : ℝ) : Stable μ fun x => c * p x := fun ε e0 => by
  obtain ⟨δ, d0, d⟩ := exists_pos_mul_lt e0 |c|
  refine (h δ d0).imp fun N h s t l m i k => ?_
  simp only [Sample.ker_smul, ← mul_sub, abs_mul, integral_const_mul]
  grw [h s t l m, d]

theorem Exchangeable.stable (x : Exchangeable μ) (c : Continuous p) : Stable μ p := fun ε e0 => by
  have poly (q : Polynomial ℝ) : Stable μ fun x => q.eval x := by
    induction q using Polynomial.induction_on' with
    | add _ _ h k => simpa using h.add k
    | monomial m c => simpa using (x.stable_pow m).smul c
  obtain ⟨q, near⟩ := exists_polynomial_near_of_continuousOn (-1) 1 p c.continuousOn (ε / 4) (by positivity)
  refine (poly q _ (half_pos e0)).imp fun N h s t l m i k => ?_
  have e (s : Sample) ω := s.abs_ker ω i k fun x h => (near x (abs_le.1 h)).le
  simp only [Sample.ker_sub] at e
  refine (integral_le_add (fun ω => |s.ker (q.eval ·) ω i k - t.ker (q.eval ·) ω i k|) (fun _ => ε / 2) fun ω => ?_).trans ?_
  · have := e s ω; have := e t ω; clear h near poly e; grind
  · grw [h s t l m]; simp

end FiniteCoverTheory.ApproximateModules.Arrays
