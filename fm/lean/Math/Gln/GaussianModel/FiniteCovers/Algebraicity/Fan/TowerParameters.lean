import Gln.GaussianModel.FiniteCovers.Algebraicity.Fan.WindowComparison
import Gln.GaussianModel.FiniteCovers.Algebraicity.Existence.RootsStatement

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Fan
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Real Filter
variable {n : ℕ} {a x Δ : ℝ}

theorem mem_window (p : Nat.Primes) : p.1 ∈ window x ↔ x ≤ log p ∧ log p ≤ x + 1 / 2 := by
  rw [window, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le, ← exp_add, Nat.le_floor_iff (exp_pos _).le,
    le_log_iff_exp_le (Integers.prime_pos p), log_le_iff_le_exp (Integers.prime_pos p), add_comm, and_iff_left p.2]

def flat (x Δ : ℝ) : Nat.Primes →₀ ℝ := .indicator ((window x).preimage (fun p : Nat.Primes => p.1) Nat.Primes.coe_nat_injective.injOn) fun _ _ => Δ

theorem flat_apply (p) : flat x Δ p = if p.1 ∈ window x then Δ else 0 := by classical simp [flat]

theorem degree_flat : (flat x Δ).degree = Δ * (window x).card := by
  classical
  rw [flat, Marks.degree_eq (Finsupp.support_indicator_subset ..), Finset.sum_congr rfl fun _ m => Finsupp.indicator_of_mem m _,
    Finset.sum_preimage (g := fun _ => Δ) (hg := fun p m h => (h ⟨⟨p, (Finset.mem_filter.1 m).2⟩, rfl⟩).elim)]
  simp [mul_comm]

theorem Far.fills_flat (h : Far n a) (l : a ≤ x) (pos : 0 < Δ) : Fills (flat x Δ) x (log Δ + (x + 1 / 2) - log x) := by
  have one := h.one.trans l
  have e : exp (log Δ + (x + 1 / 2) - log x) = Δ / (x / exp (x + 1 / 2)) := by
    rw [exp_sub, exp_add, exp_log pos, exp_log (by linarith), div_div_eq_mul_div]
  have nonneg (p) : 0 ≤ flat x Δ p := by rw [flat_apply]; positivity
  refine ⟨nonneg, fun p => ?_, ?_⟩
  · rw [flat_apply]
    split_ifs with m
    · obtain ⟨lo, up⟩ := (mem_window p).1 m
      rw [e, Marks.weights_apply, ite_eq_left ⟨lo, by linarith⟩, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have := Integers.prime_pos p
      gcongr
      exact le_exp_of_log_le up
    · exact mul_nonneg (exp_pos _).le (Marks.weights_nonneg ..)
  have := Marks.degree_nonneg (u := (2 * x / exp x) • flat x Δ - Δ • Marks.weights (1 / 2) x) fun p => sub_nonneg.2 <| by
    simp only [Finsupp.smul_apply, smul_eq_mul, Marks.weights_apply]
    split_ifs with m
    · rw [flat_apply, ite_eq_left ((mem_window p).2 ⟨m.1, m.2.le⟩), mul_comm]
      gcongr
      exacts [by linarith [m.2], (le_log_iff_exp_le (Integers.prime_pos p)).1 m.1]
    · exact (mul_zero _).trans_le (mul_nonneg (by positivity) (nonneg p))
  rw [map_sub, Marks.degree_smul, Marks.degree_smul, sub_nonneg, div_mul_eq_mul_div, le_div_iff₀ (exp_pos _)] at this
  grw [← (h.degree_mem (ℓ := 1 / 2) l).1] at this
  grw [e, div_div_eq_mul_div, div_le_iff₀ (by linarith), exp_add, show exp (1 / 2) ≤ 2 from
    (le_log_iff_exp_le two_pos).1 (by linarith [log_two_gt_d9])]
  linarith [mul_pos pos (exp_pos x)]

theorem eventually_far [PrimeWeights] : ∀ᶠ n : ℕ in atTop, Far n (5 * log n - 1) := by
  obtain ⟨M, pos, h⟩ := Marks.exists_weighs
  have lim := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [lim.eventually_ge_atTop 10, (tendsto_log_atTop.comp lim).eventually_ge_atTop 1,
    (tendsto_log_atTop.comp lim).eventually_ge_atTop (4 * log M + 1)] with n big (one : _ ≤ log n) (le : _ ≤ log n)
  refine ⟨big, by linarith, fun p l => ?_⟩
  grw [h p l]
  conv_lhs => rw [← exp_log pos]; arg 1; rw [← exp_log (x := n) (by linarith)]
  rw [← exp_add, ← exp_add, exp_le_one_iff]
  linarith

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : SlidingFunctions.Tower D Z)

theorem eventually_frame [PrimeWeights] [SlidingFunctions.Averaging L] [Motives.Averages L] [SlidingFunctions.Values T] : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (c : (ZMod (2 ^ n))ˣ → L.SubspaceFlag) (δ : ℝ), Orbit c → 1 ≤ δ → (∀ q : ℕ, Odd q → log q ≤ 10 * log n ^ 2 → d2 (c (oddUnit n q)) (c 1) ≤ δ) →
      Frame D (5 * log n - 1) (9 * log n ^ 2) (C * log n) δ c := by
  obtain ⟨C, h⟩ := eventually_obeys T
  have C0 := C.cast_nonneg (α := ℝ)
  refine ⟨C + 2, by linarith, ?_⟩
  filter_upwards [h, eventually_far, (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3]
    with n h far (three : _ ≤ log n) c δ o one near
  have big := far.big
  refine ⟨o, h c o _ le_rfl _ (by linarith), far, by nlinarith, ?_, one, fun p lo up => near p (p.2.odd_of_ne_two fun e => ?_) (by nlinarith)⟩
  · grw [← show log n + log n ≤ (C + 2) * log n by nlinarith, exp_add, exp_log (by linarith)]
    nlinarith
  · rw [e] at lo; push_cast at lo; nlinarith [log_two_lt_d9]

end FiniteCoverTheory.DivisibilityMarkings.Fan
