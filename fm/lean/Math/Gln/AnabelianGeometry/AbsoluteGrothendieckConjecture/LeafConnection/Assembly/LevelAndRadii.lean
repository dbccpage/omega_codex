import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.Assembly.GenericRadii

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LeafConnectionAssembly
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h : ℕ} {io : ℂ_[p] →+* CC} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC}

theorem as_norm_p (hL : Lin io β) : ‖(p : CC)‖ = (p : ℝ)⁻¹ :=
  c1_norm_p (io := io) (β := fun _ => β 0) ⟨hL.1, fun _ => hL.2 0⟩

omit [IsUltrametricDist CC] in
theorem as_lin_lev (hL : Lin io β) (j : ℕ) : Lin io (lev j β) := by
  refine ⟨hL.1, fun i => Fin.cases ⟨fun e => (hL.2 0).1 (funext fun a => ?_), fun a => ?_⟩ (fun i => hL.2 i.succ) i⟩
  · have := congrFun e a
    simp only [lev, Fin.cons_zero, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  · simp only [lev, Fin.cons_zero]
    rw [(hL.2 0).2 a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem as_gen_lev (hL : Lin io β) (j : ℕ) (i : Fin (m + 1)) {s : ℝ} (hs : ∀ t : ℤ, Gen1 (β i) ((p : ℝ) ^ t * s))
    (t : ℤ) : Gen1 (lev j β i) ((p : ℝ) ^ t * s) := by
  refine ⟨(hs t).1, (hs t).2.1, ?_⟩
  revert hs
  refine Fin.cases (fun hs x => ?_) (fun i hs => (hs t).2.2) i
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine fun e => (hs (t - j)).2.2 x (Eq.trans ?_ e)
  simp only [lev, Fin.cons_zero, norm_mul, norm_pow, as_norm_p hL, zpow_sub₀ hp, zpow_natCast, inv_pow]
  field_simp

theorem eventually_le_prime_pow_mul (x s : ℝ) (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, x ≤ (p : ℝ) ^ n * s :=
  ((tendsto_pow_atTop_atTop_of_one_lt (c1_p_one (p := p))).atTop_mul_const hs).eventually_ge_atTop x

theorem as_radii [CompleteSpace CC] [IsAlgClosed CC] (hL : Lin io β) (j : ℕ) (Q0 : DiscCoordinates β) (Q1 : DiscCoordinates (lev j β))
    {ε : ℝ} (hε : 0 < ε) : ∃ (R : ℝ) (δ : Fin m → ℝ), 0 < R ∧ (∀ i, 0 < δ i ∧ δ i ≤ ε) ∧ GenericAtAllScales β (rd p R δ 0 0) ∧
      (∀ a, R * ‖β 0 a‖ < expConvergenceRadius p → a ∈ PowerDivisibleExponents j β) ∧
      (∀ i, (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Q0.ρ i (rd p R δ 0 0 i)) ∧
      ∀ i, (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Q1.ρ i (rd p R δ 0 0 i) := by
  have hp1 := c1_p_one (p := p)
  have hp : (0 : ℝ) < p := zero_lt_one.trans hp1
  choose s hs using fun i => exists_generic_radius_zpow hL.1 (hL.2 i).1 (hL.2 i).2
  have hs0 : ∀ i, 0 < s i := fun i => by simpa using (hs i 0).1
  have hη : (p : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
  choose r0 hr0 using fun i => Q0.ρ_one i _ hη
  choose r1 hr1 using fun i => Q1.ρ_one i _ hη
  obtain ⟨η, hη0, hb⟩ := as_big hL.1 (hL.2 0).2 j
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i : Fin m => eventually_le_prime_pow_mul (p := p) (s i.succ) (ε * s 0)
    (mul_pos hε (hs0 0))).exists
  obtain ⟨N, hN, hN0, hN1⟩ := ((eventually_le_prime_pow_mul (p := p) (expConvergenceRadius p / η) (s 0) (hs0 0)).and
    ((eventually_all.2 fun i => eventually_le_prime_pow_mul (p := p) (r0 i) (s i) (hs0 i)).and
      (eventually_all.2 fun i => eventually_le_prime_pow_mul (p := p) (r1 i) (s i) (hs0 i)))).exists
  have hs00 := hs0 0
  have hrd : ∀ i, ∃ n : ℕ, N ≤ n ∧ rd p ((p : ℝ) ^ (N + k) * s 0) (fun i => s i.succ / (p ^ k * s 0)) 0 0 i =
      (p : ℝ) ^ (n : ℤ) * s i := fun i => by
    refine Fin.cases ⟨N + k, Nat.le_add_right _ _, ?_⟩ (fun i => ⟨N, le_rfl, ?_⟩) i
    · simp only [rd, Fin.cons_zero, pow_zero, one_mul, zpow_natCast]
    · simp only [rd, Fin.cons_succ, zpow_natCast, Nat.zero_sub, pow_zero, one_mul]
      field_simp
      ring
  have hmono : ∀ i (n : ℕ), N ≤ n → (p : ℝ) ^ N * s i ≤ (p : ℝ) ^ (n : ℤ) * s i := fun i n hn => by
    rw [zpow_natCast]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1.le hn) (hs0 i).le
  refine ⟨(p : ℝ) ^ (N + k) * s 0, fun i => s i.succ / (p ^ k * s 0), by positivity, fun i => ⟨?_, ?_⟩,
    fun t i => ?_, fun a ha => hb a ?_, fun i => ?_, fun i => ?_⟩
  · have := hs0 i.succ
    positivity
  · rw [div_le_iff₀ (by positivity)]
    exact (hk i).trans_eq (by ring)
  · obtain ⟨n, -, e⟩ := hrd i
    have := hs i (t + n)
    rw [zpow_add₀ hp.ne', mul_assoc, ← e] at this
    exact this
  · rw [div_le_iff₀ hη0] at hN
    have h1 := hmono 0 (N + k) (Nat.le_add_right _ _)
    rw [zpow_natCast] at h1
    exact lt_of_mul_lt_mul_left ((ha.trans_le hN).trans_le (mul_le_mul_of_nonneg_right h1 hη0.le)) (by positivity)
  · obtain ⟨n, hn, e⟩ := hrd i
    rw [e]
    exact hr0 i _ (hs i n) ((hN0 i).trans (hmono i n hn))
  · obtain ⟨n, hn, e⟩ := hrd i
    rw [e]
    exact hr1 i _ (as_gen_lev hL j i (hs i) n) ((hN1 i).trans (hmono i n hn))

theorem as_level (hL : Lin io β) {μ : ℝ} (hμ : 0 < μ) : ∃ (j : ℕ) (B : ℝ), 0 < B ∧ (∀ i a, ‖β i a‖ ≤ B) ∧
    ∀ Q : DiscCoordinates (lev j β), (p : ℝ) ^ (1 / 2 : ℝ) * ‖PowerSeries.coeff 1 (Q.l 0)‖⁻¹ ≤ μ ∧
      ∀ i : Fin m, (p : ℝ) ^ (1 / 2 : ℝ) * ‖PowerSeries.coeff 1 (Q.l i.succ)‖⁻¹ ≤ B := by
  have hp1 := c1_p_one (p := p)
  have hp : (0 : ℝ) < p := zero_lt_one.trans hp1
  obtain ⟨B, hB0, hB⟩ := exists_norm_linearForm_le (β := β) hL.1 fun i => (hL.2 i).2
  have hq : 1 ≤ (p : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hp1.le (by norm_num)
  obtain ⟨j, hj⟩ := (eventually_le_prime_pow_mul (p := p) ((p : ℝ) ^ (1 / 2 : ℝ) * (p * B)) μ hμ).exists
  have h1 : B ≤ (p : ℝ) ^ (1 / 2 : ℝ) * (p * B) :=
    (le_mul_of_one_le_left hB0 hp1.le).trans (le_mul_of_one_le_left (by positivity) hq)
  refine ⟨j, (p : ℝ) ^ (1 / 2 : ℝ) * (p * B) + 1, by positivity, fun i a => by linarith [hB i a], fun Q => ⟨?_, fun i => ?_⟩⟩
  · have := Q.l_big 0 (((p : ℝ) ^ j)⁻¹ * B) fun a => by
      simp only [lev, Fin.cons_zero, norm_mul, norm_pow, as_norm_p hL, inv_pow]
      exact mul_le_mul_of_nonneg_left (hB 0 a) (by positivity)
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
    rw [← div_le_iff₀' (by positivity)] at hj
    exact le_of_eq_of_le (by field_simp) hj
  · have := Q.l_big i.succ B fun a => hB i.succ a
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans (by linarith)

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LeafConnectionAssembly
