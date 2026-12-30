import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ClassicalProperties

open Complex MvPowerSeries
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.D
variable {ι σ : Type} [Fintype ι] [DecidableEq ι]

def mon (z : ι → ℂ) (d : ι →₀ ℕ) : ℂ := ∏ p, z p ^ d p
def dg (d : ι →₀ ℕ) : ℕ := ∑ p, d p
def Rep (f : MvPowerSeries ι ℂ) (z : ι → ℂ) (v : ℂ) : Prop := HasSum (fun d => coeff d f * mon z d) v

theorem fib {A B : Type} {u : A → ℂ} {v : ℂ} (h : HasSum u v) (φ : A → B) (s : B → Finset A)
    (hs : ∀ a b, a ∈ s b ↔ φ a = b) : HasSum (fun b => ∑ a ∈ s b, u a) v := by
  have := h.tsum_fiberwise φ
  convert this using 2 with b
  have e : φ ⁻¹' {b} = (s b : Set A) := by ext a; simp [hs]
  rw [e, Finset.tsum_subtype']

omit [DecidableEq ι] in
theorem mon_add (z : ι → ℂ) (d e : ι →₀ ℕ) : mon z (d + e) = mon z d * mon z e := by
  simp [mon, pow_add, Finset.prod_mul_distrib]

omit [DecidableEq ι] in
theorem mon_smul (q : ℂ) (z : ι → ℂ) (d : ι →₀ ℕ) : mon (q • z) d = mon z d * q ^ dg d := by
  simp [mon, dg, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_comm]

variable {f h : MvPowerSeries ι ℂ} {z : ι → ℂ} {v w : ℂ}

omit [DecidableEq ι] in
theorem Rep.add (a : Rep f z v) (b : Rep h z w) : Rep (f + h) z (v + w) := by
  have := HasSum.add a b
  simpa only [Rep, map_add, add_mul] using this

theorem Rep.mul (a : Rep f z v) (b : Rep h z w) : Rep (f * h) z (v * w) := by
  have s := summable_mul_of_summable_norm (HasSum.summable a).norm (HasSum.summable b).norm
  have := fib (HasSum.mul a b s) (fun x => x.1 + x.2) (fun d => Finset.HasAntidiagonal.antidiagonal d) (by simp)
  unfold Rep
  convert this using 2 with d
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx, mon_add]; ring

theorem rep_C (c : ℂ) (z : ι → ℂ) : Rep (algebraMap ℂ _ c) z c := by
  have := hasSum_single (f := fun d : ι →₀ ℕ => coeff d (algebraMap ℂ (MvPowerSeries ι ℂ) c) * mon z d) 0
    (fun d hd => by simp [MvPowerSeries.algebraMap_apply, coeff_C, hd])
  simpa [Rep, mon, MvPowerSeries.algebraMap_apply] using this

theorem rep_aeval {θ : σ → MvPowerSeries ι ℂ} {x : σ → ℂ} (a : ∀ s, Rep (θ s) z (x s)) (Q : MvPolynomial σ ℂ) :
    Rep (MvPolynomial.aeval θ Q) z (MvPolynomial.eval x Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using rep_C c z
  | add p q hp hq => simpa using hp.add hq
  | mul_X p s hp => simpa using hp.mul (a s)

omit [DecidableEq ι] in
theorem shift {m : ℕ} (h0 : ∀ d, dg d < m → coeff d f = 0) {q : ℂ} (a : Rep f (q • z) v) :
    v = q ^ m * ∑' d, coeff d f * mon z d * q ^ (dg d - m) := by
  rw [← tsum_mul_left, ← HasSum.tsum_eq a]
  refine tsum_congr fun d => ?_
  rcases lt_or_ge (dg d) m with k | k
  · simp [h0 d k]
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le k
    rw [mon_smul, hr, Nat.add_sub_cancel_left]; ring

omit [DecidableEq ι] in
theorem maximum_principle_norm_tsum_le {m : ℕ} {M : ℝ} (h0 : ∀ d, dg d < m → coeff d f = 0)
    (hM : ∀ q : ℂ, ‖q‖ = 1 → ∃ v, Rep f (q • z) v ∧ ‖v‖ ≤ M) {q : ℂ} (hq : ‖q‖ ≤ 1) :
    ‖∑' d, coeff d f * mon z d * q ^ (dg d - m)‖ ≤ M := by
  obtain ⟨v, h1, -⟩ := hM 1 (by simp)
  rw [one_smul] at h1
  have s := (HasSum.summable h1).norm
  have bd : ∀ (d : ι →₀ ℕ) (q : ℂ), q ∈ Metric.closedBall (0 : ℂ) 1 →
      ‖coeff d f * mon z d * q ^ (dg d - m)‖ ≤ ‖coeff d f * mon z d‖ := fun d q hq => by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (by simpa using hq))
  have dc : DiffContOnCl ℂ (fun q : ℂ => ∑' d, coeff d f * mon z d * q ^ (dg d - m)) (Metric.ball 0 1) := by
    refine ⟨differentiableOn_tsum_of_summable_norm s (fun d => by fun_prop) Metric.isOpen_ball
      fun d q hq => bd d q (Metric.ball_subset_closedBall hq), ?_⟩
    rw [closure_ball _ one_ne_zero]
    exact continuousOn_tsum (fun d => by fun_prop) s bd
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball dc (fun t ht => ?_) ?_
  · rw [frontier_ball _ one_ne_zero] at ht
    have ht' : ‖t‖ = 1 := by simpa using ht
    obtain ⟨v, h1, h2⟩ := hM t ht'
    rw [shift h0 h1, norm_mul, norm_pow, ht', one_pow, one_mul] at h2
    exact h2
  · rw [closure_ball _ one_ne_zero]; simpa using hq

omit [DecidableEq ι] in
theorem schwarz {m : ℕ} {M : ℝ} (h0 : ∀ d, dg d < m → coeff d f = 0)
    (hM : ∀ q : ℂ, ‖q‖ = 1 → ∃ v, Rep f (q • z) v ∧ ‖v‖ ≤ M) {q : ℂ} (hq : ‖q‖ ≤ 1)
    (a : Rep f (q • z) v) : ‖v‖ ≤ ‖q‖ ^ m * M := by
  rw [shift h0 a, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (maximum_principle_norm_tsum_le h0 hM hq) (by positivity)

theorem uniq (hz : ∀ z : ι → ℂ, (∀ p, 0 < ‖z p‖ ∧ ‖z p‖ < 1) → Rep f z 0) : f = 0 := by
  have key : ∀ m d, dg d < m → coeff d f = 0 := by
    intro m
    induction m with
    | zero => intro d hd; omega
    | succ m ih =>
      intro d hd
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd with k | k
      · exact ih d k
      have mem : ∀ d : ι →₀ ℕ, d ∈ Finset.univ.finsuppAntidiag m ↔ dg d = m := fun d => by
        simp [Finset.mem_finsuppAntidiag, dg]
      set P : MvPolynomial ι ℂ := ∑ d ∈ Finset.univ.finsuppAntidiag m, MvPolynomial.monomial d (coeff d f) with hP
      have inf : ((↑) '' Set.Ioo (0 : ℝ) 1 : Set ℂ).Infinite :=
        (Set.Ioo_infinite one_pos).image ofReal_injective.injOn
      have P0 : P = 0 := by
        refine MvPolynomial.funext_set (fun _ => ((↑) '' Set.Ioo (0 : ℝ) 1 : Set ℂ)) (fun _ => inf) fun z hz' => ?_
        have hn : ∀ p, 0 < ‖z p‖ ∧ ‖z p‖ < 1 := fun p => by
          obtain ⟨r, hr, e⟩ := hz' p (Set.mem_univ _)
          rw [← e, norm_real, Real.norm_of_nonneg hr.1.le]; exact hr
        have := maximum_principle_norm_tsum_le (z := z) (M := 0) (q := 0) ih (fun q hq => ⟨0, hz _ fun p => by
          simpa [hq] using hn p, by simp⟩) (by simp)
        rw [norm_le_zero_iff, tsum_eq_sum (s := Finset.univ.finsuppAntidiag m)] at this
        · rw [map_zero, hP, map_sum, ← this]
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [(mem d).mp hd, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
          simp [mon]
        · intro d hd
          rcases lt_or_gt_of_ne (mt (mem d).mpr hd) with k | k
          · simp [ih d k]
          · rw [zero_pow (by omega), mul_zero]
      have : P.coeff d = 0 := by simp [P0]
      rw [hP, MvPolynomial.coeff_sum] at this
      simpa [MvPolynomial.coeff_monomial, (mem d).mpr k] using this
  ext d
  simpa using key _ d (Nat.lt_succ_self _)

end MumfordTateTateForms.LG.LevelRing.D
