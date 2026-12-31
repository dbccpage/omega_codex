import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Theta.GaussianDifferences
import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.ShortestVectorDivisor
import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.Basic

namespace FormsAsCovers.Summit.Boundary.Theta
open Grand Grand.𝔸 Grand.Chain Grand.Limit Real Filter Topology Finset
open FormsAsCovers.Boundary (HasUnits)

variable {n N : ℕ} {P : Type} [Divisors P] {a m s : ℝ}

theorem time_scale (c : Chain n) (S : c.Atomic s) (z : 0 < N) (l : c.fwd.scale (N : ℚ)⁻¹ s < s) : c.time 1 s ≤ c.time 1 (c.fwd.scale (N : ℚ)⁻¹ s) + c.z * N := by
  have ne : (N : ℚ) ≠ 0 := mod_cast z.ne'
  have back : c.fwd.scale N (c.fwd.scale (N : ℚ)⁻¹ s) = s := by
    rw [← c.fwd.scale_mul ne (inv_ne_zero ne), mul_inv_cancel₀ ne]
    exact (c.fwd.scale 1).injective (by rw [← c.fwd.scale_mul one_ne_zero one_ne_zero, one_mul])
  obtain e | pos := c.z_nonneg.eq_or_lt'
  · exact (l.not_ge (back.ge.trans ((c.beginsSharp e).scale_le (S.mono l.le) z.ne'))).elim
  have : NeZero N := ⟨z.ne'⟩
  have same := c.timeChange_eq_of_z_pos 1 (N * 1) pos (c.time 1 s)
  rw [modulusChangeTime, S.radius_time 1] at same
  have e := (c.carries_scale ne).time_eq (preimage_zeroAtom 1 ne) (S.mono l.le)
  rw [back, same, scalarGL_smul, ← anomaly, c.anomaly_nat z.ne'] at e
  linarith [c.fibreWeight_nonneg N, mul_le_mul_of_nonneg_left (log_le_self N.cast_nonneg) pos.le]

theorem scaledGaussianDifference_eq (c : Chain n) (z : 0 < N) (pos : 0 < m) (s) :
    c.upto (c.fwd.scale (N : ℚ)⁻¹ s) (scaledGaussianDifference n N m) + c.mirror.upto (-c.fwd.scale (N : ℚ)⁻¹ s) (scaledGaussianDifference n N m) =
      (N * m) ^ n * c.G (bell n (N * m)) + c.G (bell n (N * m)⁻¹) + 2 * (c.anomaly N + c.mirror.anomaly N) -
        (c.mirror.upto (-s) + c.upto (c.fwd.scale ((N * N : ℕ) : ℚ)⁻¹ s)) ((N * m) ^ n • bell n (N * m) + bell n N) := by
  have ne : (N : ℚ) ≠ 0 := mod_cast z.ne'
  have p : (0 : ℝ) < N := mod_cast z
  have q := mul_pos p pos
  have back : c.fwd.scale N (c.fwd.scale (N : ℚ)⁻¹ s) = s := by
    rw [← c.fwd.scale_mul ne (inv_ne_zero ne), mul_inv_cancel₀ ne]
    exact (c.fwd.scale 1).injective (by rw [← c.fwd.scale_mul one_ne_zero one_ne_zero, one_mul])
  have dual (s φ) : c.mirror.upto (-s) φ = c.G (Test.mirror φ) - c.upto s (Test.mirror φ) := by
    rw [← c.mirror_G, ← c.mirror.upto_add_mirror (-s)]; simp
  simp only [LinearMap.add_apply, dual, scaledGaussianDifference, map_sub, map_add, map_smul, mirror_shrink ne, mirror_shrink (inv_ne_zero ne), inv_inv,
    mirror_bell p, mirror_bell q, mirror_bell (inv_pos.2 q), c.upto_shrink ne, c.upto_shrink (inv_ne_zero ne), c.G_shrink ne, c.G_shrink (inv_ne_zero ne), back,
    ← Test.mirror_apply_zero, Nat.cast_mul, mul_inv (N : ℚ), c.fwd.scale_mul (inv_ne_zero ne) (inv_ne_zero ne), anomaly_inv, mirror_bell (inv_pos.2 p)]
  simp only [Test.smul_apply, smul_eq_mul, bell_zero p, bell_zero q, bell_zero (inv_pos.2 p), bell_zero (inv_pos.2 q), inv_pow, inv_inv]
  generalize (N : ℝ) * m = a at q
  field_simp; ring

theorem gauge_bell (n k) : ∃ S ≥ 0, ∀ a > 0, (bell n a).gauge k ≤ ((1 + a⁻¹) * (1 + a)) ^ k * S := by
  obtain ⟨F, e⟩ := (Graph.GraphBandOrders.isPair_gauss (d := n)).schwartz
  refine ⟨_, Schwartz.size_nonneg k F, fun a h => (Test.gauge_le (level_bell h) one_ne_zero le_rfl).trans ?_⟩
  grw [bell, dite_eq_left h, Test.seminorm_cell_le, Entry.size_stretch_le (inv_pos.2 h) (f := F) (a := 0)
    (by simp [e, (Graph.GraphBandOrders.isPair_gauss.dilate h).schwartz.choose_spec])]
  simp

variable {c : P → Chain n} (U : HasUnits c)
include U

theorem exists_early : ∃ T, (∀ p, -(T * majorant p) ∈ (c p).times 1) ∧ ∀ φ : Test (Fin n) ℝ, φ.level ∣ 1 → ∃ C, ∀ p s, (c p).Atomic s →
    (c p).time 1 s ≤ -(T * majorant p) → |(c p).upto s φ - φ 0 * (c p).time 1 s| ≤ C * majorant p := by
  obtain ⟨C, E⟩ := FormsAsCovers.Boundary.Good.estimates U
  obtain ⟨R, two, size, mod⟩ := FormsAsCovers.Boundary.Half.exists_moderate (n := n) one_pos (.int 1)
  have stop (p) (A : Entry.Atoms (c p) (.int 1)) : -((2 ^ C + C + 1) * majorant p) < A.stop 1 := by
    have pos := majorant_pos p
    have l : -((2 ^ C + C) * majorant p) ≤ -(2 ^ C * majorant p) := by gcongr; simp
    refine lt_of_lt_of_le (by linarith) ((A.le_stop (τ := -((2 ^ C + C) * majorant p)) one_pos).2 ⟨fun _ m => (c p).isLowerSet_times 1 (m.le.trans l)
      ((E p).early_times (N := .int 1) le_rfl (by simp)), (Entry.spread_mono _ (by gcongr; simp)).trans (E p).early_spread,
      fun a z w => l.trans ((E p).le_time A le_rfl (by simp) z (by simpa using w.2.trans one_le_two))⟩)
  refine ⟨_, fun p => (mod (stop p (Classical.arbitrary _))).1, fun φ l => ⟨R ^ C * (φ.seminorm C * (C + 1)), fun p s S le => ?_⟩⟩
  let A : Entry.Atoms (c p) (.int 1) := Classical.arbitrary _
  obtain ⟨a, b⟩ := mod (le.trans_lt (stop p A))
  have := (E p).before_sub_le A (F := 0) (ε := φ.seminorm C) two size a b (Window.fits_of_level l l) fun x => by
    simpa using (le_mul_inv_iff₀' (by positivity)).1 (FormsAsCovers.Boundary.Half.abs_le_seminorm φ C x)
  simp only [Pi.zero_apply, zero_mul, tsum_zero, sub_zero, (c p).before_eq_upto 1 a, S.radius_time 1] at this
  have pS := φ.seminorm_nonneg C
  grw [this, (E p).z_le]; exact le_of_eq (by ring)

theorem exists_narrow : ∃ C ≥ 0, ∀ p, ∃ s, ∀ K : ℕ, 0 < K → ∀ a ≥ (1 : ℝ),
    -(C * K * a ^ 2 * majorant p) ≤ ((c p).mirror.upto (-s) + (c p).upto ((c p).fwd.scale (K : ℚ)⁻¹ s)) (bell n a) := by
  obtain ⟨T, times, early⟩ := exists_early U
  obtain ⟨Z, E⟩ := FormsAsCovers.Boundary.Good.estimates U
  choose s S time using fun p => (c p).exists_time (times p)
  have late {φ : Test (Fin n) ℝ} (l : φ.level ∣ 1) : ∃ C, ∀ p, |(c p).mirror.upto (-s p) φ| ≤ C * majorant p := by
    obtain ⟨A, a⟩ := early _ (φ.level_mirror_dvd.trans l)
    obtain ⟨B, b⟩ := Divisors.exists_le (Divisors.unit_mem (U.1 (Test.mirror φ)))
    refine ⟨A + B + |Test.mirror φ 0 * T|, fun p => ?_⟩
    have e := (c p).mirror.upto_add_mirror (-s p) φ
    rw [mirror_G, Chain.mirror_mirror, neg_neg] at e
    have x := abs_le.1 (time p ▸ a p _ (S p) (time p).le)
    have y := abs_le.1 (b p)
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [majorant_pos p, le_abs_self (Test.mirror φ 0 * T), neg_abs_le (Test.mirror φ 0 * T)]
  have level : (gaussianDifference n).level ∣ 1 := Test.level_sub_dvd (level_bell (by simp)) (level_bell one_pos)
  obtain ⟨⟨A, x⟩, B, y⟩ := And.intro (early _ (level_bell one_pos)) (early _ level)
  obtain ⟨⟨A', x'⟩, B', y'⟩ := And.intro (late (level_bell one_pos)) (late level)
  refine ⟨|A + A' + T| + Z + 2 * |B + B'|, by positivity, fun p => ⟨s p, fun K z a one => ?_⟩⟩
  have pa := one_pos.trans_le one
  have pos := majorant_pos p
  have low (c : Chain n) (r) : c.upto r (bell n 1) ≤ c.upto r (bell n a) + 2 * a ^ 2 * c.upto r (gaussianDifference n) := by
    simpa only [map_add, map_smul, smul_eq_mul] using upto_le_upto c (φ := bell n 1) (ψ := bell n a + (2 * a ^ (2 : ℕ) : ℝ) • gaussianDifference n) (by simp [bell_zero, pa]) (le_bell pa · |>.2) r
  obtain ⟨r, le, R, before, after⟩ : ∃ r ≤ (c p).fwd.scale (K : ℚ)⁻¹ (s p), (c p).Atomic r ∧ (c p).time 1 r ≤ (c p).time 1 (s p) ∧
      (c p).time 1 (s p) ≤ (c p).time 1 r + (c p).z * K := by
    obtain l | l := le_or_gt (s p) ((c p).fwd.scale (K : ℚ)⁻¹ (s p))
    · exact ⟨_, l, S p, le_rfl, le_add_of_nonneg_right (mul_nonneg (c p).z_nonneg K.cast_nonneg)⟩
    · exact ⟨_, le_rfl, (S p).mono l.le, (((c p).timed 1).mono ((S p).mono l.le) (S p) l).le, time_scale _ (S p) z l⟩
  rw [time] at before after
  grw [(E p).z_le] at after
  replace x := neg_le_of_abs_le (x p r R before)
  replace y := le_of_abs_le (y p r R before)
  rw [bell_zero one_pos] at x
  rw [gaussianDifference_zero] at y
  have big : (A + A' + T) * 1 * 1 + Z * K * 1 + 2 * (B + B') * 1 * a ^ 2 ≤ |A + A' + T| * K * a ^ 2 + Z * K * a ^ 2 + 2 * |B + B'| * K * a ^ 2 := by
    have : (1 : ℝ) ≤ K := mod_cast z
    have := one_le_pow₀ (n := 2) one
    gcongr ?_ * ?_ * ?_ + _ * ?_ + 2 * ?_ * ?_ * _ <;> exact le_abs_self _
  have mono := upto_mono (c p) (bell_nonneg pa) le
  simp only [LinearMap.add_apply] at mono ⊢
  linarith [low (c p) r, low (c p).mirror (-s p), neg_le_of_abs_le (x' p), mul_le_mul_of_nonneg_right big pos.le,
    mul_le_mul_of_nonneg_left (add_le_add y (le_of_abs_le (y' p))) (sq_nonneg a)]

theorem exists_theta_polynomial_bound : ∃ C ≥ 0, ∀ N : ℕ, 0 < N → ∃ (r : P → ℝ) (K : ℕ) (A : ℝ), ∀ m ≥ (1 : ℝ), ∃ θ ∈ units P, ∀ p,
    (c p).upto (r p) (scaledGaussianDifference n N m) + (c p).mirror.upto (-r p) (scaledGaussianDifference n N m) ≤ min (θ p + C * (N * m) ^ (n + 4) * majorant p) (A * m ^ K * majorant p) := by
  obtain ⟨C, pC, narrow⟩ := exists_narrow U
  choose s narrow using narrow
  obtain ⟨k, B, bound⟩ := U.2
  obtain ⟨S, pS, gauge⟩ := gauge_bell n k
  refine ⟨2 * C, by positivity, fun N z => ?_⟩
  have legs : (fun p => 2 * ((c p).anomaly N + (c p).mirror.anomaly N)) ∈ units P := (units P).smul_mem 2 (add_mem (U.1 _) ((FormsAsCovers.Boundary.Good.units_mirror U).1 _))
  obtain ⟨L, le⟩ := Divisors.exists_le (Divisors.unit_mem legs)
  refine ⟨fun p => (c p).fwd.scale (N : ℚ)⁻¹ (s p), n + k + 4, (2 * (|B| * (4 ^ k * S)) + |L| + 2 * C) * N ^ (n + k + 4), fun m one =>
    ⟨_, add_mem (add_mem ((units P).smul_mem ((N * m) ^ n) (U.1 (bell n (N * m)))) (U.1 (bell n (N * m)⁻¹))) legs, fun p => ?_⟩⟩
  have oN : (1 : ℝ) ≤ N := mod_cast z
  have big : (N : ℝ) ≤ N * m := le_mul_of_one_le_right N.cast_nonneg one
  have pos := majorant_pos p
  rw [scaledGaussianDifference_eq _ z (by positivity), map_add, map_smul, mul_assoc _ _ (m ^ _), ← mul_pow]
  generalize N * m = a at big
  have oa := oN.trans big
  have cost {b} (l : 1 ≤ b) (u : b ≤ a) := le_trans (show -(C * (a * a) * a ^ 2 * majorant p) ≤ _ by push_cast; gcongr) (narrow p _ (mul_pos z z) b l)
  have small {b} (l : 0 < b) (e : (1 + b⁻¹) * (1 + b) = (1 + a⁻¹) * (1 + a)) : (c p).G (bell n b) ≤ |B| * ((4 * a) ^ k * S) * majorant p := by
    have := (bell n b).gauge_nonneg k
    grw [le_of_abs_le (bound _ p), le_abs_self B, gauge b l, e]
    gcongr _ * (?_ ^ k * _) * _; nlinarith [inv_le_one_of_one_le₀ oa]
  have power {j} (l : j ≤ n + k + 4) {x : ℝ} (h : 0 ≤ x) : x * a ^ j * majorant p ≤ x * a ^ (n + k + 4) * majorant p := by gcongr
  have x := mul_le_mul_of_nonneg_left (cost oa le_rfl) (show 0 ≤ a ^ n by positivity)
  have y : C * a ^ 4 * majorant p ≤ C * a ^ (n + 4) * majorant p := by gcongr; simp
  have pB : 0 ≤ |B| * (4 ^ k * S) := by positivity
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_pow] at small ⊢
  refine le_min (by linear_combination x + cost oN big + y) ?_
  linear_combination x + cost oN big + y + mul_le_mul_of_nonneg_left (small (b := a) (by positivity) rfl) (show 0 ≤ a ^ n by positivity) +
    small (b := a⁻¹) (by positivity) (by rw [inv_inv, mul_comm]) + le_of_abs_le (le p) + mul_le_mul_of_nonneg_right (le_abs_self L) pos.le +
    power (j := n + k) (by omega) pB + power (j := k) (by omega) pB + power (j := 0) (by omega) (abs_nonneg L) + 2 * power (j := n + 4) (by omega) pC

theorem exists_theta : ∃ C ≥ 0, ∀ φ : Exponent n, ∀ ε > 0, ∃ θ ∈ units P, ∀ p,
    |(c p).val φ| ≤ θ p + (C * (φ.val.level ^ (n + 4) * φ.val.sobolev (n + 6)) + ε) * majorant p := by
  obtain ⟨C, pC, craters⟩ := exists_theta_polynomial_bound U
  have zeta : Summable fun M : ℕ => ((M + 2 : ℝ) ^ 2)⁻¹ := mod_cast (summable_nat_add_iff 2).2 (summable_nat_pow_inv.2 one_lt_two)
  refine ⟨2 * exp π * 2 ^ (n + 6) * C * ∑' M : ℕ, ((M + 2 : ℝ) ^ 2)⁻¹, by positivity, fun φ ε pε => ?_⟩
  set N := φ.val.level
  obtain ⟨r, K, A, h⟩ := craters N φ.val.level_pos
  have two (M : ℕ) : (2 : ℝ) ≤ M + 2 := by simp
  choose θ unit le using fun M => h _ (one_le_two.trans (two M))
  have pw (k M) : 0 ≤ weight k (φ.val.sobolev k) M := by have : 0 ≤ φ.val.sobolev k := le_max_of_le_left (Test.gauge_nonneg ..); unfold weight; positivity
  set B := 2 * exp π * 2 ^ (K + 2) * φ.val.sobolev (K + 2) * A
  obtain ⟨J, tail⟩ := (((tendsto_sum_nat_add fun M : ℕ => ((M + 2 : ℝ) ^ 2)⁻¹).const_mul B).eventually_le_const (by simpa using pε)).exists
  refine ⟨∑ M ∈ range J, weight (n + 6) (φ.val.sobolev (n + 6)) M • θ M, sum_mem fun M _ => Submodule.smul_mem _ _ (unit M), fun p => ?_⟩
  let k (M) := if M < J then n + 6 else K + 2
  let a (M) := weight (k M) (φ.val.sobolev (k M)) M
  let u (c : Chain n) (s) (M : ℕ) := a M * c.upto s (scaledGaussianDifference n N (M + 2))
  have pos := majorant_pos p
  have pu (c s M) : 0 ≤ u c s M := mul_nonneg (pw ..) (upto_nonneg c (scaledGaussianDifference_zero φ.val.level_pos (two M)) (scaledGaussianDifference_nonneg φ.val.level_pos (two M)) s)
  have late (M) : u (c p) (r p) (M + J) + u (c p).mirror (-r p) (M + J) ≤ B * (((M + J : ℕ) + 2 : ℝ) ^ 2)⁻¹ * majorant p :=
    (mul_add ..).ge.trans ((mul_le_mul_of_nonneg_left (le_min_iff.1 (le _ p)).2 (pw ..)).trans_eq (by simp [k, weight, B]; field_simp; ring))
  have bound := (((summable_nat_add_iff J).2 zeta).hasSum.mul_left B).mul_right (majorant p)
  have rest := bound.summable.of_nonneg_of_le (fun _ => add_nonneg (pu ..) (pu ..)) late
  have sum := (summable_nat_add_iff (f := fun M => u (c p) (r p) M + u (c p).mirror (-r p) M) J).1 rest
  have s₁ := sum.of_nonneg_of_le (pu _ _) fun _ => le_add_of_nonneg_right (pu ..)
  have s₂ := sum.of_nonneg_of_le (pu _ _) fun _ => le_add_of_nonneg_left (pu ..)
  have half {c s} {ψ : Test (Fin n) ℝ} (l : ψ.level ∣ N) (z : ψ 0 = 0) (b : ∀ k, ψ.gauge k ≤ φ.val.sobolev k) (h : Summable (u c s)) : |c.upto s ψ| ≤ ∑' M, u c s M := by
    have w (M) : ∃ j ≥ 2, weight j (ψ.seminorm j) M ≤ a M := ⟨k M, by grind, by simp only [a, weight]; grw [ψ.seminorm_le_gauge, b]⟩
    exact abs_le'.2 ⟨upto_le_tsum c (Test.hasLevel_iff.2 ⟨φ.val.level_ne_zero, l⟩) z w h,
      map_neg (c.upto s) ψ ▸ upto_le_tsum c (Test.hasLevel_iff.2 ⟨φ.val.level_ne_zero, by simpa⟩) (by simpa) (by simpa using w) h⟩
  grw [val_apply, ← (c p).upto_add_mirror (r p), abs_add_le, half dvd_rfl φ.2 (fun _ => le_max_left ..) s₁,
    half φ.val.level_mirror_dvd (by simp) (fun _ => le_max_right ..) s₂, ← s₁.tsum_add s₂, ← sum.sum_add_tsum_nat_add J, hasSum_le late rest.hasSum bound, tail,
    ← zeta.sum_le_tsum (range J) fun _ _ => by positivity]
  swap
  · exact mul_nonneg (by positivity) (le_max_of_le_left (Test.gauge_nonneg ..))
  simp only [add_mul, ← add_assoc, add_le_add_iff_right, Finset.sum_apply, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun M m => (mul_add ..).ge.trans ((mul_le_mul_of_nonneg_left (le_min_iff.1 (le _ p)).1 (pw ..)).trans_eq ?_)
  simp only [k, mem_range.1 m, ite_true, weight, Pi.smul_apply, smul_eq_mul, mul_pow]; field_simp; ring

end FormsAsCovers.Summit.Boundary.Theta
