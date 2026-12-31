import Gln.GaussianModel.FiniteCovers.GenericPrime.Marks.LowerSum
import Gln.GaussianModel.FiniteCovers.GenericPrime.Marks.Transfer
import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.WindowWeight

noncomputable section
namespace FiniteCoverTheory.Generic.Marks
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Cost Real Set Plane.Band Filter
open Cost.Marks (dim dim_pos Below)
open Integers (placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (T : Target P) (G : Gauss P.c.C)
  [Fact (G.sites ⊆ P.sitesᶜ)] (a : ℕ)

theorem ae_gauss {q} (h : T.Large q) (m : q.1 % 4 = 1) :
    ∀ᵐ v ∂placesOver P.D q, P.θ (q, v) ∈ T.H ∧ ∃ g : GaussianInt, g.norm = q.1 ∧ T.χ (P.θ (q, v)) = g :=
  h.ae.mono fun v ⟨i, g, e⟩ => ⟨i.2 m, g, by
    have := T.norm (i.2 m)
    rw [e, ← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm, Flow.exp, P.pos_θ, exp_log (Nat.cast_pos.2 q.2.pos)] at this
    exact_mod_cast this, e⟩

theorem beyond_log {Q : ℝ → Prop} (h : ∀ᶠ s in atTop, Q s) : ∀ᶠ n : ℕ in atTop, ∀ s ≥ log n, Q s :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_forall_ge_atTop.2 h)

theorem eventually_le_mul (C : ℝ) {δ : ℝ} (p : 0 < δ) : ∀ᶠ s in atTop, C ≤ δ * s := (tendsto_id.const_mul_atTop p).eventually_ge_atTop C

theorem eventually_log_pow (C : ℝ) (A : ℕ) : ∀ᶠ s in atTop, C * log s ^ A ≤ s := by
  filter_upwards [((isLittleO_pow_log_id_atTop (n := A)).const_mul_left C).eventuallyLE, eventually_ge_atTop 0] with s h p
  exact (le_abs_self _).trans (h.trans (abs_of_nonneg p).le)

theorem linkLoss_le (w : ℕ) : linkLoss a (2 ^ w) ≤ linkLoss a 1 + 5 * dim a * w := by
  have := slip_mul_le_add_card_mul_logb (a := a) (B := 8 * (a + 1) ^ 2) (R := 2 ^ w) (by positivity) (one_le_pow₀ one_le_two)
  rw [Cost.Marks.card_coord, logb_pow, logb_self_eq_one one_lt_two] at this
  rw [linkLoss, linkLoss, one_mul]; linarith

theorem levels {B C d w t U n : ℕ} (big : 200 * B + 5 * C + d + w + 7000 ≤ t) (l : t ≤ U) (u : 2 * U ≤ n) (e : n ≤ 2 ^ U) :
    (C * n ^ 2 ≤ n ^ 3 ∧ n ^ 3 < 2 ^ (3 * U + 1) ∧ C * (3 * U + 1 + 1) ≤ U ^ 2) ∧ (2 * U ^ 2 ≤ n ^ 2 ∧ 100 * ((2 * B + 60) * U + 1) ≤ U ^ 2 ∧ 10 * U ≤ U ^ 2) ∧
      500 * n ^ 2 + B * (2 * U) ≤ n ^ 3 ∧ t ^ 2 + t ^ 2 + 1 + d ≤ n ^ 3 ∧ (n ^ 3) ^ 20 ≤ 2 ^ ((2 * B + 60) * U) := by
  have a := Nat.mul_le_mul_right U (big.trans l)
  have b := Nat.mul_le_mul_right (n ^ 2) (show 5 * C + 7000 ≤ n by omega)
  have c := Nat.pow_le_pow_left u 2
  have := Nat.pow_le_pow_left l 2
  have := Nat.mul_le_mul_left C (show 1 ≤ U by omega)
  have := (B * U).zero_le; have := (d * U).zero_le; have := (w * U).zero_le; have := (C * n ^ 2).zero_le
  have := B.zero_le; have := C.zero_le; have := d.zero_le; have := w.zero_le
  refine ⟨⟨by linarith, ?_, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, ?_⟩
  · grw [e, ← pow_mul]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
  · grw [e, ← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by linarith)

set_option maxHeartbeats 800000 in
theorem exists_topRungConclusion [P.HasInfinity] (w : ℕ) : ∃ κ : ℕ, ∀ A : ℕ, ∀ δ > 0, ∃ c ≥ 1, ∀ᶠ n : ℕ in atTop, ∀ (ξ : ℝ) (t e : ℕ), κ * log n ≤ ξ →
    ξ ≤ (t + e : ℕ) → (t + e : ℕ) ≤ log n ^ A → (∀ q ∈ window ξ, 2 ^ e ≤ 2 ^ w * (q : ℝ) ^ a ∧ (q : ℝ) ^ a ≤ 2 ^ (e + w)) →
      (window ξ).Nonempty ∧ ∃ t' ≤ t + e, log n ≤ t' ∧ TopRungConclusion T G a (window ξ) t t' (n ^ 2) c (30 * δ) := by
  obtain ⟨κ, top⟩ := exists_top T G a
  obtain ⟨B, rounds⟩ := Cost.Marks.exists_rounds T a
  obtain ⟨C, step⟩ := Cost.Marks.step G T a
  obtain ⟨E, ladder⟩ := (Cost.Marks.climbs G T a).choose_spec.top
  refine ⟨60 * κ + 120, fun A δ pδ => ?_⟩
  have d1 : (1 : ℝ) ≤ dim a := mod_cast dim_pos a
  obtain ⟨d, many⟩ := pow_unbounded_of_one_lt ((dim a + 1) / δ ^ 2) one_lt_two
  replace many : (dim a + 1) / 2 ^ d ≤ δ ^ 2 := (div_le_comm₀ (by positivity) (by positivity)).1 many.le
  obtain ⟨ε, mem, ε₁, ε₂⟩ : ∃ ε ∈ Ioc (0 : ℝ) (1 / 2), 5 ^ d * (6 + 5 * √(dim a)) * ε ≤ δ ∧ 40 * dim a * ε ≤ δ ^ 2 :=
    ⟨min (1 / 2) (min (δ / (5 ^ d * (6 + 5 * √(dim a)))) (δ ^ 2 / (40 * dim a))), ⟨by positivity, min_le_left ..⟩,
      (le_div_iff₀' (by positivity)).1 (by simp), (le_div_iff₀' (by positivity)).1 (by simp)⟩
  have pε := mem.1
  obtain ⟨c₁, top⟩ := top (A + 1) ε pε
  obtain ⟨c, lc⟩ := ((eventually_ge_atTop (ε⁻¹ ^ E)).and ((eventually_ge_atTop (√(dim a) * (|c₁| + 1))).and (eventually_ge_atTop 2))).exists
  refine ⟨c + c + 1, by linarith [lc.2.2], ?_⟩
  have cube : Tendsto (fun n : ℕ => ((n ^ 3 : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop three_ne_zero)
  filter_upwards [((tendsto_pow_atTop (n := 20) (by simp)).comp cube).eventually top, cube.eventually_ge_atTop δ⁻¹,
    tendsto_natCast_atTop_atTop.eventually (eventually_log_pow 2 A), beyond_log (eventually_log_pow (2 * ε⁻¹ ^ E) 1), beyond_log (eventually_ge_atTop 1),
    beyond_log ((eventually_weight T).and (eventually_large T)), beyond_log (eventually_ge_atTop c),
    beyond_log (eventually_ge_atTop ((200 * B + 5 * C + d + w + 7000 : ℕ) : ℝ)), beyond_log (eventually_le_mul (8 * (carryEntropy a 0 + carryEntropy a 2)) (pow_pos pδ 2)),
    beyond_log (eventually_le_mul (4 * (linkLoss a 1 + 5 * dim a * w)) (pow_pos pδ 2)),
    beyond_log (eventually_le_mul (2 * (4 * carryEntropy a 2 + 2 * carryEntropy a 4)) (pow_pos pε 2))]
    with n top inv small climb one remote above big long₁ long₂ long₃ ξ t e lξ lU lA size
  generalize eq : t + e = U at *
  have one := one _ le_rfl
  have lξ' : 120 * log n ≤ ξ := le_trans (by gcongr; simp) lξ
  obtain ⟨heavy, large⟩ := remote ξ (by linarith only [lξ', one])
  have ne : (window ξ).Nonempty := Finset.nonempty_of_sum_ne_zero (f := fun q : Nat.Primes => log q / q) (heavy.1.trans_lt' (by norm_num)).ne'
  have gauss (q) (h : q ∈ window ξ) := ae_gauss T (large q (around_subset (ξ := ξ) (r := 1 / 50) (by norm_num) h)) (mem_around.1 h).1
  have U2 : 2 ≤ U := by exact_mod_cast (by linarith only [lξ', one, lU] : (2 : ℝ) ≤ U)
  obtain ⟨t', le, ge, ladder⟩ := ladder ε mem (U ^ 2) U (by nlinarith only [U2])
    (by push_cast; rw [log_pow]; push_cast; linarith only [climb U (by linarith only [lξ', one, lU])]) (by nlinarith only [U2])
  have half : (U : ℝ) ≤ 2 * t' := by nlinarith only [ge, mem.2, U.cast_nonneg (α := ℝ)]
  have lt : log n ≤ t' := by linarith only [lξ', one, lU, half]
  have big := Nat.cast_le.1 (big _ lt)
  obtain ⟨s, l, fin, fits, digits⟩ := levels (n := n) big le (by exact_mod_cast (by linarith only [small, lA] : 2 * (U : ℝ) ≤ n)) (by
    exact_mod_cast le_pow_of_log_le (x := n) (n := U) two_pos (by nlinarith only [lξ', one, lU, log_two_gt_d9]))
  obtain ⟨sc, step⟩ := step s.1 s.2.1 s.2.2 l.1
  have yx : ((n ^ 3 : ℕ) : ℝ) ≤ (n ^ 3 : ℕ) ^ 20 := mod_cast Nat.le_self_pow (by simp) _
  replace fits : (t' ^ 2 + t' ^ 2 + 1 + d : ℝ) ≤ (n ^ 3 : ℕ) := mod_cast fits
  have ct : c ≤ t' ^ 2 := (above _ lt).trans (mod_cast Nat.le_self_pow two_ne_zero _)
  have d0 := d.cast_nonneg (α := ℝ)
  have lg : log (((n ^ 3 : ℕ) : ℝ) ^ 20) = 60 * log n := by push_cast; rw [log_pow, log_pow]; push_cast; ring
  obtain ⟨ζ, fine, r⟩ := rounds (2 * U) (n ^ 2) (by omega)
  replace r (z) (h : z ∈ T.zone (2 * U : ℕ)) := r ((2 * B + 60) * U) (by linarith only [U2]) z h.1 h.2
  simp only [Function.comp, lg] at top
  obtain ⟨Ω, _, _, m, M, X₀, ready, norm, f⟩ := exists_start d sc ladder fine.1 r
    (top ξ (2 * U) t' _ _ ζ (by push_cast at lξ; linarith only [lξ, one]) (by simpa) (by linarith only [lξ', lU, half])
      (by have : (U : ℝ) ≤ (60 * log n) ^ A := lA.trans (by gcongr; linarith only [one])
          grw [le, pow_succ, ← this, ← one]; push_cast; linarith only [U.cast_nonneg (α := ℝ)]) (by omega)
      (fine.mono le_rfl ((Nat.cast_le.2 fin).trans yx)) r) ne
    (fun q h => ⟨by push_cast; linarith only [(abs_lt.1 (mem_around.1 h).2).2, lU, lξ', one], (gauss q h).mono fun _ h => h.1⟩) (by norm_cast; omega)
    ⟨pε.le, by linarith only [mem.2]⟩ lc ct (by linarith only [fits, yx, d0, ct, lc.2.2]) (mod_cast digits) (by omega) (by omega) (long₃ _ lt)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨X, ready, norm', f⟩ := exists_mean (t := t) (K := 2 ^ (v + w)) sc ready (by linarith only [fits, yx, d0, ct]) (fits.trans yx) f
    (fun z o => (r z ((Cost.Marks.mem_target o).imp_right (·.trans (by norm_cast; omega)))).left) (by omega) (by omega) (by omega) (one_le_pow₀ one_le_two)
    (fun q h => (gauss q h).mono fun _ h => h.2)
    (fun q h => ⟨(Below.of_le (e := (e + w : ℕ)) (by positivity) (by rw [zpow_natCast]; exact (size q h).2)).mono,
      by grw [(size q h).2, ← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega),
      by rw [pow_add, mul_mul_mul_comm]; grw [← (size q h).1, ← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)⟩) pδ.le
    (by
      have : (v : ℝ) ≤ 2 * ε * t' := by push_cast at ge half; nlinarith only [ge, half, pε]
      grw [linkLoss_le, Nat.cast_add, this]; nlinarith only [long₂ _ lt, ε₂, t'.cast_nonneg (α := ℝ)]) many
  replace f := f.mono (ε' := 3 * δ) (by linarith only [ε₁])
  obtain ⟨Ω', _, _, M', l', Y, rfl, -, cheap, -, firm, X', linked, near⟩ := step ready (by linarith only [fits, d0, ct]) fits
  obtain ⟨norm'', moved⟩ := of_linked f linked (by omega) pδ.le (long₁ _ lt)
  have y1 := Nat.cast_inv_le_one (α := ℝ) (n ^ 3)
  exact ⟨ne, t', le, lt, Ω', ‹_›, ‹_›, M', l'.trans (rungs _ d m).top, _, fun s => m.get (l'.get s).1.1 (), Y, by simp [rungs], firm, cheap.mono (by linarith only [y1]),
    by linarith only [(abs_le.1 ((abs_norm_sub_le _ _).trans near)).2, norm, norm', norm'', y1],
    (f.of_dist (dist_triangle Y X' X)).mono (by linarith only [moved, Tests.dist_le_d2 (by simp) Y X', near, inv_le_of_inv_le₀ pδ inv, pδ])⟩

end FiniteCoverTheory.Generic.Marks
