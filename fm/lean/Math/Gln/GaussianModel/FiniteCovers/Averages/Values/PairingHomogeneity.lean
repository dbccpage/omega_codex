import Gln.GaussianModel.FiniteCovers.Averages.Values.BackgroundExistence
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Invariance.Pairs

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology MeasureTheory Set Real
open GaussianFoundations.Integers (PrimePlace placesOver window log_prime_pos)
open GaussianFoundations.SlidingFunctions.Cells hiding Stage
open GaussianFoundations.SlidingFunctions.Cells.Alike
open LieCells

variable {L : Lin} [World L] [Sheaves L] [Places L] [Averaging L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {T : Frobenius D Z} {m : Z → L.SubspaceFlag} {P : ℝ}

theorem LieCells.Modelled.translates {t S} {e : ℝ} {q : Onto Z Z'} {A} (h : Modelled T m t (e ^ 3) S q A) (k : Marked m) (p : 0 < e) (f : A.R ≤ exp P) (ξ) :
    Nearly (onBand Z ξ) (2 * e) fun z => Nearly (window D 1 P) e fun ω => d2 (A.Y (q z * A.C.frob ω)) (T.avg m t (z * T.θ ω)) ≤ e := by
  simpa only [h.frob, map_mul] using Nearly.translates (ξ := ξ) (η := 2 * e) (μ := window D 1 P) (ε := e ^ 2) (fun p : Nat.Primes => log p) T.measurable_θ
    measurable_fst T.pos_θ (.of_forall fun _ => h.nearly k p (by linarith) _) p (by grw [A.window_le f]; linarith)

namespace IsCurveOf
variable [Linear Z'] {q : Onto Z Z'} {Q : Class L} {C : FullCurve D Z'} (curve : IsCurveOf T q Q C)
include curve

theorem setup (k : ℕ) : ∀ᶠ j : ℕ in atTop, (100 : ℝ) ≤ j ∧ ∃ e ∈ Ioc (0 : ℝ) 1, 100 * j ^ 4 * e ≤ ((j : ℝ) ^ k)⁻¹ ∧ ∀ m, FineIn Q q j m →
    ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) → y.mean = 0 → y.MomentLE j → (∀ z, ‖T.avg m t z‖ ≤ j ^ 3) ∧
      ∃ A M N y' S, Modelled T m t (e ^ 3) S q A ∧ Tests A M N y' ∧ j ≤ M ∧ M⁻¹ ≤ e ∧ d2 y' y ≤ e ∧
        ∀ ξ ≥ log j ^ 2, A.R ^ 20 ≤ exp ξ := by
  obtain ⟨b, h⟩ := curve.models ((k + 5) * 3)
  obtain ⟨K, h⟩ := h (b + 1) (by simp) ((b + (k + 5) * 3) * 5 * 34) (by omega)
  filter_upwards [h, eventually_cast_ge 288, eventually_log_ge (K * 20)] with j h big far
  have one : (1 : ℝ) ≤ j := by linarith
  have le (n) (l : n ≠ 0) := le_self_pow₀ one l
  refine ⟨by linarith, ((j : ℝ) ^ (k + 5))⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ one)⟩, by rw [pow_add]; field_simp; linarith,
    fun m f t y n z mo => ⟨fun z => ?_, ?_⟩⟩
  · grw [T.norm_avg_le f.marked, T.total_le (B := j) (fun ζ => (abs_of_nonneg (by simp)).trans_le ((f.moment ζ).norm_le one)) (log_natCast_nonneg j) fun ζ k => f.support (by simpa using k),
      log_le_self j.cast_nonneg]
    field_simp; nlinarith
  obtain ⟨φ, s, -, bound, mean, near⟩ := Marks.exists_truncation (M := j ^ (k + 5)) (by simp) (by linarith [le (k + 5) (by simp)]) z (mo.mono (le _ (by simp)))
  obtain ⟨S, c, o⟩ := exists_sites (y.comp φ s)
  obtain ⟨A, a, eb, -, eε, eR, -⟩ := h m f t S c
  have l := le (b + (k + 5) * 3) (by omega)
  refine ⟨A, j ^ (b + (k + 5) * 3), (j ^ (b + (k + 5) * 3)) ^ 5, _, S, by rwa [inv_pow, ← pow_mul], ⟨⟨one.trans l, ?_⟩, a.levels,
    eb.trans_le (pow_le_pow_right₀ one (by omega)), by simp [eε, pow_mul], n.comp (isLat_class _) s, fun τ => On.mono (o τ) a.subset, mean,
    (lawSupportedIn_comp _ s measurableSet_Icc bound).mono ?_⟩, l, inv_anti₀ (by positivity) (pow_le_pow_right₀ one (by omega)), near, fun ξ k => ?_⟩
  · push_cast; field_simp; linarith
  · rw [← pow_mul]; gcongr <;> omega
  · rw [eR, ← pow_mul, ← log_le_iff_le_exp (by positivity), log_pow]; push_cast; nlinarith [log_natCast_nonneg j]

theorem pairing : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ m, FineIn Q q j m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) → y.mean = 0 → y.MomentLE j →
    ∃ a, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |pair (T.avg m t z) y - a| ≤ ε j := by
  refine (exists_tiny (P := fun j ε => ∀ m, FineIn Q q j m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) → y.mean = 0 → y.MomentLE j →
    ∃ a, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |pair (T.avg m t z) y - a| ≤ ε) fun k => ?_).imp fun _ h => ⟨h.1, h.2.mono fun _ => And.right⟩
  filter_upwards [curve.setup k] with j ⟨big, e, ⟨p, one⟩, small, h⟩ m f t y n z mo
  obtain ⟨norm, A, M, N, y', S, o, s, -, l, near, far⟩ := h m f t y n z mo
  obtain ⟨a, h⟩ := s.pairing
  obtain ⟨c, -, clamp⟩ := exists_clamp a (B := j ^ 4) (by positivity)
  have ny := mo.norm_le (by linarith)
  replace clamp (z) := clamp (pair (T.avg m t z) y) (by grw [abs_pair_le, ny, norm, ← pow_succ]; simp)
  refine ⟨c, fun ξ k => (Nearly.integral_le (c := 4 * j ^ 4 * e) ((((h ξ (far ξ k)).onto q).and
    (o.nearly (e := e) f.marked p (by field_simp; exact one) ξ)).imp fun z ⟨u, v⟩ => (clamp z).1.trans ?_) (by positivity) (by positivity) fun z => (clamp z).2).trans ?_⟩
  · have x := abs_pair_sub_le (A.Y (q z)) (T.avg m t z) y'; have w := abs_pair_sub_le y' y (T.avg m t z)
    have : ‖y'‖ ≤ j ^ 4 := by nlinarith [le_of_abs_le (abs_norm_sub_le y' y), pow_le_pow_right₀ (a := (j : ℝ)) (by linarith) (show 2 ≤ 4 by simp)]
    have j4 : (j : ℝ) ^ 3 ≤ j ^ 4 := pow_le_pow_right₀ (by linarith) (by simp)
    replace x := x.trans (mul_le_mul v this (by simp) p.le); replace w := w.trans (mul_le_mul near ((norm z).trans j4) (by simp) p.le)
    have := le_mul_of_one_le_right p.le (one_le_pow₀ (a := (j : ℝ)) (n := 4) (by linarith))
    rw [Flag.pair_comm y, Flag.pair_comm y'] at w; rw [abs_le] at u x w ⊢; constructor <;> linarith
  · grw [l, probReal_univ]; linarith [show 0 ≤ j ^ 4 * e by positivity]

theorem midpoint : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ m, FineIn Q q j m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) → y.mean = 0 → y.MomentLE j →
    ∀ h ∈ Icc (j : ℝ)⁻¹ j, ∃ a, ∀ ξ ≥ log j ^ 2, ∀ P ≥ log j ^ 2, ∫ z in unitBand Z ξ,
      |(∫ ω, midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) y ∂window D 1 P) - a| ≤ ε j := by
  refine (exists_tiny (P := fun j ε => ∀ m, FineIn Q q j m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) → y.mean = 0 → y.MomentLE j →
    ∀ h ∈ Icc (j : ℝ)⁻¹ j, ∃ a, ∀ ξ ≥ log j ^ 2, ∀ P ≥ log j ^ 2, ∫ z in unitBand Z ξ,
      |(∫ ω, midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) y ∂window D 1 P) - a| ≤ ε) fun k => ?_).imp
    fun _ h => ⟨h.1, h.2.mono fun _ => And.right⟩
  filter_upwards [curve.setup k] with j ⟨big, e, ⟨p, one⟩, small, all⟩ m f t y n z mo h thick
  obtain ⟨norm, A, M, N, y', S, o, s, jM, l, near, far⟩ := all m f t y n z mo
  obtain ⟨a, all⟩ := s.midpoint (h := h) ⟨le_trans (by gcongr) thick.1, thick.2.trans jM⟩
  have ny := mo.norm_le (by linarith); have marked := f.marked; have pos : 0 ≤ j ^ 4 * e := by positivity
  obtain ⟨c, size, clamp⟩ := exists_clamp a (B := j ^ 4) (by positivity)
  replace clamp (v a z z') := clamp (midRampPairing v a (T.avg m t z) (T.avg m t z') y)
    ((abs_midRampPairing_le ..).trans ((mul_le_mul (b := (j : ℝ) ^ 3) (by linarith [norm z, norm z']) ny (by simp) (by positivity)).trans_eq (by ring)))
  refine ⟨c, fun ξ k P k' => ?_⟩
  have F := (A.le_pow 20).trans (far P k')
  have mean (z) : |(∫ ω, midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) y ∂window D 1 P) - c| ≤
      (∫ ω, |midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) y - c| ∂window D 1 P) + e * j ^ 4 := by
    have w := (A.weight F).trans (s.small.trans ((inv_anti₀ s.pos (by linarith [s.gap 1 34, s.le', s.pos])).trans l))
    grw [← abs_integral_le_integral_abs, integral_sub (BddReal.integrable (by fun_prop)) (integrable_const _), ← size, ← w, ← abs_mul, ← abs_add_le]
    simp [sub_mul]
  refine (Nearly.integral_le (c := 20 * j ^ 4 * e) (B := 5 * j ^ 4) (((((all ξ P (far ξ k) (far P k')).onto q).and
    (o.nearly (e := e) marked p (by field_simp; exact one) ξ)).and (o.translates marked p F ξ)).imp fun z ⟨⟨u, v⟩, w⟩ => ?_)
    (by positivity) (by positivity) fun z => ?_).trans (by grw [l, probReal_univ]; linarith)
  · have j4 : (j : ℝ) ^ 3 ≤ j ^ 4 := pow_le_pow_right₀ (by linarith) (by simp)
    have ny' : ‖y'‖ ≤ j ^ 4 := by nlinarith [le_of_abs_le (abs_norm_sub_le y' y), pow_le_pow_right₀ (a := (j : ℝ)) (by linarith) (show 2 ≤ 4 by simp)]
    refine (mean z).trans ((add_le_add (Nearly.integral_le (c := 5 * j ^ 4 * e) ((u.and w).imp fun ω ⟨u, w⟩ => (clamp ..).1.trans ?_) (by positivity)
      (by positivity) fun _ => (clamp ..).2) le_rfl).trans (by grw [l, A.window_le F]; linarith))
    rw [q.pos_hom, o.t_eq] at u
    generalize D.thick h _ ω = d at u ⊢
    have x := (abs_midRampPairing_sub_left ω.2 d (A.Y (q z)) (A.Y (q z * A.C.frob ω)) (T.avg m t z) (T.avg m t (z * T.θ ω)) y').trans
      (mul_le_mul (by grw [rampDist_le_l2Dist, rampDist_le_l2Dist]; linarith) ny' (by simp) p.le)
    have w := (abs_midRampPairing_sub_right ω.2 d (T.avg m t z) (T.avg m t (z * T.θ ω)) y' y).trans
      (mul_le_mul (b := (j : ℝ) ^ 4) (by linarith [norm z, norm (z * T.θ ω)]) near (by simp) (by positivity))
    have := le_mul_of_one_le_right p.le (one_le_pow₀ (a := (j : ℝ)) (n := 4) (by linarith))
    rw [abs_le] at u x w ⊢; constructor <;> linarith
  · grw [mean, integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const _) (.of_forall fun _ => (clamp ..).2), integral_const, smul_eq_mul,
      A.window_le F, one]
    linarith

end IsCurveOf
end FiniteCoverTheory
