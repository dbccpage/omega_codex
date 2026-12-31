import Gln.GaussianModel.FiniteCovers.Companions.DigitInduction.RealDigit
import Gln.GaussianModel.FiniteCovers.Companions.DigitInduction.AdicDigits

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Box
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology Matrix MeasureTheory Set Real
open Integers (HoldsForMostPlaces window placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {ℓ : ℕ} [Fact ℓ.Prime]
  (B : Box T ℓ) [Values T] [LieValues T]

theorem defect_level (A : ℕ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ price ≤ (N : ℝ) ^ A, ∀ h ∈ Icc ((N : ℝ) ^ A)⁻¹ (N ^ A), ∀ n ≥ N ^ 2,
    ∀ ξ ≥ √(n : ℕ), ∀ P ≥ √(n : ℕ), defect T (B.Y price N 0 n) h ξ P ≤ defect T (B.Y price N 0 (N ^ 2)) h ξ P + ε := by
  filter_upwards [eventually_forall_ge_atTop.2 ((Ladder.lifts_top B).and (Ladder.blind_integral_mid_top_digit_le B A)), eventually_gt_atTop 0, eventually_cast_ge (56 / ε)]
    with N all pos large price lp h lh n ln ξ lξ P lP
  have := NeZero.of_pos pos; have sq := Nat.le_self_pow two_ne_zero N
  suffices defect T (B.Y price N 0 n) h ξ P + 56 / n ≤ defect T (B.Y price N 0 (N ^ 2)) h ξ P + ε from le_of_add_le_of_nonneg_left this (by positivity)
  induction n, ln using Nat.le_induction with
  | base => gcongr; exact (div_le_comm₀ (by positivity) p).2 (large.trans (Nat.cast_le.2 sq))
  | succ n ln ih =>
    have up : √n ≤ √(n + 1 : ℕ) := by gcongr; simp
    have le : (N : ℝ) ^ A ≤ (n + 1 : ℕ) ^ A := by gcongr; omega
    have : 0 < n := by omega
    obtain ⟨lifts, blind⟩ := all (n + 1) (by omega)
    grw [(lifts n rfl N (by omega) price).defect_le T (blind n rfl N (by omega) price (lp.trans le) h
      ⟨(inv_anti₀ (by positivity) le).trans lh.1, lh.2.trans le⟩ ξ lξ P lP), ← ih (up.trans lξ) (up.trans lP), add_assoc]
    gcongr; push_cast; field_simp; linarith

theorem defect_adic (price : ℝ) (N k : ℕ) [NeZero N] {h ε : ℝ} (q : 0 < h) (p : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ ξ ≥ √n, ∀ P ≥ √n,
    defect T (B.Y price N k n) h ξ P ≤ defect T (B.Y price N 0 n) h ξ P + ε := by
  have d : 0 < ε / 56 := by positivity
  filter_upwards [Ladder.lifts_adic B k price N d, Ladder.blind_integral_mid_adic_digits_le B k price N q (pow_pos d 2)] with n lifts blind ξ lξ P lP
  linarith [lifts.defect_le T (blind ξ lξ P lP)]

theorem coh_adic (price : ℝ) (N k : ℕ) [NeZero N] : Tendsto (fun n => B.coh price N k n - B.coh price N 0 n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨δ, d, small⟩ := ((show Continuous fun δ : ℝ => (106 + 104 * ‖Ladder.low B k B.s‖ + 32 * δ) * δ by fun_prop).tendsto' 0 0
    (by simp)).eventually_lt_const p |>.exists_gt
  have norm (k) : ∀ᶠ n : ℕ in atTop, ∫ z in unitBand Z √n, |‖B.Y price N k n z‖ ^ 2 - B.coh price N k n| ≤ δ := by
    obtain ⟨Z', _, q, -, fine⟩ := B.exists_fine k
    filter_upwards [fine, eventually_ge_atTop N, eventually_cast_ge 1, Rigid.Ladder.eventually_index two_ne_zero 0
      ((T.mixed_norm q 1).and ((eventually_cast_ge price).and (eventually_cast_ge δ⁻¹)))] with n fine lN one ⟨⟨law, lp, large⟩, far, _⟩
    exact (law _ _ _ (fine N lN _ price le_rfl lp) 0 _ (far.trans (Ladder.root_le one))).trans (inv_le_of_inv_le₀ d (by rwa [pow_one]))
  filter_upwards [Ladder.lifts_adic B k price N d, Ladder.blind_integral_mid_adic_digits_le B k price N one_pos (pow_pos d 2), norm k, norm 0,
    tendsto_root.eventually ((SlidingFunctions.Box.tendsto_mass D).eventually_const_le one_half_lt_one)] with n lifts blind e e' heavy
  rw [dist_zero_right]
  exact (lifts.norm_le T (fun z => ⟨B.norm_Y_le z, B.norm_Y_le z⟩) (B.R.mean_flag (Ladder.reads_first ..)) heavy (blind _ le_rfl _ le_rfl) e e').trans_lt small

end FiniteCoverTheory.FrobeniusIntegralMatrices.Box
