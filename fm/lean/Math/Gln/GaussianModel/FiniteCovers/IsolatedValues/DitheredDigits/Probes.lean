import Gln.GaussianModel.FiniteCovers.IsolatedValues.RepresentationMarks
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Cells.ShortCells
import Gln.GaussianModel.FiniteCovers.Probes.CostsPrice
import Gln.GaussianModel.FiniteCovers.Cells.BallVolumes

noncomputable section
namespace FiniteCoverTheory.Isolation.Dither
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives Probes Set Real MeasureTheory Filter

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (S : Scene P)
include S

theorem exists_cap : ∃ C : ℕ, ∀ ⦃N h ℓ : ℝ⦄ (ξ : ℝ) (x : Z), C + 2 ≤ N → 0 < h → ℓ ∈ Ioc 0 1 → ∃ β : Z → ℝ, IsOpenProfile β ∧ β ≤ strip h ξ ℓ ∧
    h * ℓ / N ^ C ≤ mass β ∧ (∀ z, β z ≠ 0 → dist (Z.phase z) (Z.phase x) ≤ 2 / N) ∧ (∀ u, variation β u ≤ 3 * h * N * dist u 1) ∧
      P.energy β ≤ .ofReal (N ^ C * h / ℓ * comass β) := by
  obtain ⟨d, vol⟩ := Linear.le_volume_colours Z
  obtain ⟨A, A0, energy⟩ := S.noDiffusion.strip_le
  obtain ⟨a, ha⟩ := exists_nat_ge (2 * A)
  refine ⟨d + 2 + a, fun N h ℓ ξ x big h0 l => ?_⟩
  have l0 := l.1
  obtain ⟨two, AN⟩ : 2 ≤ N ∧ 2 * A ≤ N := by push_cast at big; constructor <;> linarith [d.cast_nonneg (α := ℝ)]
  have N0 : 0 < N := by linarith
  have N1 : 1 ≤ N := by linarith
  let χ (z : Z) : ℝ := max (min (2 - N * dist (Z.phase z) (Z.phase x)) 1) 0
  have mem (z) : χ z ∈ Icc 0 1 := by simp [χ]
  have lip (y z) : |χ y - χ z| ≤ N * dist y z := (abs_max_sub_max_le_abs ..).trans ((abs_min_sub_min_le_max ..).trans (max_le (by
    rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_pos N0, abs_sub_comm]; gcongr
    exact (abs_dist_sub_le ..).trans (Linear.dist_eq_max y z ▸ le_max_right ..)) (by rw [sub_self, abs_zero]; positivity)))
  have cont : Continuous χ := (LipschitzWith.of_dist_le_mul (K := ⟨N, N0.le⟩) lip).continuous
  have o : IsOpenProfile (strip h ξ ℓ : Z → ℝ) := Cells.isOpenProfile_strip h0.le _ _
  have le : χ * strip h ξ ℓ ≤ strip h ξ ℓ := fun z => mul_le_of_le_one_left (o.nonneg z) (mem z).2
  have eq : χ * strip h ξ ℓ = (fun z => χ z * h) ⊓ strip h ξ ℓ := by
    ext z; by_cases m : z ∈ Z.pos ⁻¹' Ioo ξ (ξ + ℓ)
    · simp [constIndicatorProfile, indicator_of_mem m, h0, (mem z).2]
    · simp [constIndicatorProfile, indicator_of_notMem m, h0, (mem z).1]
  have o' : IsOpenProfile (χ * strip h ξ ℓ) := ⟨fun z => mul_nonneg (mem z).1 (o.nonneg z),
    eq ▸ (cont.mul continuous_const).lowerSemicontinuous.inf o.lsc, o.bdd.range_mono _ le, o.compact.mul_left⟩
  have low : h * ℓ / N ^ d ≤ mass (χ * strip h ξ ℓ) := by
    have v := vol x N⁻¹ (by positivity) (inv_anti₀ two_pos two) (Ioo ξ (ξ + ℓ)) measurableSet_Ioo
    rw [volume_Ioo, add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity)] at v
    refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (.of_forall o'.nonneg) o'.profile.integrable h)
    rw [mul_div_assoc, div_eq_inv_mul, ← inv_pow]; gcongr
    refine (ENNReal.ofReal_le_iff_le_toReal (o'.profile.integrable.measure_ge_lt_top h0).ne).1 (v.trans (measure_mono fun z m => ?_))
    have : N * dist (Z.phase z) (Z.phase x) < 1 := by rw [← lt_div_iff₀' N0, one_div]; exact m.2
    simp [constIndicatorProfile, indicator_of_mem (mem_preimage.2 m.1), show χ z = 1 by simp only [χ]; rw [min_eq_right (by linarith)]; simp]
  refine ⟨_, o', le, le_trans (by gcongr; omega) low, fun z ne => ?_, fun u => ?_, (energy χ h ξ ℓ N h0 l N1 mem lip).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [le_div_iff₀' N0]; by_contra! k
    exact left_ne_zero_of_mul ne (max_eq_right ((min_le_left ..).trans (by linarith)))
  · have a := variation_mul o mem lip u
    have b : variation (strip h ξ ℓ) u ≤ _ := variation_strip h0.le ξ (ξ + ℓ) u
    rw [Cheapness.mass_strip l0] at a
    linarith [mul_le_mul_of_nonneg_left (show 4 + N * ℓ ≤ 3 * N by nlinarith [l.2]) (show 0 ≤ h * dist u 1 by positivity)]
  · have co : exp ξ * mass (χ * strip h ξ ℓ) ≤ comass (χ * strip h ξ ℓ) := by
      rw [mass, ← integral_const_mul]
      refine integral_mono (o'.profile.integrable.const_mul _) (o'.profile.integrable_mul (by fun_prop)) fun z => ?_
      by_cases m : z ∈ Z.pos ⁻¹' Ioo ξ (ξ + ℓ)
      · exact mul_le_mul_of_nonneg_right (exp_le_exp.2 m.1.le) (o'.nonneg z)
      · simp [constIndicatorProfile, indicator_of_notMem m]
    calc _ ≤ A * h ^ 2 * exp ξ * ℓ * (2 * N / ℓ) := by gcongr; exact log_le_self (by positivity)
      _ ≤ N / 2 * h ^ 2 * exp ξ * ℓ * (2 * N / ℓ) := by gcongr; linarith
      _ = N ^ (d + 2) * h / ℓ * (exp ξ * (h * ℓ / N ^ d)) := by field_simp; ring
      _ ≤ _ := mul_le_mul (by gcongr N ^ ?_ * _ / _; omega) (le_trans (by gcongr) co) (by positivity) (by positivity)

theorem exists_cellFlag_bound_small_ball (C C' : ℕ) : ∃ a ≥ (6 : ℕ), ∀ᶠ K : ℕ in atTop, ∀ ⦃c : Comb⦄ ⦃Q : ℝ⦄ ⦃m : Mark P⦄ (x : Z), c.Bounded Q → K ≤ Q →
    (∀ j ∈ Icc 2 K, m.IsStepwiseBoundedMark C (Q ^ j)) → ∃ (w : ℕ) (β : Z → ℝ) (η Q' R b : ℝ),
      (∀ t, (c.marking (fun _ => m) t).Probed w β ((4 * a + 4 : ℕ) * log Q) η Q' R ∧ (c.marking (fun _ => m) t).SeparatedStripHypotheses β ((4 * a + 4 : ℕ) * log Q) η Q' Q) ∧
      (∀ j ≤ C', R * Q' ^ j ≤ exp ((4 * a + 4 : ℕ) * log Q)) ∧ 1 ≤ b ∧ 0 < η ∧ (w : ℝ) ∈ Icc (Q ^ 6) (Q ^ 7) ∧ b * η ≤ (Q ^ 11)⁻¹ ∧
      (∀ z, β z ≠ 0 → dist (Z.phase z) (Z.phase x) ≤ 2 / Q ^ 35) ∧ ∀ ⦃τ⦄, CellIn P.IsSubspaceOfW τ → (∀ z, ‖τ z‖ ≤ Q) →
        (∀ j ∈ Icc 2 K, IsBoundedTestFunction P C (Q ^ j) ((4 * a + 4 : ℕ) * log Q) τ) → ∃ ε ∈ Icc 0 (Q ^ 8)⁻¹, P.TruncatedHeightBoundPrice w β b ε (cellFlag (P.K w) β τ) := by
  obtain ⟨d, cap⟩ := exists_cap S
  obtain ⟨p, probe⟩ := S.eventually_strip_isTestProfile.exists
  obtain ⟨A, A1, restrict⟩ := P.price_cellFlag_bound_restrict_probe
  obtain ⟨e, he⟩ : ∃ e, e = 35 * d * 2 + 23 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = e * (C + p + 5) := ⟨_, rfl⟩
  have ef : 5 * e ≤ f := by rw [hf]; nlinarith
  refine ⟨f * (11 * C + 1 + C') + 6, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop (f * 11), tendsto_natCast_atTop_atTop.eventually_ge_atTop A] with K Kf KA c Q m x B KQ cheap
  set ξ := (4 * (f * (11 * C + 1 + C') + 6) + 4 : ℕ) * log Q
  have dQ : d + 4 ≤ Q := le_trans (by norm_cast; omega) KQ
  have q4 : 4 ≤ Q := by linarith [d.cast_nonneg (α := ℝ)]
  have q0 : 0 < Q := by linarith
  have q1 : 1 ≤ Q := by linarith
  have pw {i j : ℕ} (l : i ≤ j) : Q ^ i ≤ Q ^ j := pow_le_pow_right₀ q1 l
  have self {j : ℕ} (l : j ≠ 0) : Q ≤ Q ^ j := le_self_pow₀ q1 l
  obtain ⟨w, w6, w7⟩ : ∃ w : ℕ, Q ^ 6 ≤ w ∧ w ≤ Q ^ 7 := ⟨⌈Q ^ 6⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by
    rw [pow_succ Q 6]; nlinarith [one_le_pow₀ q1 (n := 6)])⟩
  have wQ : Q ≤ w := (self (by omega)).trans w6
  have q₁ : Q ≤ Q ^ e := self (by omega)
  have half : (Q ^ e)⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr; linarith
  obtain ⟨h, hh⟩ : ∃ h, h = ((Q ^ e) ^ (C + p + 3))⁻¹ := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; positivity
  have thin (j) (l : j ≤ C + p + 3) : h ≤ ((Q ^ e) ^ j)⁻¹ := by rw [hh]; gcongr; linarith
  have hη : h ≤ (Q ^ e)⁻¹ := by simpa using thin 1 (by omega)
  obtain ⟨β, o, le, low, near, var, energy⟩ := cap (N := Q ^ 35) (ℓ := (Q ^ e)⁻¹) ξ x (by linarith [self (j := 35) (by omega)]) h0 ⟨by positivity, by linarith⟩
  rw [← pow_mul] at low energy
  have big : P.IsTestProfile (strip h ξ (Q ^ e)⁻¹) ξ (Q ^ e)⁻¹ := probe (Q := Q ^ e) ξ (by linarith) half ⟨le_rfl, le_rfl⟩ ⟨h0, thin _ (by omega)⟩
  have pos : 0 < mass β := lt_of_lt_of_le (by positivity) low
  have small : P.IsTestProfile β ξ (Q ^ e)⁻¹ := ⟨o, pos, half, le.trans big.le, energy.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by
    calc _ ≤ Q ^ e * ((Q ^ e) ^ 3)⁻¹ / (Q ^ e)⁻¹ := by gcongr ?_ * ?_ / _; exacts [pw (by omega), thin 3 (by omega)]
      _ = _ := by field_simp) (integral_nonneg fun z => mul_nonneg (exp_pos _).le (o.nonneg z))))⟩
  have B' : c.Bounded (Q ^ f) := B.mono (self (by omega))
  have width : (w : ℝ) ∈ Icc (2 * c.b + 2 : ℝ) (Q ^ f) := ⟨B.b.trans wQ, w7.trans (pw (by omega))⟩
  refine ⟨w, β, (Q ^ e)⁻¹, Q ^ f, (Q ^ f) ^ (11 * C + 1), Q ^ (35 * d + 12), fun t => ⟨⟨B.free o (fun z ne => ?_) ?_, small,
    by simpa [Comb.mass_profile] using width, le_trans ?_ low, one_le_pow₀ (one_le_pow₀ q1),
    B'.nearBdl (fun _ => pow_mul Q f 11 ▸ cheap _ ⟨by omega, Kf⟩) width⟩, B'.combed (h' := h) (le.trans ?_) h0.le ?_ (fun u => (var u).trans ?_)
    (fun i => (B.h i).2) ⟨q0.le, self (by omega)⟩⟩, fun j l => ?_, one_le_pow₀ q1, by positivity, ⟨w6, w7⟩, ?_, near, fun τ cell norm k => ?_⟩
  · have : z ∈ Z.pos ⁻¹' Ioo ξ (ξ + (Q ^ e)⁻¹) := mem_of_indicator_ne_zero (((o.nonneg z).lt_of_ne' ne).trans_le (le z)).ne'
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_cast; omega) (log_nonneg q1)) this.1
  · have : mass β ≤ mass (strip h ξ (Q ^ e)⁻¹ : Z → ℝ) := integral_mono o.profile.integrable big.profile.profile.integrable le
    rw [Cheapness.mass_strip (by positivity)] at this
    nlinarith [width.1]
  · calc _ = h * (Q ^ e)⁻¹ / Q ^ e := by rw [hh, hf, pow_mul]; field_simp; ring
      _ ≤ _ := by gcongr _ / ?_; exact pw (by omega)
  · exact indicator_le_indicator_of_subset (preimage_mono (Ioo_subset_Ioo_right (by linarith [B.ℓ, inv_anti₀ q0 q₁]))) fun _ => h0.le
  · calc _ ≤ ((Q ^ e) ^ 2)⁻¹ * Q ^ e := by gcongr; exacts [thin 2 (by omega), B.J.trans q₁]
      _ = _ := by field_simp
  · gcongr
    calc _ ≤ Q * 1 * Q ^ 35 := by gcongr <;> linarith
      _ = Q ^ 36 := by ring
      _ ≤ _ := pw (by omega)
  · rw [exp_nat_mul, exp_log q0, ← pow_add, ← pow_mul]
    exact pw (by have := Nat.mul_le_mul_left f (Nat.add_le_add_left l (11 * C + 1)); omega)
  · calc _ = (Q ^ (35 * d + 11))⁻¹ := by rw [he]; field_simp; ring
      _ ≤ _ := inv_anti₀ (by positivity) (pw (by omega))
  have priced := (k e ⟨by omega, by omega⟩).truncatedHeightBoundPrice_cellFlag (w := w) (σ := Q ^ 2) (b := Q ^ (35 * d + 12)) cell (fun z => pow_le_pow_left₀ (by simp) (norm z) 2)
    ⟨by linarith, w7.trans (pw (by omega))⟩ ⟨h0, thin C (by omega)⟩ ⟨le_rfl, half⟩ (one_le_pow₀ q1)
  refine ⟨_, ⟨?_, ?_⟩, restrict (by exact_mod_cast q0.trans_le wQ) big o le pos (small.energy.trans (ENNReal.ofReal_le_ofReal ?_)) (by positivity) cell priced⟩
  · have := big.pos; positivity
  · rw [Cheapness.mass_strip (by positivity)]
    calc _ ≤ Q * (Q ^ 2 / Q ^ (35 * d + 12) + 2 * Q ^ (35 * d + 12) * (Q ^ e)⁻¹ + Q ^ (35 * d + 12) * (Q ^ e)⁻¹) *
          (h * (Q ^ e)⁻¹ / (h * (Q ^ e)⁻¹ / Q ^ (35 * d))) := by gcongr; linarith
      _ = (Q + 3) / Q ^ 10 := by rw [he]; field_simp; ring
      _ ≤ Q ^ 2 / Q ^ 10 := by gcongr; nlinarith
      _ = _ := by field_simp
  · gcongr _ * ?_
    exact integral_mono (o.profile.integrable_mul (by fun_prop)) (big.profile.profile.integrable_mul (by fun_prop))
      fun z => mul_le_mul_of_nonneg_left (le z) (exp_pos _).le

end FiniteCoverTheory.Isolation.Dither
