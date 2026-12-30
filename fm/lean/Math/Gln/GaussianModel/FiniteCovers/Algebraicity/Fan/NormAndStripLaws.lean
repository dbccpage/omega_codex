import Gln.GaussianModel.FiniteCovers.Algebraicity.Fan.OddResidues
import Gln.GaussianModel.FiniteCovers.Algebraicity.Fan.RootsOfUnity
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Fan
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Real Filter Set
open Integers (placesOver)
variable {L : Lin} [World L] {n : ℕ} {c : (ZMod (2 ^ n))ˣ → L.SubspaceFlag} {ℓ : ℝ}

structure Orbit (c : (ZMod (2 ^ n))ˣ → L.SubspaceFlag) : Prop where
  neutral (u) : (c u).In (Neutral ·)
  mean_eq (u) : (c u).mean = 0
  moment (u) : (c u).MomentLE (n ^ 3)
  sq_norm_le : ‖c 1‖ ^ 2 ≤ n
  aut (u) : ∃ τ : Aut L, ∀ v, c (u * v) = τ • c v

theorem Orbit.norm_eq (h : Orbit c) (u) : ‖c u‖ = ‖c 1‖ := by
  obtain ⟨τ, e⟩ := h.aut u
  simpa using congrArg norm (e 1)

theorem exists_mem_band_le_of_setIntegral_le {Z : Flow} {f : Z → ℝ} {ξ e : ℝ} (l : ∫ z in unitBand Z ξ, f z ≤ e) (b : BddReal f) : ∃ z ∈ unitBand Z ξ, f z ≤ e := by
  obtain ⟨z, m, h⟩ := exists_le_setAverage (μ := volume) (s := unitBand Z ξ) (by simp) (by simp) b.integrable
  exact ⟨z, m, h.trans (by rwa [average_eq_integral])⟩

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z)

variable (D) in
def plain (ℓ t x : ℝ) (c : (ZMod (2 ^ n))ˣ → L.SubspaceFlag) : L.SubspaceFlag := average D (Marks.weights ℓ x) (exp (x - t)) fun ω => c (oddUnit n ω.1)

def spin (ℓ : ℝ) (c : (ZMod (2 ^ n))ˣ → L.SubspaceFlag) (ζ : Z) : L.SubspaceFlag := if Z.pos ζ ∈ Ico 0 ℓ then c (cyc n (T.galois ζ)) else 0

theorem marked_spin (ℓ) (c : (ZMod (2 ^ n))ˣ → L.SubspaceFlag) : SlidingFunctions.Marked (spin T ℓ c) := by
  let _ : MeasurableSpace (ZMod (2 ^ n))ˣ := ⊤
  have : Measurable fun ζ => cyc n (T.galois ζ) := measurable_to_countable fun ζ => by
    convert ((isOpen_ker_cyc n).preimage (f := fun x => T.galois (x * ζ⁻¹)) (by fun_prop)).measurableSet
    ext x
    simp [mul_inv_eq_one]
  refine ⟨.ite (measurableSet_Ico.preimage Z.measurable_pos) ((BddFlags.of_finite c).comp this) (.const _), ℓ, fun ζ h => ?_⟩
  have := (ite_ne_right_iff.1 h).1
  exact (abs_of_nonneg this.1).trans_le this.2.le

theorem fine_spin : ∀ᶠ n : ℕ in atTop, ∀ c : (ZMod (2 ^ n))ˣ → L.SubspaceFlag, Orbit c → ∀ ℓ ≤ 4, T.Fine (n ^ 3) (cyc n).ker (spin T ℓ c) := by
  have lim := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [lim.eventually_ge_atTop 10, (tendsto_log_atTop.comp lim).eventually_ge_atTop 4] with n big four c h ℓ le
  have cube : 10 * (n : ℝ) ^ 2 ≤ n ^ 3 := by nlinarith
  refine ⟨⟨(marked_spin T ℓ c).measurable, fun ζ => ?_, fun ζ => ?_, fun ζ => ?_, fun {ζ} k => ?_⟩, tame_ker (by push_cast; nlinarith), ?_⟩
  · unfold spin; split_ifs
    exacts [h.neutral _, (isLat_class _).zero]
  · simp [spin, apply_ite, h.mean_eq]
  · unfold spin; split_ifs
    exacts [mod_cast h.moment _, by rw [MomentLE, ← cost_differenceMean_zero _ (by fun_prop), IsYoung.cost_diffMean_self ⟨Even.convexOn_pow (by decide), by simp, fun _ => by positivity⟩]; simp]
  · have := (ite_ne_right_iff.1 k).1
    rw [abs_of_nonneg this.1, Nat.cast_pow, log_pow]
    push_cast
    linarith [this.2, show 4 ≤ log n from four]
  push_cast
  have η0 := exp_pos (-(n : ℝ) ^ 3)
  have small : 4 * exp (-(n : ℝ) ^ 3) * ‖c 1‖ ≤ exp (-√(n ^ 3)) := by
    have a : √(n ^ 3) ≤ n ^ 2 := sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have b : 4 * ‖c 1‖ ≤ exp (n ^ 3 - √(n ^ 3)) := by nlinarith [add_one_le_exp (n ^ 3 - √(n ^ 3)), h.sq_norm_le, sq_nonneg (‖c 1‖ - 2)]
    grw [mul_right_comm, b, ← exp_add]
    exact exp_le_exp.2 (by linarith)
  generalize exp (-(n : ℝ) ^ 3) = η at η0 small ⊢
  have m : MeasurableSet (Icc (-η) η ∪ Icc (ℓ - η) (ℓ + η)) := measurableSet_Icc.union measurableSet_Icc
  refine ⟨(Z.pos ⁻¹' (Icc (-η) η ∪ Icc (ℓ - η) (ℓ + η))).indicator fun _ => ‖c 1‖, ?_, ?_, fun ζ u hu k => ?_⟩
  · exact (integrableOn_const (Z.isCompact_preimage_pos (isCompact_Icc.union isCompact_Icc)).measure_ne_top).integrable_indicator
      (m.preimage Z.measurable_pos)
  · rw [integral_indicator_const _ (m.preimage Z.measurable_pos), Measure.real, Z.volume_preimage_pos m]
    refine (mul_le_mul_of_nonneg_right ((measureReal_union_le ..).trans ?_) (Flag.norm_nonneg _)).trans small
    rw [volume_real_Icc_of_le (by linarith), volume_real_Icc_of_le (by linarith)]
    linarith
  have k : cyc n (T.galois u) = 1 := k
  obtain ⟨a, b⟩ := abs_le.1 (show |Z.pos u| ≤ η from hu)
  simp only [spin, map_mul, k, mul_one, Z.pos_mul, indicator, mem_preimage, mem_union, mem_Icc, mem_Ico]
  split_ifs <;> first | simp [d2_comm 0, h.norm_eq (cyc n _)]; done | grind

variable [Averaging L]

theorem avg_spin (t) {z : Z} (far : 1 ≤ Z.pos z) :
    T.avg (spin T ℓ c) t z = plain D ℓ t (Z.pos z) fun u => c ((cyc n (T.galois z))⁻¹ * u) := by
  have iff (ω) : Z.pos (T.θ ω * z⁻¹) ∈ Ico 0 ℓ ↔ Z.pos z ≤ log ω.1 ∧ log ω.1 < Z.pos z + ℓ := by
    rw [T.pos_θ_mul_inv, mem_Ico, sub_nonneg, sub_lt_iff_lt_add']
  rw [T.avg_eq (marked_spin T ℓ c) t z (Marks.weights_nonneg ℓ (Z.pos z)) fun ω h => by
    rw [Marks.weights_apply, ite_eq_left ((iff ω).1 (ite_ne_right_iff.1 h).1)]]
  refine d2_eq_zero.1 (le_antisymm ((Loaded.d2_le ⟨Marks.weights_nonneg _ _, exp_pos _,
    (marked_spin T ℓ c).toBddFlags.comp (by fun_prop)⟩ ?_).trans_eq (integral_eq_zero_of_ae (ae_loads.2 fun p h => ?_))) (d2_nonneg ..))
  · let _ : MeasurableSpace (ZMod (2 ^ n))ˣ := ⊤
    exact (BddFlags.of_finite c).comp ((measurable_of_countable fun p : Nat.Primes => (cyc n (T.galois z))⁻¹ * oddUnit n p).comp measurable_fst)
  rw [Marks.weights_apply] at h
  have m := (ite_ne_right_iff.1 h.ne').1
  have ne : p.1 ≠ 2 := fun e => by have := m.1; rw [e] at this; push_cast at this; linarith [log_two_lt_d9]
  filter_upwards [T.isFrobenius p] with v f
  have : cyc n (T.galois (T.θ (p, v))) = oddUnit n p := Units.ext ((cyc_frob p.2 ne f).trans (val_oddUnit (p.2.odd_of_ne_two ne)).symm)
  rw [spin, ite_eq_left ((iff (p, v)).2 m)]
  simp [this, mul_comm]

variable [Motives.Averages L]

variable (D) in
omit [Averaging L] in
theorem Orbit.exists_aut (h : Orbit c) (u) :
    ∃ τ : Aut L, ∀ ℓ t x v, plain D ℓ t x (fun w => c (u * v * w)) = τ • plain D ℓ t x fun w => c (v * w) :=
  (h.aut u).imp fun τ e ℓ t x v => by
    simp only [plain, mul_assoc, e]
    exact average_aut ⟨Marks.weights_nonneg _ _, exp_pos _, .of_prime fun p => c (v * oddUnit n p)⟩ τ

variable (D) in
structure Obeys (ξ₀ F : ℝ) (c : (ZMod (2 ^ n))ˣ → L.SubspaceFlag) : Prop where
  norm : ∃ a, ∀ t, ∀ ξ ≥ ξ₀, ∃ x ∈ Ico ξ (ξ + 1), |‖plain D 4 t x c‖ ^ 2 - a| ≤ 1
  cross (t) : ∀ ξ ≥ ξ₀, ∀ p : Nat.Primes, p.1 ≠ 2 → ∃ x ∈ Ico ξ (ξ + 1), ∫ v, rampDist v (exp (ξ - t - F) * log p * D.ord p v)
    (plain D 1 t x fun u => c (oddUnit n p * u)) (plain D 1 t (x + log p) c) ∂placesOver D p ≤ 1

theorem eventually_obeys [V : SlidingFunctions.Values T] : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ c : (ZMod (2 ^ n))ˣ → L.SubspaceFlag, Orbit c →
    ∀ ξ₀ ≥ 9 * log n ^ 2, ∀ F ≥ C * log n, Obeys D ξ₀ F c := by
  obtain ⟨C, thin⟩ := V.thin 0
  obtain ⟨ε, tiny, norm⟩ := V.norm
  refine ⟨3 * C, ?_⟩
  filter_upwards [fine_spin T, (tendsto_pow_atTop (α := ℕ) three_ne_zero).eventually (thin.and (norm.and (tiny 0))), eventually_gt_atTop 0,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n fine ⟨thin, norm, tiny⟩ pos one c h ξ₀ hξ F hF
  have far {ξ} (l : ξ ≥ ξ₀) : ξ ≥ log (n ^ 3 : ℕ) ^ 2 := by push_cast; rw [log_pow]; push_cast; linarith
  have one {ξ z} (l : ξ ≥ ξ₀) (m : z ∈ unitBand Z ξ) : 1 ≤ Z.pos z := by linarith [m.1, one_le_pow₀ (n := 2) (show 1 ≤ log n from one)]
  have m := fun ℓ => marked_spin T ℓ c
  refine ⟨(norm _ _ (fine c h 4 le_rfl)).imp fun a k t ξ l => ?_, fun t ξ l p ne => ?_⟩
  · have := m 4
    obtain ⟨z, m, k⟩ := exists_mem_band_le_of_setIntegral_le (k t ξ (far l)) (by fun_prop)
    obtain ⟨τ, e⟩ := h.exists_aut D (cyc n (T.galois z))⁻¹
    have e := e 4 t (Z.pos z) 1
    simp only [mul_one, one_mul] at e
    rw [avg_spin T t (one l m), e] at k
    exact ⟨_, m, by simpa using k.trans (le_of_abs_le tiny)⟩
  have := m 1
  obtain ⟨z, m, k⟩ := exists_mem_band_le_of_setIntegral_le (thin _ _ (fine c h 1 (by norm_num)) t ξ (far l) p (inertia_le_ker p.2 ne) 1) (by fun_prop)
  obtain ⟨τ, e⟩ := h.exists_aut D (cyc n (T.galois z) * oddUnit n p)⁻¹
  rw [pow_zero, inv_one] at k
  refine ⟨_, m, le_trans (integral_mono_of_nonneg (.of_forall fun _ => rampDist_nonneg ..) (BddReal.integrable (by fun_prop)) ?_) k⟩
  filter_upwards [T.isFrobenius p, ae_ord_pos D p] with v f o
  have q : cyc n (T.galois (T.θ (p, v))) = oddUnit n p := Units.ext ((cyc_frob p.2 ne f).trans (val_oddUnit (p.2.odd_of_ne_two ne)).symm)
  have lp := Integers.log_prime_pos p
  have e₁ := e 1 t (Z.pos z + log p) 1
  have e₂ := e 1 t (Z.pos z) (oddUnit n p)
  simp only [mul_one, one_mul] at e₁
  rw [mul_inv, inv_mul_cancel_right] at e₂
  rw [pow_one, avg_spin T t (one l m), avg_spin T t (by rw [Z.pos_mul, T.pos_θ]; linarith [one l m]), Z.pos_mul, T.pos_θ, map_mul, map_mul, q,
    e₁, e₂, rampDist_aut]
  refine rampDist_mono _ _ _ (by positivity) (mul_le_mul_of_nonneg_right ?_ o.le)
  rw [mul_right_comm, ← exp_log (x := (((n ^ 3 : ℕ) : ℝ) ^ C)⁻¹) (by positivity), ← exp_add]
  gcongr
  simp only [log_inv, log_pow, Nat.cast_pow]
  push_cast at hF ⊢
  linarith [m.1]

end FiniteCoverTheory.DivisibilityMarkings.Fan
