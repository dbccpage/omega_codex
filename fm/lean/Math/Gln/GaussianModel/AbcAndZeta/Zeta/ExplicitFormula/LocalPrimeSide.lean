import Gln.ForMathlib.LFunction.WeilForm
import Gln.ForMathlib.Compatibility.MemLp
import Gln.GaussianModel.AbcAndZeta.Lift.FullNorm.Rules
later_mathlib

open Function Set MeasureTheory Topology ModP DigitProfile Profile ExplicitFormula
open scoped NNReal

noncomputable section

structure IsBoundedCount (f : ℝ → ℕ) (n : ℕ) (t : ℝ) : Prop where
  measurable : Measurable f
  le : ∀ μ, f μ ≤ n
  support_subset : support f ⊆ Ioc 1 t

namespace FiltrationCone

variable {κ : Type} [Fintype κ] {f : κ → ℝ → ℕ}

def Frobenius.localPrimeSide {p : ℕ} (φ : Frobenius κ p) (w : ℕ) (f : κ → ℝ → ℕ) : ℝ :=
  ∑ i ∈ Finset.range w, correlation (f · ·) (φ.c ^ (i + 1)) (p ^ (i + 1))

variable {t : ℝ≥0} {n : ℕ} (count : ∀ k, IsBoundedCount (f k) n t)

abbrev countProfile (k : κ) : DigitProfile := ofCount (f k) (count k).measurable

omit [Fintype κ] in
theorem isSupportedIn_countProfile (k : κ) : (countProfile count k).IsSupportedIn n 1 t :=
  isSupportedIn_ofCount _ (count k).le (count k).support_subset

omit [Fintype κ] in
theorem isCompactlySupported_countProfile (k : κ) : (countProfile count k).IsCompactlySupported :=
  (isSupportedIn_countProfile count k).isCompactlySupported one_pos

def digitStaircase (r : ℕ) (k : κ) : DigitProfile where
  val j := ((r - j : ℕ) : ℝ≥0) • ramp t * countProfile count k j
  property _ _ le μ :=
    mul_le_mul' (mul_le_mul_left (by gcongr) _) ((countProfile count k).antitone le μ)

omit [Fintype κ] in
theorem digitStaircase_le (r) : digitStaircase count r ≤ (r * t) • countProfile count := fun _ j _ =>
  mul_le_mul_left (mul_le_mul' (Nat.cast_le.2 (r.sub_le j)) (min_le_right ..)) _

omit [Fintype κ] in
theorem digitStaircase_apply (r k j μ) :
    digitStaircase count r k j μ = if j < f k μ then (r - j : ℕ) * ramp t μ else 0 := by
  show (r - j : ℕ) * ramp t μ * countProfile count k j μ = _
  simp [ofCount_apply, -Nat.cast_tsub]

omit [Fintype κ] in
theorem hasWindowModulus_of_le_smul_countProfile {p w : ℕ} {a} {c : ℝ≥0} (hp : p.Prime)
    (hw : (t : ℝ) ≤ p ^ (w + 1))
    (le : a ≤ c • countProfile count) : HasWindowModulus p (p ^ (n * (w + 1))) a :=
  ((hasWindowModulus_of_isSupportedIn hp one_pos
    (by simpa) (isSupportedIn_countProfile count)).smul c).of_le le

def dilateWeight (e : Equiv.Perm κ) (m : ℝ) (k : κ) : DigitProfile :=
  have := (count · |>.measurable)
  onAllDigits (.ofLE (fun μ => f (e.symm k) (m * μ) * ramp t μ) (by fun_prop) (ramp t) n
    fun μ => by grw [(count _).le])

theorem profileInner_dilateWeight (e m) :
    profileInner (countProfile count) (dilateWeight count e m) = correlation (f · ·) e m := by
  have sum_eq (k μ) (pos : 0 < μ) : ∑ j ∈ .range n,
    (countProfile count (e k) j μ * dilateWeight count e m (e k) j μ : ℝ) =
      f k (m * μ) * f (e k) μ * μ := by
    calc _ = ∑ j ∈ .range n, if j < f (e k) μ then f k (m * μ) * μ else 0 := Finset.sum_congr rfl fun j _ => by
          have le (lt : j < f (e k) μ) : μ ≤ t := ((count _).support_subset lt.ne_zero).2
          split_ifs with lt <;> simp [dilateWeight, ramp, ofCount_apply, lt, le, pos.le]
      _ = _ := by
          simp [← Finset.sum_filter, Finset.range_eq_Ico, (count _).le, mul_left_comm, mul_assoc,
            -Nat.Ico_zero_eq_range]
  refine (Fintype.sum_equiv e _ _ fun k => ?_).symm
  rw [(isSupportedIn_countProfile count _).logInner_eq one_pos]
  exact setIntegral_congr_fun measurableSet_Ioi fun μ pos => eq_div_of_mul_eq pos.out.ne'
    (sum_eq k μ pos).symm

def Frobenius.preimageCountProfile {p : ℕ} (φ : Frobenius κ p) (w : ℕ) : κ → DigitProfile :=
  ∑ i ∈ Finset.range w, dilateWeight count (φ.c ^ (i + 1)) (p ^ (i + 1))

namespace Frobenius

variable {p : ℕ} (φ : Frobenius κ p) (w : ℕ) (k : κ) (μ : ℝ)
omit [Fintype κ]

variable (f) in
def valuesAbove (i : Fin (w + 1)) : ℕ := f ((φ.c ^ i.1).symm k) (p ^ i.1 * μ)

theorem valuesAbove_zero : φ.valuesAbove f w k μ 0 = f k μ := by
  simp [valuesAbove, Equiv.Perm.one_def]

include count in
theorem measurable_valuesAbove : Measurable (φ.valuesAbove f w k) :=
  CompatibilityTheory.measurable_pi_lambda _ fun _ => (count _).measurable.comp (measurable_const_mul _)

theorem preimageCountProfile_apply (j) :
    φ.preimageCountProfile count w k j μ = (∑ i : Fin w, φ.valuesAbove f w k μ i.succ : ℕ) *
      ramp t μ := by
  simp [preimageCountProfile, dilateWeight, valuesAbove, DigitProfile.sum_apply, Finset.sum_range,
    Finset.sum_mul]

end Frobenius

theorem profileInner_digitStaircase (r) :
    profileInner (countProfile count) (digitStaircase count r) = profileMass (digitStaircase count r) :=
  (profileInner_comm ..).trans <| Finset.sum_congr rfl fun k _ =>
    logInner_eq_logMass_of_eq_one_on_support
      (by simp +contextual [digitStaircase_apply, ofCount_apply])

theorem sqrt_profileInner_digitStaircase_le {r w : ℕ} (hw : (t : ℝ) ≤ 2 ^ w) (hr : n * w ≤ r) :
    √(profileInner (digitStaircase count r) (digitStaircase count r)) ≤
      r * t * √(Fintype.card κ * r) := by
  set σ := digitStaircase count r
  let box : κ → DigitProfile := fun _ => .window n 1 ((2 : ℕ) ^ w * 1)
  have count_le : countProfile count ≤ (1 : ℝ≥0) • box :=
    le_smul_window (isSupportedIn_countProfile count · |>.mono le_rfl le_rfl (by simpa))
      (IsIndicator.le_one (by grind [IsIndicator, ofCount_apply]))
  have σ_le : σ ≤ (r * t) • box := (digitStaircase_le count r).trans (by grw [count_le, one_smul])
  have sq_le : profileInner σ σ ≤
      (r * t : ℝ≥0) ^ 2 * (Fintype.card κ * Real.log (2 ^ (n * w) : ℕ)) :=
    (isWindowSum_window Nat.prime_two one_pos n w).profileInner_self_le σ_le
  have log_le : Real.log (2 ^ (n * w) : ℕ) ≤ r := by
    grw [Nat.cast_pow, Real.log_pow, hr, Real.log_le_sub_one_of_pos (by simp)]
    norm_num
  calc √(profileInner σ σ) ≤ √((r * t : ℝ≥0) ^ 2 * (Fintype.card κ * r)) := by grw [sq_le, log_le]
    _ = r * t * √(Fintype.card κ * r) := by
        simp [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq, mul_nonneg]

variable {ι : Type} [Fintype ι] {a : ι → κ → DigitProfile} (sum_eq : ∑ i, a i = countProfile count)
include sum_eq

theorem sum_profileInner_eq (e) :
    ∑ i, profileInner (a i) e = profileInner (countProfile count) e := by
  rw [← sum_eq, profileInner_sum_left fun i k => (isCompactlySupported_countProfile count k).of_le
    ((Finset.single_le_sum (by simp) (Finset.mem_univ i)).trans_eq sum_eq k)]

omit [Fintype κ] in
theorem apply_eq_ite_of_sum_eq (i k j μ) : a i k j μ = if j < f k μ then a i k 0 μ else 0 := by
  have total (j) : ∑ i, a i k j μ = if j < f k μ then 1 else 0 := by
    simpa [DigitProfile.sum_apply, ofCount_apply] using congr($sum_eq k j μ)
  split_ifs with lt
  · exact (Finset.sum_eq_sum_iff_of_le fun i _ => (a i k).antitone j.zero_le μ).1
      (by simp [total, lt, lt.pos]) i (Finset.mem_univ i)
  · exact Finset.sum_eq_zero_iff.1 ((total j).trans (if_neg lt)) i (Finset.mem_univ i)

end FiltrationCone
