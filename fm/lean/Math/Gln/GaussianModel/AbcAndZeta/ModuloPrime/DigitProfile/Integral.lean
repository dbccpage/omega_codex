import Gln.ForMathlib.Compatibility02.Zeta
import Gln.ForMathlib.CatZeroCone.FiniteSum
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.DigitProfile.SupportsAndCounts
later_mathlib

open MeasureTheory Set NNReal

noncomputable section

namespace ModP

def logMeasure : Measure (ℕ × ℝ) := .prod .count Real.mulHaar

def logInner (a b : DigitProfile) : ℝ := ∫ x, (a x.1 x.2 * b x.1 x.2 : ℝ) ∂logMeasure

def logMass (a : DigitProfile) : ℝ := ∫ x, (a x.1 x.2 : ℝ) ∂logMeasure

def lebesgueWeight (a : DigitProfile) : ℝ := ∫ x, (a x.1 x.2 * |x.2| : ℝ) ∂logMeasure

theorem integral_logMeasure_eq_integral_sum_range {f : ℕ × ℝ → ℝ} (hf : Integrable f logMeasure)
    {n : ℕ} (depth : ∀ i ≥ n, ∀ μ, f (i, μ) = 0) :
    ∫ x, f x ∂logMeasure = ∫ μ in Ioi (0 : ℝ), (∑ i ∈ Finset.range n, f (i, μ)) / μ := by
  have digits (μ) : ∫ i, f (i, μ) ∂.count = ∑ i ∈ Finset.range n, f (i, μ) := by
    have zero : ∀ i ∉ Finset.range n, f (i, μ) = 0 := by simp +contextual [depth]
    rw [integral_countable (integrable_count_iff.2 (summable_of_ne_finset_zero zero).norm)]
    simpa using tsum_eq_sum zero
  simp only [logMeasure, integral_prod_symm _ hf, digits, Real.integral_mulHaar]

theorem logMeasure_lt_top (n : ℕ) {lo : ℝ} (pos : 0 < lo) (hi : ℝ) :
    logMeasure (Iio n ×ˢ Ioc lo hi) < ⊤ := by
  rw [logMeasure, Measure.prod_prod]
  exact ENNReal.mul_lt_top (GeneralLemmas.measure_lt_top_of_finite (finite_Iio n))
    (Real.mulHaar_Ioc_lt_top pos hi)

namespace DigitProfile

variable {a b : DigitProfile} {n j : ℕ} {lo hi : ℝ}

@[fun_prop] theorem measurable_uncurry (a : DigitProfile) : Measurable fun x : ℕ × ℝ => a x.1 x.2 :=
  measurable_from_prod_countable_right fun i => (a i).measurable

theorem IsCompactlySupported.integrable (ha : a.IsCompactlySupported) :
    Integrable (fun x => (a x.1 x.2 : ℝ)) logMeasure := by
  obtain ⟨n, lo, pos, hi, inside⟩ := ha
  obtain ⟨C, le⟩ := (a 0).exists_upper_bound
  have bounded : IntegrableOn (fun x : ℕ × ℝ => (a x.1 x.2 : ℝ)) (Iio n ×ˢ Ioc lo hi) logMeasure :=
    .of_bound (logMeasure_lt_top n pos hi) (by fun_prop) C (.of_forall fun x => by
      simpa using (a.antitone x.1.zero_le x.2).trans (le x.2))
  exact bounded.integrable_of_forall_notMem_eq_zero fun _ off => by_contra fun ne => off
    (inside (mod_cast ne))

theorem IsCompactlySupported.integrable_mul (ha : a.IsCompactlySupported) (b : DigitProfile) :
    Integrable (fun x => (a x.1 x.2 * b x.1 x.2 : ℝ)) logMeasure :=
  let ⟨C, le⟩ := (b 0).exists_upper_bound
  ha.integrable.mul_bdd (c := C) (by fun_prop) (.of_forall fun x => by
    simpa using (b.antitone x.1.zero_le x.2).trans (le x.2))

theorem IsSupportedIn.mul_abs_le (h : a.IsSupportedIn n lo hi) (pos : 0 < lo) (x : ℕ × ℝ) :
    (a x.1 x.2 * |x.2| : ℝ) ≤ a x.1 x.2 * hi := by
  by_cases zero : a x.1 x.2 = 0
  · simp [zero]
  · grw [abs_of_pos (pos.trans (h zero).2.1), (h zero).2.2]

theorem IsCompactlySupported.integrable_mul_abs (ha : a.IsCompactlySupported) :
    Integrable (fun x => (a x.1 x.2 * |x.2| : ℝ)) logMeasure :=
  let ⟨_, _, pos, hi, inside⟩ := id ha
  (ha.integrable.mul_const hi).mono' (by fun_prop)
    (.of_forall fun x => by simpa using inside.mul_abs_le pos x)

theorem logInner_comm (a b : DigitProfile) : logInner a b = logInner b a := by
  simp only [logInner, mul_comm]

theorem logInner_smul_right (a b : DigitProfile) (c : ℝ≥0) :
    logInner a (c • b) = c * logInner a b := by
  simp [logInner, ← integral_const_mul, mul_left_comm]

theorem IsSupportedIn.logInner_eq (h : a.IsSupportedIn n lo hi) (pos : 0 < lo) (b : DigitProfile) :
    logInner a b = ∫ μ in Ioi (0 : ℝ), (∑ j ∈ Finset.range n, (a j μ * b j μ : ℝ)) / μ :=
  integral_logMeasure_eq_integral_sum_range ((h.isCompactlySupported pos).integrable_mul b)
    (by simp +contextual [h.apply_eq_zero_of_le])

theorem IsCompactlySupported.logInner_le_logInner (ha : a.IsCompactlySupported)
    {a' b' : DigitProfile}
    (le : ∀ j μ, a' j μ * b' j μ ≤ a j μ * b j μ) : logInner a' b' ≤ logInner a b :=
  integral_mono_of_nonneg (.of_forall fun _ => by positivity) (ha.integrable_mul b)
    (.of_forall fun x => le x.1 x.2)

theorem IsSupportedIn.logInner_eq_sum (h : a.IsSupportedIn n lo hi) (pos : 0 < lo)
    (b : DigitProfile) :
    logInner a b = ∑ i ∈ .range n, ∫ μ in Ioc lo hi, (a i μ * b i μ : ℝ) ∂ Real.mulHaar := by
  have zero (μ) (off : μ ∉ Ioc lo hi) (i) : a i μ = 0 := by_contra fun ne => off (h ne).2
  have := Fact.mk (Real.mulHaar_Ioc_lt_top pos hi)
  rw [← integral_finsetSum _ fun i _ => (a i).integrable_mul _ _, h.logInner_eq pos,
    ← Real.integral_mulHaar,
    setIntegral_eq_integral_of_forall_compl_eq_zero (by simp +contextual [zero, -mem_Ioc])]

theorem logInner_eq_logMass_of_eq_one_on_support (h : ∀ j μ, a j μ ≠ 0 → b j μ = 1) :
    logInner a b = logMass a := by
  have mul_eq (j : ℕ) (μ : ℝ) : (a j μ * b j μ : ℝ) = a j μ := by
    by_cases zero : a j μ = 0 <;> simp [zero, h j μ]
  simp only [logInner, logMass, mul_eq]

section Stack

variable {q : ℝ} {r : ℕ} {f : ℝ → ℕ}

theorem _root_.IsIndicatorSum.integral_mulHaar (h : IsIndicatorSum q r f) (hq : 1 ≤ q) :
    Integrable (fun μ => (f μ : ℝ)) Real.mulHaar ∧
      ∫ μ, (f μ : ℝ) ∂ Real.mulHaar = r * Real.log q := by
  induction h with
  | zero => simp
  | @succ r f t _ pos ih =>
    let g := (Ioc t (q * t)).indicator (1 : ℝ → ℝ)
    have split (μ) : (f + (Ioc t (q * t)).indicator 1 : ℝ → ℕ) μ = f μ + g μ := by
      simp [g, Set.indicator_apply]
    have integrable : Integrable g Real.mulHaar :=
      (integrableOn_const (Real.mulHaar_Ioc_lt_top pos _).ne).integrable_indicator measurableSet_Ioc
    have integral : ∫ μ, g μ ∂ Real.mulHaar = Real.log q := by
      simp [g, Real.mulHaar_real_Ioc pos (le_mul_of_one_le_left pos.le hq), pos.ne']
    simp only [split, integral_add ih.1 integrable, ih.2, integral, Nat.cast_succ, add_one_mul]
    exact ⟨ih.1.add integrable, trivial⟩

theorem _root_.IsIndicatorSum.logMass_ofCount_eq_mul_log (h : IsIndicatorSum q r f) (hq : 1 ≤ q) :
    logMass (ofCount f h.measurable) = r * Real.log q := by
  rw [logMass, integral_logMeasure_eq_integral_sum_range
    h.isCompactlySupported_ofCount.integrable fun _ le μ => by
    simpa [ofCount_apply] using (h.apply_le μ).trans le,
    ← (h.integral_mulHaar hq).2, Real.integral_mulHaar]
  simp [ofCount_apply, apply_ite NNReal.toReal, Finset.range_eq_Ico, h.apply_le,
    -Nat.Ico_zero_eq_range]

theorem _root_.IsIndicatorSum.logInner_ofCount {p : ℕ} (h : IsIndicatorSum p r f) (hp : p.Prime) :
    logInner (ofCount f h.measurable) (ofCount f h.measurable) = r * Real.log p :=
  (logInner_eq_logMass_of_eq_one_on_support
    (by grind [ofCount_apply])).trans (h.logMass_ofCount_eq_mul_log (mod_cast hp.one_le))

end Stack

theorem logMass_window (hlo : 0 < lo) (hhi : lo ≤ hi) :
    logMass (window j lo hi) = j * Real.log (hi / lo) := by
  have stack : IsIndicatorSum (hi / lo) j (j • (Ioc lo hi).indicator 1) := by
    simpa [hlo.ne'] using (IsIndicatorSum.zero.succ (q := hi / lo) hlo).nsmul j
  exact window_eq_ofCount ▸ stack.logMass_ofCount_eq_mul_log ((one_le_div hlo).2 hhi)

theorem logInner_eq_lebesgueWeight (h : ∀ j μ, a j μ ≠ 0 → (b j μ : ℝ) = μ) :
    logInner a b = lebesgueWeight a := by
  have mul_eq (j : ℕ) (μ : ℝ) : (a j μ * b j μ : ℝ) = a j μ * |μ| := by
    by_cases zero : a j μ = 0
    · simp [zero]
    · rw [abs_of_nonneg ((b j μ).2.trans_eq (h j μ zero)), h j μ zero]
  simp only [logInner, lebesgueWeight, mul_eq]

theorem IsSupportedIn.ramp_eq_self_of_ne_zero (h : a.IsSupportedIn n lo hi) (pos : 0 < lo) (j μ) (ne : a j μ ≠ 0) :
    (Profile.ramp hi.toNNReal μ : ℝ) = μ := by
  obtain ⟨-, lt, le⟩ := h ne
  simp [Profile.ramp, le, (pos.trans lt).le]

theorem lebesgueWeight_ofCount {f : ℝ → ℕ} {hf : Measurable f}
    (h : (ofCount f hf).IsCompactlySupported) :
    lebesgueWeight (ofCount f hf) = ∫ μ in Ioi (0 : ℝ), (f μ : ℝ) := by
  obtain ⟨n, _, -, _, inside⟩ := id h
  have le (μ) : f μ ≤ n := by simpa [ofCount_apply] using inside.apply_eq_zero_of_le le_rfl μ
  rw [lebesgueWeight, integral_logMeasure_eq_integral_sum_range h.integrable_mul_abs (n := n)
    (by simp +contextual [inside.apply_eq_zero_of_le])]
  refine setIntegral_congr_fun measurableSet_Ioi fun μ (pos : 0 < μ) => ?_
  have count : ∑ i ∈ Finset.range n, (ofCount f hf i μ : ℝ) = f μ := by
    simp [ofCount_apply, apply_ite NNReal.toReal, Finset.range_eq_Ico, le, -Nat.Ico_zero_eq_range]
  calc (∑ i ∈ Finset.range n, (ofCount f hf i μ * |μ| : ℝ)) / μ
    _ = f μ * μ / μ := by rw [← Finset.sum_mul, count, abs_of_pos pos]
    _ = f μ := mul_div_cancel_right₀ _ pos.ne'

end DigitProfile

end ModP

namespace FiltrationCone

open ModP DigitProfile

variable {κ : Type} [Fintype κ] {a b v : κ → DigitProfile}

def profileInner (a b : κ → DigitProfile) : ℝ := ∑ k, logInner (a k) (b k)

def profileMass (a : κ → DigitProfile) : ℝ := ∑ k, logMass (a k)

theorem profileInner_comm (a b : κ → DigitProfile) : profileInner a b = profileInner b a :=
  Finset.sum_congr rfl fun k _ => logInner_comm (a k) (b k)

theorem profileInner_nonneg (a b : κ → DigitProfile) : 0 ≤ profileInner a b := by
  unfold profileInner logInner
  positivity

theorem profileInner_add_right (ha : ∀ k, (a k).IsCompactlySupported) :
    profileInner a (b + v) = profileInner a b + profileInner a v := by
  simp [profileInner, logInner, mul_add, integral_add, (ha _).integrable_mul,
    Finset.sum_add_distrib]

theorem profileInner_add_left (h : ∀ k, ((a + b) k).IsCompactlySupported) :
    profileInner (a + b) v = profileInner a v + profileInner b v := by
  have integrable {c k} (le : c ≤ (a + b) k) := ((h k).of_le le).integrable_mul (v k)
  simp [profileInner, logInner, add_mul, integral_add, integrable, Finset.sum_add_distrib]

theorem profileInner_add_add (h : ∀ k, ((a + b) k).IsCompactlySupported) :
    profileInner (a + b) (a + b) = profileInner a a + profileInner b b + 2 * profileInner a b := by
  simp only [profileInner_add_left h, profileInner_comm _ (a + b), profileInner_comm b a]
  ring

theorem profileInner_sum_right {ι : Type*} {S : Finset ι} {b : ι → κ → DigitProfile}
    (ha : ∀ k, (a k).IsCompactlySupported) :
    profileInner a (∑ i ∈ S, b i) = ∑ i ∈ S, profileInner a (b i) :=
  map_sum (AddMonoidHom.mk' (profileInner a) fun _ _ => profileInner_add_right ha) b S

theorem profileInner_sum_left {ι : Type*} {S : Finset ι} {a : ι → κ → DigitProfile}
    (ha : ∀ i k, (a i k).IsCompactlySupported) :
    profileInner (∑ i ∈ S, a i) b = ∑ i ∈ S, profileInner (a i) b := by
  simp [profileInner, logInner, sum_apply, Finset.sum_mul,
    integral_finsetSum _ fun i _ => (ha i _).integrable_mul _,
    Finset.sum_comm (s := S)]

theorem profileInner_smul_right {c : ℝ≥0} : profileInner a (c • b) = c * profileInner a b := by
  simp [profileInner, logInner_smul_right, Finset.mul_sum]

theorem profileInner_one_right : profileInner a 1 = profileMass a := by
  simp [profileInner, profileMass, logInner, logMass]

theorem profileInner_mono {a' : κ → DigitProfile} (ha : ∀ k, (a k).IsCompactlySupported)
    (le : a' ≤ a) (le' : b ≤ v) : profileInner a' b ≤ profileInner a v :=
  Finset.sum_le_sum fun k _ =>
    (ha k).logInner_le_logInner fun j μ => mul_le_mul' (le k j μ) (le' k j μ)

theorem profileInner_sub_le_sub {c : κ → DigitProfile} (ha : ∀ k, (a k).IsCompactlySupported)
    (hc : c ≤ a) (le : ∀ k j μ, a k j μ ≠ c k j μ → b k j μ ≤ v k j μ) :
    profileInner a b - profileInner c b ≤ profileInner a v - profileInner c v := by
  have pointwise (k j μ) : (a k j μ * b k j μ - c k j μ * b k j μ : ℝ) ≤
      a k j μ * v k j μ - c k j μ * v k j μ := by
    obtain same | ne := eq_or_ne (a k j μ) (c k j μ)
    · simp [same]
    · grw [← sub_mul, ← sub_mul, le k j μ ne]
      exact sub_nonneg.2 (hc k j μ)
  have upper (k) := (ha k).integrable_mul
  have lower (k) := ((ha k).of_le (hc k)).integrable_mul
  simp only [profileInner, logInner, ← Finset.sum_sub_distrib,
    ← integral_sub (upper ..) (lower ..)]
  exact Finset.sum_le_sum fun k _ =>
    integral_mono ((upper ..).sub (lower ..))
      ((upper ..).sub (lower ..)) fun x => pointwise k x.1 x.2

theorem profileInner_le_profileInner_of_le_on_support (ha : ∀ k, (a k).IsCompactlySupported)
    (le : ∀ k j μ, a k j μ ≠ 0 → b k j μ ≤ v k j μ) :
    profileInner a b ≤ profileInner a v := by
  simpa [profileInner, logInner] using profileInner_sub_le_sub ha zero_le le

theorem profileInner_add_profileInner_le {a' b' : κ → DigitProfile}
    (ha : ∀ k, (a k).IsCompactlySupported) (le : b ≤ a) (le' : b' ≤ a') :
    profileInner a b' + profileInner b a' ≤ profileInner a a' + profileInner b b' := by
  linarith [profileInner_sub_le_sub ha le fun k j μ _ => le' k j μ]

open Filter Topology in
theorem tendsto_profileInner {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {a' b' : ι → κ → DigitProfile} {c : κ → DigitProfile} (hc : ∀ k, (c k).IsCompactlySupported)
    (le : ∀ n, a' n ≤ c) (le' : ∀ n, b' n ≤ v)
    (lim : ∀ᵐ μ, ∀ k i, Tendsto (a' · k i μ) l (𝓝 (a k i μ)))
    (lim' : ∀ᵐ μ, ∀ k i, Tendsto (b' · k i μ) l (𝓝 (b k i μ))) :
    Tendsto (fun n => profileInner (a' n) (b' n)) l (𝓝 (profileInner a b)) := by
  refine tendsto_finsetSum _ fun k _ => tendsto_integral_filter_of_dominated_convergence _
    (.of_forall (by fun_prop)) (.of_forall fun n => .of_forall fun x => ?dominated)
    ((hc k).integrable_mul (v k)) ?limit
  case dominated => simpa using mod_cast mul_le_mul' (le n k ..) (le' n k ..)
  have null {p : ℝ → Prop} (h : ∀ᵐ μ, p μ) : ∀ᵐ x ∂logMeasure, p x.2 :=
    Measure.quasiMeasurePreserving_snd.ae (Real.mulHaar_absolutelyContinuous.ae_le h)
  filter_upwards [null lim, null lim'] with x left right
  exact_mod_cast (left k _).mul (right k _)

theorem profileInner_eq_profileMass (h : ∀ k j μ, a k j μ ≠ 0 → b k j μ = 1) :
    profileInner a b = profileMass a :=
  Finset.sum_congr rfl fun k _ => logInner_eq_logMass_of_eq_one_on_support (h k)

theorem IsIndicator.profileInner_self (hv : IsIndicator v) : profileInner v v = profileMass v :=
  profileInner_eq_profileMass fun k j μ => (hv k j μ).resolve_left

theorem profileInner_window {n : κ → ℕ} {lo hi : ℝ}
    (inside : ∀ k, (a k).IsSupportedIn (n k) lo hi) :
    profileInner a (fun k => window (n k) lo hi) = profileMass a :=
  profileInner_eq_profileMass fun k _ _ ne => (window_apply ..).trans (if_pos (inside k ne))

end FiltrationCone
