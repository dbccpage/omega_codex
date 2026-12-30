import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.FourthMomentBound

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

def nr (p : ℝ) (f : Ω → ℂ) : ℝ := (∫ g, ‖f g‖ ^ p ∂μ) ^ (1 / p)

def Good (f : Ω → ℂ) : Prop := Measurable f ∧ ∃ M, ∀ g, ‖f g‖ ≤ M

lemma int_nonneg (f : Ω → ℂ) (p : ℝ) : 0 ≤ ∫ g, ‖f g‖ ^ p ∂μ :=
  integral_nonneg fun g => Real.rpow_nonneg (norm_nonneg _) _

lemma nr_nonneg (p : ℝ) (f : Ω → ℂ) : 0 ≤ nr μ p f := Real.rpow_nonneg (int_nonneg μ f p) _

variable [IsProbabilityMeasure μ]

lemma memLp_rpow {f : Ω → ℂ} (hf : Good f) {s : ℝ} (hs : 0 ≤ s) (q : ENNReal) :
    MemLp (fun g => ‖f g‖ ^ s) q μ := by
  obtain ⟨hm, M, hM⟩ := hf
  refine MemLp.of_bound ((hm.norm.pow_const s).aestronglyMeasurable) (max M 0 ^ s)
    (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) ((hM g).trans (le_max_left _ _)) hs

lemma nr_mono {f : Ω → ℂ} (hf : Good f) {p r : ℝ} (hp : 0 < p) (hpr : p ≤ r) : nr μ p f ≤ nr μ r f := by
  rcases hpr.lt_or_eq with hlt | heq
  · have ha : 1 < r / p := (one_lt_div hp).2 hlt
    have hab := Real.HolderConjugate.conjExponent ha
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hab
      (Filter.Eventually.of_forall fun g => Real.rpow_nonneg (norm_nonneg (f g)) p)
      (Filter.Eventually.of_forall fun _ => zero_le_one)
      (memLp_rpow μ hf hp.le _) (memLp_const (1 : ℝ))
    have e1 : ∀ g, (‖f g‖ ^ p) ^ (r / p) = ‖f g‖ ^ r := fun g => by
      rw [← Real.rpow_mul (norm_nonneg _)]; congr 1; field_simp
    simp only [mul_one, Real.one_rpow, integral_const, probReal_univ, smul_eq_mul, e1] at h
    have h' : ∫ g, ‖f g‖ ^ p ∂μ ≤ (∫ g, ‖f g‖ ^ r ∂μ) ^ (1 / (r / p)) := by
      simpa using h
    unfold nr
    calc (∫ g, ‖f g‖ ^ p ∂μ) ^ (1 / p) ≤ ((∫ g, ‖f g‖ ^ r ∂μ) ^ (1 / (r / p))) ^ (1 / p) :=
          Real.rpow_le_rpow (int_nonneg μ f p) h' (by positivity)
      _ = (∫ g, ‖f g‖ ^ r ∂μ) ^ (1 / r) := by
          rw [← Real.rpow_mul (int_nonneg μ f r)]; congr 1; field_simp
  · rw [heq]

lemma nr_interp {f : Ω → ℂ} (hf : Good f) : nr μ 2 f ^ 3 ≤ nr μ 1 f * nr μ 4 f ^ 2 := by
  have hab : (3 / 2 : ℝ).HolderConjugate 3 :=
    (Real.holderConjugate_iff_eq_conjExponent (by norm_num)).2 (by norm_num)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hab
    (Filter.Eventually.of_forall fun g => Real.rpow_nonneg (norm_nonneg (f g)) (2 / 3))
    (Filter.Eventually.of_forall fun g => Real.rpow_nonneg (norm_nonneg (f g)) (4 / 3))
    (memLp_rpow μ hf (by norm_num) _) (memLp_rpow μ hf (by norm_num) _)
  have e0 : ∀ g, ‖f g‖ ^ (2 / 3 : ℝ) * ‖f g‖ ^ (4 / 3 : ℝ) = ‖f g‖ ^ (2 : ℝ) := fun g => by
    rw [← Real.rpow_add' (norm_nonneg _) (by norm_num)]; norm_num
  have e1 : ∀ g, (‖f g‖ ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = ‖f g‖ ^ (1 : ℝ) := fun g => by
    rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
  have e2 : ∀ g, (‖f g‖ ^ (4 / 3 : ℝ)) ^ (3 : ℝ) = ‖f g‖ ^ (4 : ℝ) := fun g => by
    rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
  simp only [e0, e1, e2] at h
  set I1 := ∫ g, ‖f g‖ ^ (1 : ℝ) ∂μ
  set I2 := ∫ g, ‖f g‖ ^ (2 : ℝ) ∂μ
  set I4 := ∫ g, ‖f g‖ ^ (4 : ℝ) ∂μ
  have h1 : 0 ≤ I1 := int_nonneg μ f 1
  have h2 : 0 ≤ I2 := int_nonneg μ f 2
  have h4 : 0 ≤ I4 := int_nonneg μ f 4
  unfold nr
  change (I2 ^ (1 / 2 : ℝ)) ^ 3 ≤ I1 ^ (1 / 1 : ℝ) * (I4 ^ (1 / 4 : ℝ)) ^ 2
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h2, ← Real.rpow_mul h4]
  norm_num
  calc I2 ^ (3 / 2 : ℝ) ≤ (I1 ^ (1 / (3 / 2) : ℝ) * I4 ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow h2 h (by norm_num)
    _ = I1 * I4 ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h4 _), ← Real.rpow_mul h1,
          ← Real.rpow_mul h4]
        norm_num

lemma nr_pow (f : Ω → ℂ) {q : ℝ} (hq : 0 < q) {m : ℕ} (hm : 1 ≤ m) :
    nr μ q (f ^ m) = nr μ (q * m) f ^ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : ∀ g, ‖(f ^ m) g‖ ^ q = ‖f g‖ ^ (q * m) := fun g => by
    rw [Pi.pow_apply, norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_comm]
  unfold nr
  simp only [e]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (int_nonneg μ f _)]
  congr 1
  field_simp

lemma nr_step (F : ℝ → Set (Ω → ℂ)) (hpow : ∀ l, 1 ≤ l → ∀ f ∈ F l, ∀ m : ℕ, 1 ≤ m → f ^ m ∈ F (l ^ m))
    {C ε : ℝ} (hC1 : 1 ≤ C) (hε : 0 ≤ ε) (hC : ∀ l, 1 ≤ l → ∀ f ∈ F l, nr μ 4 f ≤ C * l ^ ε * nr μ 2 f)
    {l : ℝ} (hl : 1 ≤ l) {f : Ω → ℂ} (hf : f ∈ F l) {m : ℕ} (hm : 1 ≤ m) :
    nr μ (4 * m) f ≤ C * l ^ ε * nr μ (2 * m) f := by
  have h := hC (l ^ m) (one_le_pow₀ hl) (f ^ m) (hpow l hl f hf m hm)
  rw [nr_pow μ f (by norm_num) hm, nr_pow μ f (by norm_num) hm] at h
  have el : ((l ^ m : ℝ)) ^ ε = (l ^ ε) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm, Real.rpow_mul (by linarith),
      Real.rpow_natCast]
  rw [el] at h
  have hL : 0 ≤ l ^ ε := Real.rpow_nonneg (by linarith) _
  have hm0 : m ≠ 0 := by omega
  have hCm : C ≤ C ^ m := le_self_pow₀ hC1 hm0
  have hB := nr_nonneg μ (2 * m) f
  refine (pow_le_pow_iff_left₀ (nr_nonneg μ _ f) (by positivity) hm0).1 ?_
  calc nr μ (4 * m) f ^ m ≤ C * (l ^ ε) ^ m * nr μ (2 * m) f ^ m := h
    _ ≤ C ^ m * (l ^ ε) ^ m * nr μ (2 * m) f ^ m := by gcongr
    _ = (C * l ^ ε * nr μ (2 * m) f) ^ m := by ring

lemma nr_chain (F : ℝ → Set (Ω → ℂ)) (hpow : ∀ l, 1 ≤ l → ∀ f ∈ F l, ∀ m : ℕ, 1 ≤ m → f ^ m ∈ F (l ^ m))
    {C ε : ℝ} (hC1 : 1 ≤ C) (hε : 0 ≤ ε) (hC : ∀ l, 1 ≤ l → ∀ f ∈ F l, nr μ 4 f ≤ C * l ^ ε * nr μ 2 f)
    {l : ℝ} (hl : 1 ≤ l) {f : Ω → ℂ} (hf : f ∈ F l) (j : ℕ) :
    nr μ (2 ^ (j + 1)) f ≤ (C * l ^ ε) ^ j * nr μ 2 f := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hm : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h := nr_step μ F hpow hC1 hε hC hl hf hm
    have e1 : (4 : ℝ) * ((2 ^ j : ℕ) : ℝ) = 2 ^ (j + 1 + 1) := by push_cast; ring
    have e2 : (2 : ℝ) * ((2 ^ j : ℕ) : ℝ) = 2 ^ (j + 1) := by push_cast; ring
    rw [e1, e2] at h
    have hL : 0 ≤ C * l ^ ε := mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
    calc nr μ (2 ^ (j + 1 + 1)) f ≤ C * l ^ ε * nr μ (2 ^ (j + 1)) f := h
      _ ≤ C * l ^ ε * ((C * l ^ ε) ^ j * nr μ 2 f) := mul_le_mul_of_nonneg_left ih hL
      _ = (C * l ^ ε) ^ (j + 1) * nr μ 2 f := by ring

lemma reduce (F : ℝ → Set (Ω → ℂ)) (hgood : ∀ l, ∀ f ∈ F l, Good f)
    (hpow : ∀ l, 1 ≤ l → ∀ f ∈ F l, ∀ m : ℕ, 1 ≤ m → f ^ m ∈ F (l ^ m))
    (h4 : ∀ ε > (0 : ℝ), ∃ C, ∀ l, 1 ≤ l → ∀ f ∈ F l, nr μ 4 f ≤ C * l ^ ε * nr μ 2 f) :
    ∀ p ≥ (1 : ℝ), ∀ ε > (0 : ℝ), ∃ K, ∀ l, 1 ≤ l → ∀ f ∈ F l, nr μ p f ≤ K * l ^ ε * nr μ 1 f := by
  intro p hp ε hε
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt p (by norm_num : (1 : ℝ) < 2)
  set ε₀ := ε / (J + 2) with hε₀
  have hε₀p : 0 < ε₀ := by positivity
  obtain ⟨C₀, hC₀⟩ := h4 ε₀ hε₀p
  set C := max C₀ 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC : ∀ l, 1 ≤ l → ∀ f ∈ F l, nr μ 4 f ≤ C * l ^ ε₀ * nr μ 2 f := fun l hl f hf =>
    (hC₀ l hl f hf).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (Real.rpow_nonneg (by linarith) _)) (nr_nonneg μ 2 f))
  refine ⟨C ^ (J + 2), fun l hl f hf => ?_⟩
  have hL0 : 0 ≤ l ^ ε₀ := Real.rpow_nonneg (by linarith) _
  set L := C * l ^ ε₀ with hLdef
  have hL : 0 ≤ L := mul_nonneg (by linarith) hL0
  have hgf := hgood l f hf
  have h2 : nr μ 2 f ≤ L ^ 2 * nr μ 1 f := by
    have hi := nr_interp μ hgf
    have h4f := hC l hl f hf
    have n1 := nr_nonneg μ 1 f
    have n2 := nr_nonneg μ 2 f
    have n4 := nr_nonneg μ 4 f
    have hsq : nr μ 4 f ^ 2 ≤ (L * nr μ 2 f) ^ 2 := pow_le_pow_left₀ n4 h4f 2
    rcases n2.lt_or_eq with hpos | hz
    · have : nr μ 2 f ^ 2 * nr μ 2 f ≤ nr μ 2 f ^ 2 * (L ^ 2 * nr μ 1 f) := by
        nlinarith [mul_le_mul_of_nonneg_left hsq n1]
      exact le_of_mul_le_mul_left this (by positivity)
    · rw [← hz]; positivity
  have hch := nr_chain μ F hpow hC1 hε₀p.le hC hl hf J
  have hp2 : p ≤ 2 ^ (J + 1) := by
    calc p ≤ 2 ^ J := hJ.le
      _ ≤ 2 ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ J)
  have hmono := nr_mono μ hgf (by linarith) hp2
  have elε : l ^ ε = (l ^ ε₀) ^ (J + 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1; rw [hε₀]; push_cast; field_simp
  calc nr μ p f ≤ nr μ (2 ^ (J + 1)) f := hmono
    _ ≤ L ^ J * nr μ 2 f := hch
    _ ≤ L ^ J * (L ^ 2 * nr μ 1 f) := mul_le_mul_of_nonneg_left h2 (pow_nonneg hL _)
    _ = C ^ (J + 2) * l ^ ε * nr μ 1 f := by rw [elε, hLdef]; ring
end ArtinGaloisProofs.FourthMomentBound
