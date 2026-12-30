import Gln.ForMathlib.LinearAlgebra.Determinant.Bounds
import Gln.ForMathlib.NumberField.Order
later_mathlib

open Module Function Real IsDedekindDomain

namespace NumberField

inductive Place (K : Type*) [Field K] [NumberField K]
  | infinite (v : InfinitePlace K)
  | finite (v : HeightOneSpectrum (𝓞 K))

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace Place

noncomputable def localDegree : Place K → ℕ
  | infinite v => v.mult
  | finite v => v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ

noncomputable def weight (w : Place K) : ℝ := w.localDegree / finrank ℚ K

def arch : Place K → ℕ
  | infinite _ => 1
  | finite _ => 0

noncomputable def valueGroupStep : Place K → ℝ
  | infinite _ => 0
  | finite v => log v.residueChar / v.asIdeal.ramificationIdx ℤ

theorem valueGroupStep_nonneg (w : Place K) : 0 ≤ w.valueGroupStep := by
  cases w with
  | infinite v => exact le_rfl
  | finite v => exact div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem valueGroupStep_finite_pos (v : HeightOneSpectrum (𝓞 K)) : 0 < (finite v).valueGroupStep :=
  div_pos (log_pos (mod_cast v.residueChar_prime.one_lt))
    (mod_cast v.asIdeal.ramificationIdx_pos ℤ)

protected noncomputable def abs : Place K → AbsoluteValue K ℝ
  | infinite v => v.val
  | finite v => v.adicAbv (b := ⟨exp (finite v).valueGroupStep, (exp_pos _).le⟩)
      (by exact_mod_cast one_lt_exp_iff.mpr (valueGroupStep_finite_pos v))

variable (K) in
noncomputable def under : Place L → Place K
  | infinite v => infinite (v.comap (algebraMap K L))
  | finite v => finite (v.under (𝓞 K))

@[simp] theorem arch_infinite (v : InfinitePlace K) : (infinite v).arch = 1 := rfl

@[simp] theorem arch_finite (v : HeightOneSpectrum (𝓞 K)) : (finite v).arch = 0 := rfl

@[simp] theorem valueGroupStep_infinite (v : InfinitePlace K) :
    (infinite v).valueGroupStep = 0 := rfl

@[simp] theorem abs_infinite (v : InfinitePlace K) (x : K) : (infinite v).abs x = v x := rfl

@[simp] theorem under_infinite (v : InfinitePlace L) :
    (infinite v).under K = infinite (v.comap (algebraMap K L)) := rfl

@[simp] theorem under_finite (v : HeightOneSpectrum (𝓞 L)) :
    (finite v).under K = finite (v.under (𝓞 K)) := rfl

theorem under_self (w : Place K) : w.under K = w := by
  cases w <;> rfl

@[simp] theorem arch_under (w : Place L) : (w.under K).arch = w.arch := by
  cases w <;> rfl

theorem localDegree_pos (w : Place K) : 0 < w.localDegree := by
  cases w with
  | infinite v => exact v.mult_pos
  | finite v => exact mul_pos (v.asIdeal.ramificationIdx_pos ℤ) (v.asIdeal.inertiaDeg_pos ℤ)

theorem weight_pos (w : Place K) : 0 < w.weight :=
  div_pos (mod_cast w.localDegree_pos) (mod_cast finrank_pos)

theorem inv_finrank_le_weight (w : Place K) : (finrank ℚ K : ℝ)⁻¹ ≤ w.weight := by
  rw [weight, inv_eq_one_div]
  gcongr
  exact_mod_cast w.localDegree_pos

theorem weight_mul_valueGroupStep (v : HeightOneSpectrum (𝓞 K)) :
    (finite v).weight * (finite v).valueGroupStep = v.logNorm / finrank ℚ K := by
  have he : 0 < v.asIdeal.ramificationIdx ℤ := v.asIdeal.ramificationIdx_pos ℤ
  simp only [weight, localDegree, valueGroupStep, v.logNorm_eq_inertiaDeg_mul, Nat.cast_mul]
  field_simp

theorem valueGroupStep_under (w : HeightOneSpectrum (𝓞 L)) :
    ((finite w).under K).valueGroupStep = w.asIdeal.ramificationIdx (𝓞 K) *
    (finite w).valueGroupStep := by
  have he : 0 < w.asIdeal.ramificationIdx (𝓞 K) := w.asIdeal.ramificationIdx_pos (𝓞 K)
  simp only [under_finite, valueGroupStep, w.residueChar_under,
    w.ramificationIdx_int_eq_mul (K := K),
    Nat.cast_mul]
  field_simp

theorem valueGroupStep_under_rat (v : HeightOneSpectrum (𝓞 K)) :
    ((finite v).under ℚ).valueGroupStep = log v.residueChar := by
  rw [valueGroupStep_under, v.ramificationIdx_ringOfIntegers_rat]
  exact mul_div_cancel₀ _ (mod_cast (v.asIdeal.ramificationIdx_pos ℤ).ne')

theorem valueGroupStep_le_valueGroupStep_under (k : Type*) [Field k] [NumberField k] [Algebra k K]
    (w : Place K) :
    w.valueGroupStep ≤ (w.under k).valueGroupStep := by
  cases w with
  | infinite v => exact valueGroupStep_nonneg _
  | finite v =>
    rw [valueGroupStep_under]
    exact le_mul_of_one_le_left (valueGroupStep_nonneg _)
      (mod_cast v.asIdeal.ramificationIdx_pos (𝓞 k))

section Finite

variable (v : HeightOneSpectrum (𝓞 K))

theorem isNonarchimedean_abs_finite : IsNonarchimedean (finite v).abs :=
  v.isNonarchimedean_adicAbv _

theorem abs_finite_eq_exp {x : K} (hx : x ≠ 0) :
    (finite v).abs x = exp (-(v.ord x * (finite v).valueGroupStep)) := by
  let b : NNReal := ⟨exp (finite v).valueGroupStep, (exp_pos _).le⟩
  have hb : b ≠ 0 := NNReal.coe_ne_zero.mp (exp_ne_zero _)
  calc (finite v).abs x = exp (finite v).valueGroupStep ^ WithZero.log (v.valuation K x) :=
        congrArg NNReal.toReal (WithZeroMulInt.toNNReal_eq_zpow_log hb (by simpa using hx))
    _ = exp (-(v.ord x * (finite v).valueGroupStep)) := by
        simp [← rpow_intCast, ← exp_mul, HeightOneSpectrum.ord, Valuation.ord, mul_comm]

theorem log_abs_finite (x : K) :
    log ((finite v).abs x) = -(v.ord x * (finite v).valueGroupStep) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [abs_finite_eq_exp v hx, log_exp]

theorem abs_finite_le_iff {x y : K} :
    (finite v).abs x ≤ (finite v).abs y ↔ v.valuation K x ≤ v.valuation K y :=
  (WithZeroMulInt.toNNReal_strictMono (one_lt_exp_iff.mpr (valueGroupStep_finite_pos v))).le_iff_le

theorem abs_finite_le_one_iff {x : K} : (finite v).abs x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using abs_finite_le_iff v (x := x) (y := 1)

theorem abs_finite_lt_one_iff {x : K} : (finite v).abs x < 1 ↔ v.valuation K x < 1 := by
  simpa using (abs_finite_le_iff v (x := 1) (y := x)).not

theorem abs_finite_eq_one_iff {x : K} : (finite v).abs x = 1 ↔ v.valuation K x = 1 := by
  simp only [eq_iff_le_not_lt, abs_finite_le_one_iff, abs_finite_lt_one_iff]

theorem abs_finite_le_exp_mul_valueGroupStep_iff {x : K} {n : ℤ} :
    (finite v).abs x ≤ exp (n * (finite v).valueGroupStep) ↔ v.valuation K x ≤ WithZero.exp n := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [exp_nonneg]
  rw [abs_finite_eq_exp v hx, v.valuation_eq_exp_neg_ord hx, exp_le_exp, WithZero.exp_le_exp,
    ← neg_mul, mul_le_mul_iff_left₀ (valueGroupStep_finite_pos v)]
  norm_cast

theorem abs_finite_le_one_of_isIntegral {x : K} (hx : IsIntegral ℤ x) : (finite v).abs x ≤ 1 :=
  (abs_finite_le_one_iff v).mpr (v.valuation_le_one (⟨x, hx⟩ : 𝓞 K))

noncomputable def valueGroup : Place K → AddSubgroup ℝ
  | infinite _ => ⊤
  | finite v => .zmultiples (finite v).valueGroupStep

variable (w : Place K) {a b : ℝ}

@[simp] theorem log_abs_mem (x : K) : log (w.abs x) ∈ w.valueGroup := by
  cases w <;> simp [valueGroup, log_abs_finite]

@[simp] theorem log_iSup_abs_mem {ι : Type*} [Finite ι] (x : ι → K) :
    log (⨆ i, w.abs (x i)) ∈ w.valueGroup := by
  cases isEmpty_or_nonempty ι
  · simp
  · exact (exists_eq_ciSup_of_finite (f := fun i ↦ w.abs (x i))).elim fun i eq ↦
      eq ▸ w.log_abs_mem (x i)

@[simp] theorem valueGroupStep_mem : w.valueGroupStep ∈ w.valueGroup := by
    cases w <;> simp [valueGroup]

@[simp] theorem arch_mul_mem (t : ℝ) : w.arch * t ∈ w.valueGroup := by cases w <;> simp [valueGroup]

theorem natCast_mul_mem (ha : a ∈ w.valueGroup) (n : ℕ) : n * a ∈ w.valueGroup := by
    simpa using nsmul_mem ha n

theorem le_sub_valueGroupStep (ha : a ∈ w.valueGroup) (hb : b ∈ w.valueGroup) (lt : a < b) :
    a ≤ b - w.valueGroupStep := by
  obtain w | v := w
  · simpa using lt.le
  obtain ⟨⟨m, rfl⟩, n, rfl⟩ := And.intro ha hb
  have pos := valueGroupStep_finite_pos v
  simpa [← sub_one_mul, pos, le_sub_iff_add_le] using mod_cast (zsmul_lt_zsmul_iff_left pos).1 lt

theorem valueGroupStep_le (ha : a ∈ w.valueGroup) (pos : 0 < a) : w.valueGroupStep ≤ a :=
  sub_nonneg.1 (w.le_sub_valueGroupStep (zero_mem _) ha pos)

theorem exists_mem_valueGroup (t : ℝ) :
    ∃ a ∈ w.valueGroup, a ∈ Set.Icc (t - w.valueGroupStep) t ∧ (t ∈ w.valueGroup → a = t) := by
  by_cases mem : t ∈ w.valueGroup
  · exact ⟨t, mem, by simp [valueGroupStep_nonneg]⟩
  obtain w | v := w
  · exact absurd trivial mem
  obtain ⟨n, ⟨lower, upper⟩, -⟩ := existsUnique_zsmul_near_of_pos (valueGroupStep_finite_pos v) t
  exact ⟨_, ⟨n, rfl⟩, ⟨by simpa [add_smul] using upper.le, lower⟩, mem.elim⟩

theorem abs_le_exp_sub_valueGroupStep {x : K} (ha : a ∈ w.valueGroup) (lt : w.abs x < exp a) :
    w.abs x ≤ exp (a - w.valueGroupStep) := by
  obtain rfl | ne := eq_or_ne x 0
  · simp [exp_nonneg]
  rw [← log_lt_iff_lt_exp (w.abs.pos ne)] at lt
  exact le_exp_of_log_le (w.le_sub_valueGroupStep (w.log_abs_mem x) ha lt)

theorem abs_le_exp_neg_valueGroupStep_mul_of_lt {x y : K}
    (hxy : (finite v).abs x < (finite v).abs y) :
    (finite v).abs x ≤ exp (-(finite v).valueGroupStep) * (finite v).abs y := by
  have pos := (apply_nonneg _ _).trans_lt hxy
  calc _ ≤ exp (log ((finite v).abs y) - (finite v).valueGroupStep) :=
        abs_le_exp_sub_valueGroupStep _ (log_abs_mem _ y) (by rwa [exp_log pos])
    _ = _ := by rw [sub_eq_neg_add, exp_add, exp_log pos]

theorem abs_finite_mul_exp_valueGroupStep_le_one {x : K} (hx : (finite v).abs x < 1) :
    (finite v).abs x * exp (finite v).valueGroupStep ≤ 1 := by
  grw [abs_le_exp_neg_valueGroupStep_mul_of_lt v (x := x) (y := 1) (by rwa [map_one])]
  simp [← exp_add]

theorem abs_le_one_of_lt_exp_valueGroupStep {w : Place K} {c : K}
    (lt : w.abs c < exp w.valueGroupStep) : w.abs c ≤ 1 := by
  simpa using w.abs_le_exp_sub_valueGroupStep w.valueGroupStep_mem lt

theorem exists_neg_log_abs_sub_mem_Ioc (y : ℝ) :
    ∃ c : Kˣ, -log (w.abs c) - y ∈ Set.Ioc 0 (w.valueGroupStep + w.arch) := by
  obtain ⟨ϖ, pos, le⟩ : ∃ ϖ : K, log (w.abs ϖ) ∈ Set.Ioc 0 (w.valueGroupStep + w.arch) := by
    cases w with
    | infinite w =>
      have abs_two : w 2 = 2 := by simpa using w.map_natCast 2
      exact ⟨2, by simpa [abs_two] using ⟨log_pos one_lt_two, by linarith [log_two_lt_d9]⟩⟩
    | finite v =>
      obtain ⟨ϖ, -, ord_eq⟩ := v.exists_ord_eq K (-1)
      exact ⟨ϖ, by simp [log_abs_finite, ord_eq, valueGroupStep_finite_pos]⟩
  obtain ⟨m, lower, upper⟩ : ∃ m : ℤ, m * log (w.abs ϖ) - y ∈ Set.Ioc 0 (log (w.abs ϖ)) := by
    simpa [neg_add_eq_sub] using (existsUnique_add_zsmul_mem_Ioc pos (-y) 0).exists
  lift ϖ to Kˣ using Ne.isUnit fun zero ↦ by simp [zero] at pos
  exact ⟨ϖ ^ (-m), by simpa using lower, by simpa using upper.trans le⟩

theorem abs_finite_residueChar : (finite v).abs v.residueChar = (v.residueChar : ℝ)⁻¹ := by
  have he := v.asIdeal.ramificationIdx_pos ℤ
  have prime := v.residueChar_prime
  rw [abs_finite_eq_exp v (mod_cast prime.ne_zero), v.ord_residueChar, valueGroupStep,
    Int.cast_natCast, mul_div_cancel₀ _ (by positivity), exp_neg, exp_log (mod_cast prime.pos)]

theorem abs_finite_pow_localDegree (x : K) :
    (finite v).abs x ^ (finite v).localDegree = FinitePlace.mk v x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [(localDegree_pos _).ne']
  have he : v.asIdeal.ramificationIdx ℤ ≠ 0 := (Ideal.ramificationIdx_pos _ _).ne'
  have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal :=
    mod_cast zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)
  calc (finite v).abs x ^ (finite v).localDegree = exp (v.logNorm * (-v.ord x : ℤ)) := by
        rw [abs_finite_eq_exp v hx, ← exp_nat_mul, v.logNorm_eq_inertiaDeg_mul, valueGroupStep,
          localDegree]
        push_cast
        field_simp
    _ = FinitePlace.mk v x := by
        rw [HeightOneSpectrum.logNorm, ← rpow_def_of_pos hN, rpow_intCast, FinitePlace.mk_apply,
          FinitePlace.norm_embedding', v.valuation_eq_exp_neg_ord hx]
        simp [WithZeroMulInt.toNNReal_eq_zpow_log]

end Finite

theorem isIntegral_iff_abs_finite_le_one {x : K} :
    IsIntegral ℤ x ↔ ∀ v, (finite v).abs x ≤ 1 := by
  refine ⟨fun hx v ↦ abs_finite_le_one_of_isIntegral v hx, fun hx ↦ ?_⟩
  obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x
    fun v ↦ (abs_finite_le_one_iff v).mp (hx v)
  exact a.isIntegral_coe

theorem _root_.NumberField.isIntegral_of_abs_le {x : K} {t : ℝ}
    (le : ∀ w : Place K, w.abs x ≤ exp (w.arch * t)) : IsIntegral ℤ x :=
  isIntegral_iff_abs_finite_le_one.2 fun v ↦ by simpa using le (finite v)

@[simp] theorem abs_algebraMap (w : Place L) (x : K) :
    w.abs (algebraMap K L x) = (w.under K).abs x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  cases w with
  | infinite w => rfl
  | finite w =>
    rw [abs_finite_eq_exp w (by simpa), w.ord_algebraMap, under_finite, abs_finite_eq_exp _ hx,
      ← under_finite, valueGroupStep_under]
    push_cast
    ring_nf

section Triangle

variable (w : Place K)

theorem abs_add_le_add_pow_mul {x y : K} {a b B : ℝ} (hx : w.abs x ≤ a ^ w.arch * B)
    (hy : w.abs y ≤ b ^ w.arch * B) : w.abs (x + y) ≤ (a + b) ^ w.arch * B := by
  cases w with
  | infinite v =>
    rw [arch_infinite, pow_one] at hx hy ⊢
    linarith [(infinite v).abs.add_le x y]
  | finite v =>
    rw [arch_finite, pow_zero] at hx hy ⊢
    exact (isNonarchimedean_abs_finite v x y).trans (max_le hx hy)

protected theorem abs_add_le_two_pow_arch_mul_max (x y : K) :
    w.abs (x + y) ≤ 2 ^ w.arch * max (w.abs x) (w.abs y) := by
  rw [← one_add_one_eq_two]
  exact w.abs_add_le_add_pow_mul (by simp) (by simp)

theorem abs_sum_le_sum_pow_mul {ι : Type*} {s : Finset ι} {x : ι → K} {c : ι → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hx : ∀ i ∈ s, w.abs (x i) ≤ c i ^ w.arch * B) :
    w.abs (∑ i ∈ s, x i) ≤ (∑ i ∈ s, c i) ^ w.arch * B := by
  induction s using Finset.cons_induction with
  | empty => simpa using mul_nonneg (pow_nonneg le_rfl _) hB
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at hx
    simpa using w.abs_add_le_add_pow_mul hx.1 (ih hx.2)

theorem abs_sum_le_card_pow_arch_mul {ι : Type*} {s : Finset ι} {x : ι → K} {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ i ∈ s, w.abs (x i) ≤ B) : w.abs (∑ i ∈ s, x i) ≤ s.card ^ w.arch * B := by
  simpa using w.abs_sum_le_sum_pow_mul (c := 1) hB (by simpa using hx)

theorem abs_intCast_le (n : ℤ) : w.abs n ≤ |(n : ℝ)| ^ w.arch := by
  cases w with
  | infinite v => simp [Int.norm_eq_abs]
  | finite v => simpa using abs_finite_le_one_of_isIntegral v (isIntegral_intCast n)

theorem abs_natCast_le (n : ℕ) : w.abs n ≤ n ^ w.arch := by simpa using w.abs_intCast_le n

theorem abs_sum_intCast_mul_le {ι : Type*} {s : Finset ι} (c : ι → ℤ) {x : ι → K} {B : ℝ}
    (hB : 0 ≤ B) (hx : ∀ i ∈ s, w.abs (x i) ≤ B) :
    w.abs (∑ i ∈ s, c i * x i) ≤ (∑ i ∈ s, |(c i : ℝ)|) ^ w.arch * B :=
  w.abs_sum_le_sum_pow_mul hB fun i hi ↦ by grw [map_mul, w.abs_intCast_le, hx i hi]

end Triangle

end Place

end NumberField
