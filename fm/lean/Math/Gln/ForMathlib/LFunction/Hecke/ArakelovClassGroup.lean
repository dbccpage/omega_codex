import Gln.ForMathlib.ClassField.RayClassGroup
import Gln.ForMathlib.LFunction.Hecke.Gaussian
later_mathlib

open MeasureTheory Module NumberField.Divisor NumberField.InfinitePlace

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

variable (K) in
abbrev ArakelovDivisor := Divisor K × (InfinitePlace K → ℝ)

instance : MeasurableSpace (Divisor K) := ⊤

instance : MeasurableAdd (ArakelovDivisor K) where
  measurable_const_add D := (measurable_const_add D.1).prodMap (measurable_const_add D.2)
  measurable_add_const D := (measurable_add_const D.1).prodMap (measurable_add_const D.2)

instance : MeasurableNeg (ArakelovDivisor K) := ⟨measurable_neg.prodMap measurable_neg⟩

variable (K) in
noncomputable abbrev ArakelovDivisor.haar : Measure (ArakelovDivisor K) :=
  .prod .count ((2 ^ finrank ℚ K : NNReal) • volume)

instance : (ArakelovDivisor.haar K).IsNegInvariant := ⟨((Measure.measurePreserving_neg _).prod
  ((Measure.measurePreserving_neg _).smul_measure _)).map_eq⟩

variable (K) in
noncomputable def ArakelovDivisor.principal : Additive Kˣ →+ ArakelovDivisor K :=
  (Divisor.principal K).prod logAbs

variable (K) in
abbrev ArakelovClassGroup := ArakelovDivisor K ⧸ (ArakelovDivisor.principal K).range

namespace ArakelovClassGroup

variable (a : Divisor K) (u : InfinitePlace K → ℝ) (D : ArakelovClassGroup K)

noncomputable abbrev mk : ArakelovClassGroup K := QuotientAddGroup.mk (a, u)

noncomputable def logNorm : ArakelovClassGroup K →+ ℝ :=
  QuotientAddGroup.lift _ ((-degree).coprod logVolume.toAddMonoidHom) <| by
    rintro _ ⟨x, rfl⟩
    have finite := degree_eq_log (a := principal K x) (by simp [FractionalIdeal.spanSingleton_eq_zero_iff])
      fun v => (v.ord_eq_count x.toMul.ne_zero).symm
    simp [ArakelovDivisor.principal, finite, logVolume_apply, logAbs, ← prod_eq_abs_norm,
      Real.log_prod, -Rat.cast_abs]

theorem logNorm_mk : logNorm (mk a u) = -degree a + logVolume u := rfl

theorem exists_logNorm_mk_eq (t : ℝ) : ∃ u, logNorm (mk a u) = t :=
  ⟨fun _ => (degree a + t) / finrank ℚ K, by simp [logNorm_mk, logVolume_apply,
    ← Finset.sum_mul, ← Nat.cast_sum, sum_mult_eq, mul_div_cancel₀, finrank_pos.ne']⟩

noncomputable def logCovolume : ℝ := logNorm D + Real.log √|(discr K : ℝ)|

@[fun_prop]
theorem measurable_logCovolume : Measurable (logCovolume (K := K)) :=
  have volume := (logVolume (K := K)).continuous_of_finiteDimensional.measurable
  .add_const (measurable_from_quotient.2 <| measurable_from_prod_countable_right fun a =>
    volume.const_add (-degree a)) _

theorem exists_map_logCovolume_eq_smul {ν : Measure (ArakelovClassGroup K)} [ν.IsAddLeftInvariant]
    {f : ℝ → ℂ} (hf : Continuous f) {x : ℝ} (ne : f x ≠ 0)
    (integrable : Integrable (fun D => f D.logCovolume) ν) :
    ∃ h : NNReal, ν.map logCovolume = h • volume := by
  set μ := ν.map logCovolume
  have : μ.IsAddLeftInvariant := ⟨fun t => by
    obtain ⟨u, rfl⟩ := exists_logNorm_mk_eq (K := K) 0 t
    have shift (D) : logCovolume (mk 0 u + D) = logNorm (mk 0 u) + logCovolume D := by
      simp [logCovolume, add_assoc]
    exact ((measurable_logCovolume.measurePreserving ν).of_semiconj
      (measurePreserving_add_left ν _) shift (by fun_prop)).map_eq⟩
  have pos := norm_pos_iff.2 ne
  have image : Integrable f μ := (integrable_map_measure (by fun_prop) (by fun_prop)).2 integrable
  have : IsFiniteMeasureOnCompacts μ := ⟨fun _ => measure_lt_top_of_isCompact_of_isAddLeftInvariant
    {t | ‖f x‖ / 2 < ‖f t‖} (isOpen_lt (by fun_prop) (by fun_prop)) ⟨x, half_lt_self pos⟩
    (image.measure_norm_gt_lt_top (half_pos pos)).ne⟩
  exact ⟨_, Measure.isAddLeftInvariant_eq_smul ..⟩

variable (K) in
noncomputable def canonical : ArakelovClassGroup K := mk (ofIdeal (differentIdeal ℤ (𝓞 K))) 0

@[simp] theorem logCovolume_canonical_sub : (canonical K - D).logCovolume = -D.logCovolume := by
  have norm_eq : logNorm (canonical K) = -Real.log |(discr K : ℝ)| := by
    simp [canonical, logNorm_mk, degree_ofIdeal differentIdeal_ne_bot, absNorm_differentIdeal K]
  rw [logCovolume, logCovolume, map_sub, norm_eq, Real.log_sqrt (abs_nonneg _)]
  ring

end ArakelovClassGroup

end NumberField
