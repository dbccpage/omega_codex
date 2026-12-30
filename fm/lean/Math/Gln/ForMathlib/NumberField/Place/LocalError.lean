import Gln.ForMathlib.Elimination.Arithmetic.Height
import Gln.ForMathlib.NumberField.Approximation.Strong
import Gln.ForMathlib.NumberField.Place.LogBound
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open IsDedekindDomain Real Function Size

namespace NumberField

variable {F : Type} [Field F] [NumberField F] {K K' : ℝ} {m m' : Place F → ℝ}

structure IsEffectiveOfDegreeLE (K : ℝ) (m : Place F → ℝ) : Prop where
  hasFiniteSupport : HasFiniteSupport m
  nonneg : ∀ w, 0 ≤ m w
  placeAverage_le : placeAverage m ≤ K

theorem IsEffectiveOfDegreeLE.mono (h : IsEffectiveOfDegreeLE K m) (le : K ≤ K') :
    IsEffectiveOfDegreeLE K' m :=
  { h with placeAverage_le := h.placeAverage_le.trans le }

theorem IsEffectiveOfDegreeLE.add (h : IsEffectiveOfDegreeLE K m)
    (h' : IsEffectiveOfDegreeLE K' m') : IsEffectiveOfDegreeLE (K + K') (m + m') where
  hasFiniteSupport := h.hasFiniteSupport.add h'.hasFiniteSupport
  nonneg w := add_nonneg (h.nonneg w) (h'.nonneg w)
  placeAverage_le := (placeAverage_add h.hasFiniteSupport h'.hasFiniteSupport).trans_le
    (add_le_add h.placeAverage_le h'.placeAverage_le)

theorem IsEffectiveOfDegreeLE.const_mul (h : IsEffectiveOfDegreeLE K m) {r : ℝ} (hr : 0 ≤ r) :
    IsEffectiveOfDegreeLE (r * K) fun w => r * m w where
  hasFiniteSupport := h.hasFiniteSupport.comp (mul_zero r)
  nonneg w := mul_nonneg hr (h.nonneg w)
  placeAverage_le := by grw [placeAverage_const_mul, h.placeAverage_le]

theorem Place.natCast_pow_arch_le (w : Place F) (n : ℕ) : (n : ℝ) ^ w.arch ≤ exp (n * w.arch) :=
  mul_comm (n : ℝ) _ ▸ w.pow_arch_le_exp n.cast_nonneg ((lt_add_one _).le.trans (add_one_le_exp _))

theorem isEffectiveOfDegreeLE_arch : IsEffectiveOfDegreeLE 1 fun w : Place F => (w.arch : ℝ) where
  hasFiniteSupport := Place.hasFiniteSupport_arch
  nonneg _ := Nat.cast_nonneg _
  placeAverage_le := placeAverage_arch.le

theorem isEffectiveOfDegreeLE_absLogAbs (N : ℕ) : IsEffectiveOfDegreeLE (2 * log N) fun w :
    Place F => w.absLogAbs N :=
  ⟨by fun_prop, fun w => w.absLogAbs_nonneg N, (Place.placeAverage_absLogAbs N).le⟩

theorem exists_isEffectiveOfDegreeLE_abs_le {ι : Type} [Fintype ι] (c : ι → F) :
    ∃ m : Place F → ℝ,
      IsEffectiveOfDegreeLE (∑ i, absLogHeight₁ (c i)) m ∧ ∀ w i, w.abs (c i) ≤ exp (m w) := by
  refine ⟨fun w ↦ log⁺ (⨆ i, w.abs (c i)), ⟨by fun_prop, fun _ ↦ posLog_nonneg, ?_⟩,
    fun w ↦ w.abs_le_exp_posLog_iSup c⟩
  grw [← affineLogHeight_eq_placeAverage, affineLogHeight_le_sum]

theorem isEffectiveOfDegreeLE_indicator_valueGroupStep {S : Set (HeightOneSpectrum (𝓞 F))}
    (finite : S.Finite) :
    IsEffectiveOfDegreeLE (truncatedCount S)
    ((Place.finite '' S).indicator Place.valueGroupStep) where
  hasFiniteSupport := hasFiniteSupport_indicator_valueGroupStep (by simpa using finite)
  nonneg := Set.indicator_nonneg fun w _ => w.valueGroupStep_nonneg
  placeAverage_le := by simp [placeAverage_indicator_valueGroupStep]

theorem isEffectiveOfDegreeLE_indicator_under {k : Type} [Field k] [NumberField k] [Algebra k F]
    (T : Finset (Place k)) : IsEffectiveOfDegreeLE (∑ v ∈ T, v.weight * v.valueGroupStep)
      fun w : Place F ↦ (T : Set (Place k)).indicator Place.valueGroupStep (w.under k) := by
  have finite : HasFiniteSupport ((T : Set (Place k)).indicator Place.valueGroupStep) :=
    T.finite_toSet.subset Set.support_indicator_subset
  refine ⟨Place.hasFiniteSupport_comp_under F finite,
    fun w ↦ Set.indicator_nonneg (fun v _ ↦ v.valueGroupStep_nonneg) _, ?_⟩
  rw [placeAverage_under F, placeAverage_eq_sum (T := T) (by simp +contextual)]
  simp +contextual

end NumberField
