import Gln.ForMathlib.NumberField.Place.LocalError
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open IsDedekindDomain Real Function Module

namespace NumberField

variable {k ι : Type*} [Field k] [NumberField k] [Fintype ι]

protected noncomputable def Place.ord : Place k → k → ℤ
  | .infinite _, _ => 0
  | .finite v, x => v.ord x

theorem Place.ord_eq_zero_of_abs_eq_one {w : Place k} {a : k} (unit : w.abs a = 1) :
    w.ord a = 0 := by
  obtain w | p := w
  · rfl
  · simpa [Place.ord, unit, (Place.valueGroupStep_finite_pos p).ne'] using Place.log_abs_finite p a

theorem Place.natAbs_ord_lt_of_abs_log_lt {w : Place k} {a : k} {n : ℕ}
    (lt : |log (w.abs a)| < n * w.valueGroupStep) : (w.ord a).natAbs < n := by
  obtain w | v := w
  · exact absurd lt (by simp)
  have step_pos := Place.valueGroupStep_finite_pos v
  rw [Place.log_abs_finite, abs_neg, abs_mul, abs_of_pos step_pos, ← Int.cast_abs,
    ← Nat.cast_natAbs] at lt
  exact_mod_cast lt_of_mul_lt_mul_right lt step_pos.le

theorem Place.valueGroupStep_le_abs_log_of_ord_ne_zero {w : Place k} {a : k} (ne : w.ord a ≠ 0) :
    w.valueGroupStep ≤ |log (w.abs a)| :=
  not_lt.1 fun lt ↦ ne (by simpa using natAbs_ord_lt_of_abs_log_lt (n := 1) (by simpa using lt))

theorem Place.hasFiniteSupport_ord (x : ι → k) :
    HasFiniteSupport fun (w : Place k) l ↦ w.ord (x l) := by
  rw [Place.hasFiniteSupport_iff_comp_finite]
  refine (Set.finite_iUnion fun l ↦ HeightOneSpectrum.hasFiniteSupport_ord (x l)).subset ?_
  exact fun v hv ↦ Set.mem_iUnion.mpr (ne_iff.mp hv)

noncomputable def torusLocalHeight (x : ι → k) (w : Place k) : ℝ := ∑ l, |log (w.abs (x l))|

theorem torusLocalHeight_nonneg (x : ι → k) (w : Place k) : 0 ≤ torusLocalHeight x w :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem abs_log_le_torusLocalHeight (x : ι → k) (w : Place k) (l : ι) :
    |log (w.abs (x l))| ≤ torusLocalHeight x w :=
  Finset.single_le_sum (f := fun l ↦ |log (w.abs (x l))|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ l)

@[fun_prop]
theorem hasFiniteSupport_torusLocalHeight (x : ι → k) : (torusLocalHeight x).HasFiniteSupport := by
  unfold torusLocalHeight
  fun_prop

theorem placeAverage_torusLocalHeight (x : ι → k) :
    placeAverage (torusLocalHeight x) = 2 * ∑ l, absLogHeight₁ (x l) := by
  unfold torusLocalHeight
  rw [placeAverage_sum]
  simp only [placeAverage_abs_log_abs, Finset.mul_sum]

theorem isEffectiveOfDegreeLE_torusLocalHeight {k : Type} [Field k] [NumberField k] (x : ι → k) :
    IsEffectiveOfDegreeLE (2 * ∑ l, absLogHeight₁ (x l)) (torusLocalHeight x) :=
  ⟨hasFiniteSupport_torusLocalHeight x, torusLocalHeight_nonneg x,
    (placeAverage_torusLocalHeight x).le⟩

theorem exists_truncatedCount_le_natAbs_ord_lt (x : ι → k) {N : ℕ} (pos : 0 < N) :
    ∃ T : Set (HeightOneSpectrum (𝓞 k)), T.Finite ∧
      N * truncatedCount T ≤ 2 * ∑ l, absLogHeight₁ (x l) ∧
      ∀ v ∉ T, ∀ l, (v.ord (x l)).natAbs < N := by
  have N_pos : (0 : ℝ) < N := mod_cast pos
  obtain ⟨T, finite, count_le, small⟩ :=
    exists_truncatedCount_le_lt_valueGroupStep (m := fun w ↦ (N : ℝ)⁻¹ * torusLocalHeight x w)
      fun w ↦ by positivity [torusLocalHeight_nonneg x w]
  rw [placeAverage_const_mul, placeAverage_torusLocalHeight, le_inv_mul_iff₀ N_pos] at count_le
  refine ⟨T, finite, count_le, fun v hv l ↦ Place.natAbs_ord_lt_of_abs_log_lt (w := .finite v) ?_⟩
  exact (abs_log_le_torusLocalHeight x _ l).trans_lt ((inv_mul_lt_iff₀ N_pos).1 (small v hv))

end NumberField
