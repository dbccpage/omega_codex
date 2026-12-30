import Gln.ForMathlib.NumberField.Approximation.Covering

open Module Function Real IsDedekindDomain

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] [HasBasesInIntervals K] {r : Place K → ℝ}

theorem exists_abs_sub_le_exp (hr : r.HasFiniteSupport) (mem : ∀ w, r w ∈ w.valueGroup)
    (volume : logDegreeRootDiscr K ≤ placeAverage r) {a : Place K → K}
    (finite : (Set.range a).Finite) : ∃ z : K, ∀ w : Place K, w.abs (z - a w) ≤ exp (r w) := by
  obtain ⟨n, steps, hn⟩ := exists_forall_eq_mul_valueGroupStep hr mem
  obtain ⟨b, hb⟩ : ∃ b, ∀ v, (Place.finite v).abs (b - a (.finite v)) ≤ exp (r (.finite v)) := by
    simpa only [hn, Place.abs_finite_le_exp_mul_valueGroupStep_iff] using!
      HeightOneSpectrum.exists_valuation_sub_le_of_finite_range steps
        (finite.subset (Set.range_comp_subset_range .finite a))
  obtain ⟨u, small, near⟩ := exists_abs_le_and_norm_sub_le hr mem volume
    (x := fun σ ↦ σ (a (.infinite (.mk σ)) - b)) (by simp [InfinitePlace.mk_conjugate_eq])
  refine ⟨b + u, Place.rec (fun w ↦ ?_) fun v ↦ ?_⟩
  · simpa [← w.norm_embedding_eq, sub_sub, norm_sub_rev] using near w.embedding
  · rw [add_sub_right_comm]
    exact (Place.isNonarchimedean_abs_finite v).abs_add_le (hb v) (small v)

theorem exists_ne_zero_abs_le_of_truncatedCount_le {f : Place K → ℝ}
    {T : Set (HeightOneSpectrum (𝓞 K))}
    (hT : T.Finite) (mem : ∀ v ∉ T, f (.finite v) ∈ (Place.finite v).valueGroup)
    (le : truncatedCount T + logDegreeRootDiscr K ≤ placeAverage f)
    (hf : HasFiniteSupport f := by fun_prop) : ∃ c : K, c ≠ 0 ∧ ∀ w, w.abs c ≤ exp (f w) := by
  have round (w : Place K) : ∃ a ∈ w.valueGroup, a ∈ Set.Icc (f w - w.valueGroupStep) (f w) ∧
      (f w ∈ w.valueGroup → a = f w) := w.exists_mem_valueGroup (f w)
  choose r r_mem near fixed using round
  have finite : HasFiniteSupport r := hf.subset fun w ↦ mt (by simp +contextual [fixed])
  let S := Place.finite '' T
  have step_finite : HasFiniteSupport (S.indicator Place.valueGroupStep) :=
    (hT.image _).subset Set.support_indicator_subset
  have le_r : ∀ w, f w - S.indicator Place.valueGroupStep w ≤ r w
    | .infinite w => by simpa [S] using (near (.infinite w)).1
    | .finite v =>
      by by_cases hv : v ∈ T <;> simp [S, hv, (near _).1, fixed, mem, -tsub_le_iff_right]
  have volume : logDegreeRootDiscr K ≤ placeAverage r := by
    grw [← placeAverage_mono le_r, placeAverage_sub, placeAverage_indicator_valueGroupStep]
    simpa [S, le_sub_iff_add_le'] using le
  obtain ⟨c, ne, abs_le⟩ := exists_ne_zero_abs_le_exp finite r_mem volume
  exact ⟨c, ne, fun w ↦ by grw [abs_le w, (near w).2]⟩

end NumberField
