import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.HahnSeries.SphericalCompleteness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IntermediateStatements

namespace AbsoluteGrothendieck.WittFrames.NormedHahnSeries
noncomputable section
open HahnSeries Filter Topology

theorem completeSpace_of_sphericallyComplete (K : Type) [NormedField K] (h : IsSphericallyCompleteSeq K) : CompleteSpace K := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2 : ℝ) ^ n)
    (fun n => by positivity) ?_
  intro u hu
  have hr : Antitone (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    fun a b hab => pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  obtain ⟨y, hy⟩ := h u (fun n => (1 / 2 : ℝ) ^ n) hr (fun n => by
    rw [← dist_eq_norm]; exact (hu n (n + 1) n (Nat.le_succ n) le_rfl).le)
  refine ⟨y, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [norm_sub_rev]
  exact hy n

variable (k : Type) [Field k]

theorem res_lt (y : HahnSeries ℝ k) (hy : nv y ≤ 1) : nv (y - C (y.coeff 0)) < 1 := by
  have hy' : nv y ≤ Real.exp (-0) := by rw [neg_zero, Real.exp_zero]; exact hy
  have h0 := (hahnNorm_le_exp_neg_iff_coeff_eq_zero y 0).1 hy'
  refine hahnNorm_lt_one_of_coeff_eq_zero _ (fun γ hγ => ?_)
  rw [coeff_sub, coeff_C']
  rcases hγ.lt_or_eq with h | h
  · rw [if_neg h.ne, h0 γ h, sub_zero]
  · rw [if_pos h, h, sub_self]

@[instance_reducible]
def HahnSeriesNormedField : NontriviallyNormedField (HahnSeries ℝ k) :=
  { (av k).toNormedField with
    non_trivial := ⟨single (-1) 1, by
      show 1 < nv (single (-1 : ℝ) (1 : k))
      rw [hahnNorm_single, neg_neg]
      have h1 := Real.exp_lt_exp.2 (zero_lt_one' ℝ)
      rwa [Real.exp_zero] at h1⟩ }

theorem hahnSeriesFieldExistence_holds : HahnSeriesFieldExistence := by
  intro k _
  let _ := HahnSeriesNormedField k
  have sp : IsSphericallyCompleteSeq (HahnSeries ℝ k) := fun x r hr hx => sph x r hr hx
  refine ⟨HahnSeries ℝ k, HahnSeriesNormedField k,
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (fun x y => hahnNorm_add_le_max x y),
    completeSpace_of_sphericallyComplete _ sp, sp, ?_, C, fun a => hahnNorm_C_le_one a, ?_⟩
  · intro r hr
    refine ⟨single (-Real.log r) 1, ?_⟩
    show nv (single (-Real.log r) (1 : k)) = r
    rw [hahnNorm_single, neg_neg, Real.exp_log hr]
  · intro y hy
    exact ⟨y.coeff 0, res_lt k y hy⟩

end
end AbsoluteGrothendieck.WittFrames.NormedHahnSeries
