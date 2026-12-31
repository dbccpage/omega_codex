import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.PrimeIdealZeta.Bounds
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.Z
open NumberField IsDedekindDomain Filter Topology
noncomputable section

theorem z_main : Z_Cut := by
  intro K _ _
  refine ⟨fun s hs ↦ z_prime_summable K hs, ?_⟩
  have hL := z_L_tendsto
  have hA := ((z_tendsto K).log (dedekindZeta_residue_pos K).ne').div_atTop hL
  have hB : Tendsto (fun s : ℝ ↦
      (∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) -
        Real.log (realDedekindZetaSum K s)) / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 0) := by
    have hC := (tendsto_const_nhds (x := 2 * ∑' v : HeightOneSpectrum (𝓞 K),
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ))).div_atTop hL
    refine squeeze_zero_norm' ?_ hC
    filter_upwards [self_mem_nhdsWithin, hL.eventually_gt_atTop 0] with s hs hpos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    apply div_le_div_of_nonneg_right _ hpos.le
    rw [abs_le]
    constructor <;> linarith [z_upper K hs, z_lower K hs, z_C_nonneg K]
  have hsum := (tendsto_const_nhds (x := (1 : ℝ))).add (hA.add hB)
  rw [add_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hL.eventually_gt_atTop 0] with s hs hpos
  have hs1 : 0 < s - 1 := sub_pos.2 hs
  have hz : 0 < realDedekindZetaSum K s := by linarith [z_one_le K hs]
  have hP : Set.primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s =
      ∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := by
    rw [Set.primeIdealZetaSum_def]
    exact tsum_univ fun v : HeightOneSpectrum (𝓞 K) ↦ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)
  have hlog : Real.log (realDedekindZetaSum K s) =
      Real.log ((s - 1) * realDedekindZetaSum K s) + Real.log (1 / (s - 1)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [hP, hlog]
  field_simp
  ring

end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.Z
