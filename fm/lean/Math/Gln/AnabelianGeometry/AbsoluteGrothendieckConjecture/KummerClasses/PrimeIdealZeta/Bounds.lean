import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.PrimeIdealZeta.UpperBound
import Gln.ForMathlib.Compatibility.MemLp
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.Z
open NumberField IsDedekindDomain Filter Topology
noncomputable section

variable (K : Type) [Field K] [NumberField K]

theorem z_C_nonneg :
    0 ≤ ∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ) :=
  tsum_nonneg fun _ ↦ by positivity

theorem z_one_le {s : ℝ} (hs : 1 < s) : 1 ≤ realDedekindZetaSum K s := by
  simpa using z_prod_le K hs ∅

theorem z_sq_sum_le {s : ℝ} (hs : 1 < s) (U : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ v ∈ U, ((Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) ^ 2 ≤
      ∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ) :=
  (Finset.sum_le_sum fun v _ ↦ z_sq_le K hs v).trans
    ((z_prime_summable K (by norm_num : (1 : ℝ) < 2)).sum_le_tsum _ (fun _ _ ↦ by positivity))

theorem z_upper {s : ℝ} (hs : 1 < s) :
    ∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) ≤
      Real.log (realDedekindZetaSum K s) +
        ∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ) := by
  refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun U ↦ ?_
  have hlog : ∑ v ∈ U, Real.log (1 + (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) ≤
      Real.log (realDedekindZetaSum K s) := by
    rw [← Real.log_prod (fun v _ ↦ by positivity)]
    exact Real.log_le_log (Finset.prod_pos fun v _ ↦ by positivity) (z_prod_le K hs U)
  have hpt : ∑ v ∈ U, ((Ideal.absNorm v.asIdeal : ℝ) ^ (-s) -
      ((Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) ^ 2) ≤
      ∑ v ∈ U, Real.log (1 + (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) :=
    Finset.sum_le_sum fun v _ ↦ z_log_ge (by positivity)
  rw [Finset.sum_sub_distrib] at hpt
  linarith [z_sq_sum_le K hs U]

theorem z_lower {s : ℝ} (hs : 1 < s) :
    Real.log (realDedekindZetaSum K s) ≤ ∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) +
      2 * ∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by linarith [z_one_le K hs])]
  refine realDedekindZetaSum_le_of_partial_sums K fun N ↦ (z_box K hs N).trans ?_
  refine (Finset.prod_le_prod₀ (fun v _ ↦ Finset.sum_nonneg fun k _ ↦ by positivity)
    (fun v _ ↦ z_geom_le (by positivity) (z_x_le K hs v) N)).trans ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := (z_prime_summable K hs).sum_le_tsum (z_ps K N) (fun _ _ ↦ by positivity)
  linarith [z_sq_sum_le K hs (z_ps K N)]

theorem z_L_tendsto : Tendsto (fun s : ℝ ↦ Real.log (1 / (s - 1))) (𝓝[>] 1) atTop := by
  have h : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 1) (𝓝 ((1 : ℝ) - 1)) :=
        ((continuous_sub_right (1 : ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using hs
  refine (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h)).congr fun s ↦ ?_
  simp [Function.comp_def, one_div]

end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.Z
