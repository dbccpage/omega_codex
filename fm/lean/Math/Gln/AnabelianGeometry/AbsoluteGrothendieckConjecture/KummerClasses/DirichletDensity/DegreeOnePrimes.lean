import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.DirichletDensity.RationalPrimeBelow
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.DirichletDensity.PrimeZetaSum
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.DirichletDensity₂
open Filter Topology NumberField IsDedekindDomain NumberField.Set
noncomputable section

def th_B (K : Type) [Field K] [NumberField K] (S : Set ℕ) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v ∈ D1 K | Ideal.absNorm v.asIdeal ∉ S}

variable {K : Type} [Field K] [NumberField K]

theorem th_compl_le (S : Set ℕ) {s : ℝ} (hs : 1 < s) :
    primeIdealZetaSum (th_B K S)ᶜ s ≤
      (Module.finrank ℚ K : ℝ) * th_F Set.univ 2 + (Module.finrank ℚ K : ℝ) * th_F S s := by
  classical
  rw [primeIdealZetaSum_def,
    tsum_subtype (th_B K S)ᶜ (fun v => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))]
  refine Real.tsum_le_of_sum_le
    (fun v => Set.indicator_nonneg (fun _ _ => th_rpow_nonneg _ _) v) (fun u => ?_)
  simp only [Set.indicator_apply]
  rw [← Finset.sum_filter,
    ← Finset.sum_filter_add_sum_filter_not _ (fun v => (Ideal.absNorm v.asIdeal).Prime), add_comm]
  refine add_le_add ?_ ?_
  · exact th_sum_fib _ th_p (fun v => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))
      (fun n => ((n : ℕ) : ℝ) ^ (-(2 : ℝ))) Set.univ _ (fun _ _ => Set.mem_univ _)
      (fun v hv => th_nonprime_le v (Finset.mem_filter.mp hv).2 hs.le)
      (fun n => th_rpow_nonneg n 2) (summable_nat_rpow_neg one_lt_two) (fun n => th_fib n _)
  · refine th_sum_fib _ th_p (fun v => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))
      (fun n => ((n : ℕ) : ℝ) ^ (-s)) S _ (fun v hv => ?_) (fun v hv => ?_)
      (fun n => th_rpow_nonneg n s) (summable_nat_rpow_neg hs) (fun n => th_fib n _)
    · obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
      have hc : ¬ ((Ideal.absNorm v.asIdeal).Prime ∧ Ideal.absNorm v.asIdeal ∉ S) :=
        (Finset.mem_filter.mp hv1).2
      rw [← th_norm_prime v hv2]
      by_contra hn
      exact hc ⟨hv2, hn⟩
    · rw [th_norm_prime v (Finset.mem_filter.mp hv).2]

theorem th_compl_tendsto (S : Set ℕ) (hS : Thin S) :
    Tendsto (fun s => primeIdealZetaSum (th_B K S)ᶜ s / th_L s) (𝓝[>] 1) (𝓝 0) := by
  refine th_squeeze (Eventually.of_forall fun s => primeIdealZetaSum_nonneg _ s) ?_
    (g := fun s => (Module.finrank ℚ K : ℝ) * th_F Set.univ 2 +
      (Module.finrank ℚ K : ℝ) * th_F S s) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact th_compl_le S (Set.mem_Ioi.mp hs)
  · have h2 := (th_const_div ((Module.finrank ℚ K : ℝ) * th_F Set.univ 2)).add
      (hS.const_mul (Module.finrank ℚ K : ℝ))
    simp only [zero_add, mul_zero] at h2
    refine h2.congr fun s => ?_
    simp only [th_F, th_L]
    ring

theorem th_z1 (hZ : Z_Cut) : DegreeOnePrimesOffThinEstimate := by
  intro K _ _ S hS
  obtain ⟨hsum, hA⟩ := hZ K
  have hC := th_compl_tendsto (K := K) S hS
  have h := hA.sub hC
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have e := th_split (hsum s (Set.mem_Ioi.mp hs)) (th_B K S)
  change _ = primeIdealZetaSum (th_B K S) s / th_L s
  rw [← e, add_div]
  simp only [th_L]
  ring
