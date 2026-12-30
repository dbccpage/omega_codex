import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.ClosedDiscConvergence

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {r : ℝ} {f g : PowerSeries CC}

def discGaussNorm₂ (r : ℝ) (f : PowerSeries CC) : ℝ := ⨆ n : ℕ, ‖PowerSeries.coeff n f‖ * r ^ n

theorem le_discGaussNorm (h : Conv r f) (n : ℕ) : ‖PowerSeries.coeff n f‖ * r ^ n ≤ discGaussNorm₂ r f :=
  le_ciSup h.bddAbove_range n
theorem discGaussNorm_le {b : ℝ} (hb : 0 ≤ b) (h : ∀ n, ‖PowerSeries.coeff n f‖ * r ^ n ≤ b) : discGaussNorm₂ r f ≤ b :=
  Real.iSup_le h hb
theorem discGaussNorm_nonneg₂ (hr : 0 ≤ r) (f : PowerSeries CC) : 0 ≤ discGaussNorm₂ r f :=
  Real.iSup_nonneg fun n => by positivity
theorem discGaussNorm_zero : discGaussNorm₂ r (0 : PowerSeries CC) = 0 := by simp [discGaussNorm₂]

theorem discGaussNorm_add_le_max₂ (hr : 0 ≤ r) (hf : Conv r f) (hg : Conv r g) :
    discGaussNorm₂ r (f + g) ≤ max (discGaussNorm₂ r f) (discGaussNorm₂ r g) := by
  refine discGaussNorm_le ((discGaussNorm_nonneg₂ hr f).trans (le_max_left _ _)) fun n => ?_
  rw [map_add]
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (pow_nonneg hr n)).trans ?_
  rw [max_mul_of_nonneg _ _ (pow_nonneg hr n)]
  exact max_le_max (le_discGaussNorm hf n) (le_discGaussNorm hg n)

theorem discGaussNorm_sum_le₂ {ι : Type*} (hr : 0 < r) {b : ℝ} (hb : 0 ≤ b) (s : Finset ι) (u : ι → PowerSeries CC)
    (h : ∀ i ∈ s, Conv r (u i) ∧ discGaussNorm₂ r (u i) ≤ b) : discGaussNorm₂ r (∑ i ∈ s, u i) ≤ b := by
  refine discGaussNorm_le hb fun n => ?_
  have hrn := pow_pos hr n
  rw [map_sum, ← le_div_iff₀ hrn]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
  rw [le_div_iff₀ hrn]
  exact (le_discGaussNorm (h i hi).1 n).trans (h i hi).2

theorem discGaussNorm_C_mul (hr : 0 ≤ r) (c : CC) (f : PowerSeries CC) :
    discGaussNorm₂ r (PowerSeries.C c * f) = ‖c‖ * discGaussNorm₂ r f := by
  unfold discGaussNorm₂
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
  congr 1; funext n
  rw [PowerSeries.coeff_C_mul, norm_mul, mul_assoc]

theorem discGaussNorm_mul_le₂ (hr : 0 ≤ r) (hf : Conv r f) (hg : Conv r g) :
    discGaussNorm₂ r (f * g) ≤ discGaussNorm₂ r f * discGaussNorm₂ r g := by
  refine discGaussNorm_le (mul_nonneg (discGaussNorm_nonneg₂ hr f) (discGaussNorm_nonneg₂ hr g)) fun n => ?_
  rw [PowerSeries.coeff_mul]
  obtain ⟨q, hq, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (t := Finset.HasAntidiagonal.antidiagonal n) ⟨(0, n), by simp⟩
    (fun q : ℕ × ℕ => PowerSeries.coeff q.1 f * PowerSeries.coeff q.2 g)
  refine (mul_le_mul_of_nonneg_right hle (pow_nonneg hr n)).trans ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hq, norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (le_discGaussNorm hf _) (le_discGaussNorm hg _) (by positivity) (discGaussNorm_nonneg₂ hr f)

theorem exists_least_eq_discGaussNorm (hr : 0 < r) (hf : Conv r f) (hf0 : f ≠ 0) : ∃ i, ‖PowerSeries.coeff i f‖ * r ^ i = discGaussNorm₂ r f ∧
    ∀ a < i, ‖PowerSeries.coeff a f‖ * r ^ a < discGaussNorm₂ r f := by
  classical
  obtain ⟨n0, hn0⟩ : ∃ n, PowerSeries.coeff n f ≠ 0 := by
    by_contra hc; push_neg at hc; exact hf0 (PowerSeries.ext fun n => by simpa using hc n)
  have hw0 : 0 < ‖PowerSeries.coeff n0 f‖ * r ^ n0 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.eventually (gt_mem_nhds hw0))
  have hn0N : n0 < N := by
    by_contra hc; exact lt_irrefl _ (hN n0 (by omega))
  obtain ⟨m, hm, hmax⟩ := (Finset.range N).exists_max_image (fun n => ‖PowerSeries.coeff n f‖ * r ^ n)
    ⟨n0, Finset.mem_range.mpr hn0N⟩
  have hall : ∀ n, ‖PowerSeries.coeff n f‖ * r ^ n ≤ ‖PowerSeries.coeff m f‖ * r ^ m := by
    intro n
    by_cases hn : n < N
    · exact hmax n (Finset.mem_range.mpr hn)
    · exact (hN n (by omega)).le.trans (hmax n0 (Finset.mem_range.mpr hn0N))
  have heq : ‖PowerSeries.coeff m f‖ * r ^ m = discGaussNorm₂ r f :=
    le_antisymm (le_discGaussNorm hf m) (discGaussNorm_le (by positivity) hall)
  have hex : ∃ i, ‖PowerSeries.coeff i f‖ * r ^ i = discGaussNorm₂ r f := ⟨m, heq⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun a ha => ?_⟩
  exact lt_of_le_of_ne (le_discGaussNorm hf a) (Nat.find_min hex ha)

theorem discGaussNorm_pos (hr : 0 < r) (hf : Conv r f) (hf0 : f ≠ 0) : 0 < discGaussNorm₂ r f := by
  obtain ⟨n0, hn0⟩ : ∃ n, PowerSeries.coeff n f ≠ 0 := by
    by_contra hc; push_neg at hc; exact hf0 (PowerSeries.ext fun n => by simpa using hc n)
  exact lt_of_lt_of_le (by positivity) (le_discGaussNorm hf n0)
end
end AbsoluteGrothendieck.W71.Fn
