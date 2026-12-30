import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ComponentNorms.HolomorphicParts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Completeness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.FractionFieldNorm
import Mathlib.RingTheory.MvPowerSeries.PiTopology

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigenvectorExpansion
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries Filter Topology
open scoped MvPowerSeries.WithPiTopology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CharZero CC] [CompleteSpace CC] {m h : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}

theorem exists_holomorphic_hasSum_of_tendsto_zero (G : Rg β r) (F : ℕ → PS m CC) (b : ℕ → ℝ) (hb0 : ∀ d, 0 ≤ b d) (hF : ∀ d, HLe β r (F d) (b d))
    (hb : Tendsto b atTop (𝓝 0)) {B : ℝ} (hbB : ∀ d, b d ≤ B) : ∃ g, HLe β r g B ∧ HasSum F g := by
  obtain ⟨Ξ, hS⟩ := sys_exists G
  choose u hu hub using fun d => exists_components_normLe_of_holomorphicNormLe G hS (hb0 d) (hF d)
  choose g hg hgs using fun a => exists_gaussLe_hasSum_coeff (additiveBoundedGenericRadii_forall_pos G) (fun d => u d a) b (fun d => hub d a)
    (by rwa [Nat.cofinite_eq_atTop]) ((hb0 0).trans (hbB 0)) hbB
  refine ⟨∑ a ∈ Fintype.piFinset Ξ, br β a * g a, ⟨_, g, rfl, fun a _ => hg a⟩, ?_⟩
  have := hasSum_sum (s := Fintype.piFinset Ξ) fun a _ =>
    (WithPiTopology.hasSum_iff_hasSum_coeff.mpr (hgs a)).mul_left (br β a)
  simpa only [← hu] using this

theorem tendsto_zero_of_holomorphic_bound (G : Rg β r) (F : ℕ → PS m CC) (b : ℕ → ℝ) (hb0 : ∀ d, 0 ≤ b d) (hF : ∀ d, HLe β r (F d) (b d))
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto F atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hb.bddAbove_range
  obtain ⟨g, -, hg⟩ := exists_holomorphic_hasSum_of_tendsto_zero G F b hb0 hF hb (B := B) fun d => hB ⟨d, rfl⟩
  exact hg.summable.tendsto_atTop_zero

theorem exists_holomorphic_limit (G : Rg β r) (f : ℕ → PS m CC) (b : ℕ → ℝ) (hb0 : ∀ d, 0 ≤ b d)
    (hF : ∀ d, HLe β r (f (d + 1) - f d) (b d)) (hb : Tendsto b atTop (𝓝 0)) {K : ℝ} (hK : 0 < K)
    (hf : ∀ᶠ n in atTop, HLe β r (f n) K) : ∃ g, HLe β r g K ∧ Tendsto f atTop (𝓝 g) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.and (hb.eventually (ge_mem_nhds hK)))
  obtain ⟨g, h1, h2⟩ := exists_holomorphic_hasSum_of_tendsto_zero G (fun d => f (d + 1 + N) - f (d + N)) (fun d => b (d + N)) (fun d => hb0 _)
    (fun d => by rw [add_right_comm]; exact hF _) ((tendsto_add_atTop_iff_nat N).mpr hb) (B := K)
    fun d => (hN _ (Nat.le_add_left _ _)).2
  refine ⟨g + f N, by simpa using HLe_add (additiveBoundedGenericRadii_forall_nonneg G) h1 (hN N le_rfl).1, (tendsto_add_atTop_iff_nat N).mp ?_⟩
  have h3 := h2.tendsto_sum_nat.add_const (f N)
  simpa only [Finset.sum_range_sub fun d => f (d + N), zero_add, sub_add_cancel] using h3

theorem exists_holomorphic_hasSum_exp_series (G : Rg β r) {μ K : ℝ} (hμ : 0 < μ) (hK : 0 ≤ K) (hom : μ * r 0 < expConvergenceRadius p) (σ : CC) (hσ : ‖σ‖ = 1)
    (y : ℕ → PS m CC) (hy : ∀ k, HLe β r (y k) (K * μ ^ k)) :
    ∃ g, HLe β r g K ∧ HasSum (fun k : ℕ => C (σ ^ k / (k.factorial : CC)) * (X 0 ^ k * y k)) g := by
  have ho : 0 < expConvergenceRadius p := padicExpRadius_pos
  have h0 : 0 ≤ μ * r 0 / expConvergenceRadius p := div_nonneg (mul_nonneg hμ.le (additiveBoundedGenericRadii_forall_nonneg G 0)) ho.le
  have h1 : μ * r 0 / expConvergenceRadius p < 1 := (div_lt_one ho).mpr hom
  refine exists_holomorphic_hasSum_of_tendsto_zero G _ (fun k => K * (μ * r 0 / expConvergenceRadius p) ^ k) (fun k => mul_nonneg hK (pow_nonneg h0 k)) (fun k => ?_)
    ?_ fun k => mul_le_of_le_one_right hK (pow_le_one₀ h0 h1.le)
  · refine HLe_mono (HLe_C_mul (additiveBoundedGenericRadii_forall_nonneg G) _ (HLe_X_pow_mul (additiveBoundedGenericRadii_forall_nonneg G) 0 k (hy k))) ?_
    have h2 : ‖σ ^ k / (k.factorial : CC)‖ ≤ (‖σ‖ / expConvergenceRadius p) ^ k := norm_pow_div_factorial_le_div_radius_pow₂ (extendsPadicNorm_of_norm_prime_eq_inv G.np) σ k
    have h3 := additiveBoundedGenericRadii_forall_nonneg G 0
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
    rw [hσ]; ring
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul K

omit [IsUltrametricDist CC] [CharZero CC] [CompleteSpace CC] in
theorem X_tend (y : ℕ → PS m CC) : Tendsto (fun n => X 0 ^ n * y n) atTop (𝓝 0) := by
  refine (WithPiTopology.tendsto_iff_coeff_tendsto _ _ _).mpr fun I => tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_gt_atTop (I 0)] with n hn
  rw [map_zero]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) I hn

omit [IsUltrametricDist CC] [CharZero CC] [CompleteSpace CC] in
theorem continuous_Eu (w : Fin (m + 1) → ℤ) : Continuous (WeightedEulerOperator w : PS m CC → PS m CC) :=
  continuous_pi fun I => continuous_const.mul (WithPiTopology.continuous_coeff CC I)

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.EigenvectorExpansion
