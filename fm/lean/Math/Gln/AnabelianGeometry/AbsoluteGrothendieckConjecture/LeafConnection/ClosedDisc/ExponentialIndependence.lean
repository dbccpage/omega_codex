import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.ExponentialIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.FractionFieldNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ExponentialIndependence.FactorialNorms

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.ClosedDiscInduction
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m : ℕ}

def expConvergenceDisc (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] (ρ : ℝ)
    (hρ : 0 ≤ ρ) : AddSubgroup CC where
  carrier := {c | ρ * ‖c‖ < expConvergenceRadius p}
  zero_mem' := by
    have h : 0 < expConvergenceRadius p := padicExpRadius_pos
    simpa using h
  neg_mem' := fun {c} hc => by simpa using hc
  add_mem' := fun {a b} ha hb => by
    have h := mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max a b) hρ
    rw [mul_max_of_nonneg _ _ hρ] at h
    exact h.trans_lt (max_lt ha hb)

theorem exists_representative_expConvergenceDisc (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ q : CC → CC, (∀ c, ρ * ‖c - q c‖ < expConvergenceRadius p) ∧
    ∀ c c', ρ * ‖c - c'‖ < expConvergenceRadius p → q c = q c' := by
  refine ⟨fun c => (QuotientAddGroup.mk c : CC ⧸ expConvergenceDisc p CC ρ hρ).out, fun c => ?_, fun c c' h => ?_⟩
  · have h1 := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (QuotientAddGroup.mk c : CC ⧸ expConvergenceDisc p CC ρ hρ))
    rw [neg_add_eq_sub] at h1
    exact h1
  · have h1 : (QuotientAddGroup.mk c' : CC ⧸ expConvergenceDisc p CC ρ hρ) = QuotientAddGroup.mk c :=
      QuotientAddGroup.eq.2 (by rw [neg_add_eq_sub]; exact h)
    simp only [h1]

theorem eq_zero_of_sum_exp_mul_eq_zero (hL : extendsPadicNorm CC p) {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 < r i) {ι : Type} (T : Finset ι)
    (y : ι → Fin (m + 1) → CC) (g : ι → PS m CC) (hg : ∀ a ∈ T, MvPowerSeries.IsRestricted r (g a))
    (hy : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ i, expConvergenceRadius p < r i * ‖y a i - y b i‖)
    (h0 : ∑ a ∈ T, ex (y a) * g a = 0) : ∀ a ∈ T, g a = 0 := by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  have hev : ∀ᶠ l : ℝ in 𝓝[<] 1, ∀ a ∈ T, ∀ b ∈ T, ∀ i, expConvergenceRadius p < r i * ‖y a i - y b i‖ →
      expConvergenceRadius p < l * r i * ‖y a i - y b i‖ := by
    rw [Filter.eventually_all_finset]
    intro a _
    rw [Filter.eventually_all_finset]
    intro b _
    rw [Filter.eventually_all]
    intro i
    by_cases h : expConvergenceRadius p < r i * ‖y a i - y b i‖
    · have hc : Tendsto (fun l : ℝ => l * r i * ‖y a i - y b i‖) (𝓝 1) (𝓝 (1 * r i * ‖y a i - y b i‖)) :=
        ((continuous_id.mul continuous_const).mul continuous_const).tendsto 1
      rw [one_mul] at hc
      exact ((hc.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds).mono fun l hl _ => hl
    · exact Eventually.of_forall fun l hl => absurd hl h
  obtain ⟨l, hl, hl0, hl1⟩ := (hev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hr' : ∀ i, 0 < l * r i := fun i => mul_pos hl0 (hr i)
  have hle : ∀ i, l * r i ≤ r i := fun i => mul_le_of_le_one_left (hr i).le hl1.le
  choose q hq1 hq2 using fun i => exists_representative_expConvergenceDisc (p := p) (CC := CC) (l * r i) (hr' i).le
  have hgt : ∀ a ∈ T, ∀ b ∈ T, ∀ i, expConvergenceRadius p ≤ l * r i * ‖y a i - y b i‖ →
      expConvergenceRadius p < l * r i * ‖q i (y a i) - q i (y b i)‖ := by
    intro a ha b hb i h
    have h1 : expConvergenceRadius p < l * r i * ‖y a i - y b i‖ := by
      refine hl a ha b hb i ?_
      have h2 : 0 < r i * ‖y a i - y b i‖ := by
        by_contra h3
        rw [mul_assoc] at h
        nlinarith
      rw [mul_assoc] at h
      nlinarith
    by_contra h2
    have e : y a i - y b i = (y a i - q i (y a i)) + ((q i (y a i) - q i (y b i)) + -(y b i - q i (y b i))) := by
      ring
    have h3 := mul_le_mul_of_nonneg_left ((IsUltrametricDist.norm_add_le_max (y a i - q i (y a i))
      ((q i (y a i) - q i (y b i)) + -(y b i - q i (y b i)))).trans
      (max_le_max le_rfl (IsUltrametricDist.norm_add_le_max _ _))) (hr' i).le
    rw [← e, mul_max_of_nonneg _ _ (hr' i).le, mul_max_of_nonneg _ _ (hr' i).le, norm_neg] at h3
    exact absurd (h3.trans (max_le (hq1 i _).le (max_le (not_lt.1 h2) (hq1 i _).le))) (not_le.2 h1)
  have key := eq_zero_of_sum_expSeries_mul_eq_zero (r := fun i => l * r i) hL hr' T (fun a i => q i (y a i))
    (fun a => ex (fun i => y a i - q i (y a i)) * g a) (fun a ha => ?_) (fun i a ha b hb h => ?_)
    (fun a ha b hb h => ?_) ?_
  · exact fun a ha => (mul_eq_zero.1 (key a ha)).resolve_left (expSeries_ne_zero₂ _)
  · obtain ⟨K, -, hK⟩ := Le_of_restr (hg a ha)
    exact (gaussLe_mul (fun i => (hr' i).le) (gaussLe_expSeries_one hL (fun i => (hr' i).le) fun i => hq1 i _)
      (Le_mono_r (fun i => (hr' i).le) hle hK)).1
  · exact hgt a ha b hb i (not_lt.1 fun h' => h (hq2 i _ _ h'))
  · by_contra hab
    obtain ⟨i, hi⟩ := hy a ha b hb hab
    have h1 := hgt a ha b hb i (hl a ha b hb i hi).le
    rw [show q i (y a i) = q i (y b i) from congrFun h i, sub_self, norm_zero, mul_zero] at h1
    exact absurd h1 (not_lt.2 hom.le)
  · rw [← h0]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, ← expSeries_add]
    congr 2
    funext i
    simp

theorem extendsPadicNorm_of_norm_prime₂ (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) : extendsPadicNorm CC p :=
  AbsoluteGrothendieck.LeafBundles.ClassDecomposition.extendsPadicNorm_of_norm_prime Fact.out hp

theorem exists_polydiscBound_exp_sub_one_lt_one (hL : extendsPadicNorm CC p) {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r i)
    {y : Fin (m + 1) → CC} (hy : ∀ i, r i * ‖y i‖ < expConvergenceRadius p) : ∃ θ, θ < 1 ∧ HasGaussNormLe r (ex y - 1) θ := by
  obtain ⟨Q, h0, h1, hQ⟩ := exists_lt_one_le_mul_expConvergenceRadius hr hy
  exact ⟨Q, h1, Le_ex_sub_one hL hr h0 h1 hQ⟩

theorem functionsDirectSumDecomposition_holds₃ (p : ℕ) [Fact p.Prime] : IndependenceStatement p := by
  intro CC _ _ _ _ _ m r hp hr
  have hL := extendsPadicNorm_of_norm_prime₂ hp
  exact ⟨fun y hy => ⟨gaussLe_expSeries_one hL (fun i => (hr i).1.le) hy, exists_polydiscBound_exp_sub_one_lt_one hL (fun i => (hr i).1.le) hy⟩,
    fun ι T y g hg hy h0 => eq_zero_of_sum_exp_mul_eq_zero hL (fun i => (hr i).1) T y g hg hy h0⟩

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.ClosedDiscInduction
