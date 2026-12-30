import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.Weierstrass.WeakPreparation
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
  (C : PolarGapLaurentChart D ℂ_[l] K)

def PowerSeriesEvalAt (t : K) (f : PowerSeries ℂ_[l]) : K := ∑' n, C.c (PowerSeries.coeff n f) * t ^ n

theorem norm_const_le_norm (s : ℂ_[l]) : ‖C.c s‖ ≤ ‖s‖ :=
  (C.nr _ _ (norm_nonneg s)).2 (fun j i => by rw [C.cs]; split_ifs <;> simp)

theorem norm_pow_le_one_of_le_one (h1 : ‖(1 : K)‖ ≤ 1) {t : K} (ht : ‖t‖ ≤ 1) (n : ℕ) : ‖t ^ n‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; rw [pow_zero]; exact h1
  · exact (norm_pow_le' t h).trans (pow_le_one₀ (norm_nonneg _) ht)

theorem norm_const_coeff_mul_pow_le {t : K} (ht : ‖t‖ ≤ 1) (f : PowerSeries ℂ_[l]) (n : ℕ) :
    ‖C.c (PowerSeries.coeff n f) * t ^ n‖ ≤ ‖PowerSeries.coeff n f‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul (norm_const_le_norm C _) (norm_pow_le_one_of_le_one C.toCe.um.2.2.1 ht n) (norm_nonneg _)
    (norm_nonneg _)).trans (by rw [mul_one]))

theorem tendsto_const_coeff_mul_pow_zero {t : K} (ht : ‖t‖ ≤ 1) {f : PowerSeries ℂ_[l]}
    (hf : Tendsto (fun n => PowerSeries.coeff n f) atTop (nhds 0)) :
    Tendsto (fun n => C.c (PowerSeries.coeff n f) * t ^ n) atTop (nhds 0) :=
  squeeze_zero_norm (norm_const_coeff_mul_pow_le C ht f) (tendsto_zero_iff_norm_tendsto_zero.1 hf)

theorem summable_const_coeff_mul_pow [IsUltrametricDist K] [CompleteSpace K] {t : K} (ht : ‖t‖ ≤ 1) {f : PowerSeries ℂ_[l]}
    (hf : Tendsto (fun n => PowerSeries.coeff n f) atTop (nhds 0)) :
    Summable fun n => C.c (PowerSeries.coeff n f) * t ^ n :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (by rw [Nat.cofinite_eq_atTop]; exact tendsto_const_coeff_mul_pow_zero C ht hf)

theorem norm_powerSeriesEvalAt_le [IsUltrametricDist K] {t : K} (ht : ‖t‖ ≤ 1) (f : PowerSeries ℂ_[l]) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ n, ‖PowerSeries.coeff n f‖ ≤ B) : ‖PowerSeriesEvalAt C t f‖ ≤ B :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hB0 (fun n => (norm_const_coeff_mul_pow_le C ht f n).trans (hB n))

theorem exists_norm_bound_of_tendsto_zero {a : ℕ → K} (ha : Tendsto a atTop (nhds 0)) : ∃ A : ℝ, 0 ≤ A ∧ ∀ n, ‖a n‖ ≤ A := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ha 1 one_pos
  refine ⟨1 + ∑ n ∈ Finset.range N, ‖a n‖, by positivity, fun n => ?_⟩
  by_cases hn : n < N
  · have := Finset.single_le_sum (f := fun n => ‖a n‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 hn)
    linarith
  · have h1 := hN n (by omega)
    rw [dist_zero_right] at h1
    have : 0 ≤ ∑ n ∈ Finset.range N, ‖a n‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    linarith

theorem tendsto_mul_cofinite_zero {a b : ℕ → K} (ha : Tendsto a atTop (nhds 0)) (hb : Tendsto b atTop (nhds 0)) :
    Tendsto (fun p : ℕ × ℕ => a p.1 * b p.2) cofinite (nhds 0) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_bound_of_tendsto_zero ha
  obtain ⟨Bb, hB0, hB⟩ := exists_norm_bound_of_tendsto_zero hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 ha (ε / (Bb + 1)) (by positivity)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hb (ε / (A + 1)) (by positivity)
  rw [Filter.eventually_cofinite]
  refine (Finset.finite_toSet (Finset.range N1 ×ˢ Finset.range N2)).subset (fun p hp => ?_)
  simp only [Set.mem_setOf_eq, dist_zero_right, not_lt] at hp
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  by_contra hc
  have hle := norm_mul_le (a p.1) (b p.2)
  rcases not_and_or.1 hc with h | h
  · have h1 := hN1 p.1 (by omega)
    rw [dist_zero_right] at h1
    have : ‖a p.1‖ * ‖b p.2‖ < ε := by
      calc ‖a p.1‖ * ‖b p.2‖ ≤ (ε / (Bb + 1)) * Bb := mul_le_mul h1.le (hB _) (norm_nonneg _) (by positivity)
        _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  · have h1 := hN2 p.2 (by omega)
    rw [dist_zero_right] at h1
    have : ‖a p.1‖ * ‖b p.2‖ < ε := by
      calc ‖a p.1‖ * ‖b p.2‖ ≤ A * (ε / (A + 1)) := mul_le_mul (hA _) h1.le (norm_nonneg _) hA0
        _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith

end
end PadicSections.G.LocalCurveModels
