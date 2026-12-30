import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.Weierstrass.NullSequences
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
  (C : PolarGapLaurentChart D ℂ_[l] K)

theorem powerSeriesEvalAt_mul [IsUltrametricDist K] [CompleteSpace K] {t : K} (ht : ‖t‖ ≤ 1) {f g : PowerSeries ℂ_[l]}
    (hf : Tendsto (fun n => PowerSeries.coeff n f) atTop (nhds 0))
    (hg : Tendsto (fun n => PowerSeries.coeff n g) atTop (nhds 0)) :
    PowerSeriesEvalAt C t (f * g) = PowerSeriesEvalAt C t f * PowerSeriesEvalAt C t g := by
  unfold PowerSeriesEvalAt
  have hs1 : Summable fun n => C.c (PowerSeries.coeff n f) * t ^ n := summable_const_coeff_mul_pow C ht hf
  have hs2 : Summable fun n => C.c (PowerSeries.coeff n g) * t ^ n := summable_const_coeff_mul_pow C ht hg
  have hs12 : Summable fun p : ℕ × ℕ => (C.c (PowerSeries.coeff p.1 f) * t ^ p.1) * (C.c (PowerSeries.coeff p.2 g) * t ^ p.2) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tendsto_mul_cofinite_zero (tendsto_const_coeff_mul_pow_zero C ht hf) (tendsto_const_coeff_mul_pow_zero C ht hg))
  rw [Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hs1 hs2 hs12]
  congr 1; funext n
  rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [map_mul, ← hp, pow_add]; ring

theorem powerSeriesEvalAt_add [IsUltrametricDist K] [CompleteSpace K] {t : K} (ht : ‖t‖ ≤ 1) {f g : PowerSeries ℂ_[l]}
    (hf : Tendsto (fun n => PowerSeries.coeff n f) atTop (nhds 0))
    (hg : Tendsto (fun n => PowerSeries.coeff n g) atTop (nhds 0)) :
    PowerSeriesEvalAt C t (f + g) = PowerSeriesEvalAt C t f + PowerSeriesEvalAt C t g := by
  unfold PowerSeriesEvalAt
  rw [← Summable.tsum_add (summable_const_coeff_mul_pow C ht hf) (summable_const_coeff_mul_pow C ht hg)]
  congr 1; funext n; rw [map_add, map_add, add_mul]

theorem powerSeriesEvalAt_coe_polynomial (t : K) (p : Polynomial ℂ_[l]) :
    PowerSeriesEvalAt C t (p : PowerSeries ℂ_[l]) = ∑ n ∈ Finset.range (p.natDegree + 1), C.c (p.coeff n) * t ^ n := by
  unfold PowerSeriesEvalAt
  rw [tsum_eq_sum (s := Finset.range (p.natDegree + 1)) (fun n hn => by
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hn; omega),
      map_zero, zero_mul])]
  exact Finset.sum_congr rfl (fun n _ => by rw [Polynomial.coeff_coe])

theorem powerSeriesEvalAt_one (t : K) : PowerSeriesEvalAt C t 1 = 1 := by
  have := powerSeriesEvalAt_coe_polynomial C t 1
  rw [Polynomial.coe_one] at this
  rw [this, Polynomial.natDegree_one]; simp

theorem isClosed_affinoid_A : IsClosed (C.A : Set K) := by
  have hc : Continuous C.a := AddMonoidHomClass.continuous_of_bound C.a 1 (fun x => by rw [one_mul]; exact (C.sp x).2.1)
  have : (C.A : Set K) = {x | C.a x = x} := Set.ext fun x => (C.sp x).2.2.2.1
  rw [this]; exact isClosed_eq hc continuous_id

theorem const_mem_A (s : ℂ_[l]) : C.c s ∈ C.A := by
  refine (C.ft _).1.2 (fun j n => ?_)
  have h0 : (fun p : PolarIndex r => po (C.co (C.c s)) p * C.ι (D.a p j n)) = fun _ => 0 := by
    funext p; unfold po; rw [C.cs, if_neg (by omega), zero_mul]
  rw [h0, C.cs, C.cs]
  split_ifs <;> simp_all

theorem powerSeriesEvalAt_mem_A [IsUltrametricDist K] [CompleteSpace K] {t : K} (ht : ‖t‖ ≤ 1) (htA : t ∈ C.A)
    {f : PowerSeries ℂ_[l]} (hf : Tendsto (fun n => PowerSeries.coeff n f) atTop (nhds 0)) :
    PowerSeriesEvalAt C t f ∈ C.A :=
  (isClosed_affinoid_A C).mem_of_tendsto (summable_const_coeff_mul_pow C ht hf).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N => sum_mem (fun n _ => C.A.mul_mem (const_mem_A C _) (C.A.pow_mem htA n)))
end
end PadicSections.G.LocalCurveModels
