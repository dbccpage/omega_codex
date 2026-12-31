import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FormalArcs.ClosedUnitBall
import Gln.AnabelianGeometry.Foundations.Valuations.FormalArcs.RankOne

noncomputable section
open Classical Polynomial

namespace PadicSections.G.FunctionFieldLanglands.FrobeniusOnBase

open PadicSections.G.FunctionFieldLanglands.RankOneNormInvariance

variable {F : Type} [Field F]

theorem alg_C (c : F) : algebraMap F (LaurentSeriesAlgClosure F) c =
    algebraMap (LaurentSeries F) (LaurentSeriesAlgClosure F) ((PowerSeries.C c : PowerSeries F) : LaurentSeries F) := by
  rw [IsScalarTower.algebraMap_apply F (LaurentSeries F) (LaurentSeriesAlgClosure F)]
  congr 1

theorem norm_C_sub_lt (f : PowerSeries F) :
    ‖algebraMap F (LaurentSeriesAlgClosure F) (PowerSeries.constantCoeff f) -
      algebraMap (LaurentSeries F) (LaurentSeriesAlgClosure F) (f : LaurentSeries F)‖ < 1 := by
  rw [alg_C, ← map_sub, norm_alg, ← map_sub (HahnSeries.ofPowerSeries ℤ F), norm_coe_lt]
  simp

theorem resid_alg (w : LaurentSeriesAlgClosure F) (hw : ‖w‖ ≤ 1) :
    ∃ q : F[X], q ≠ 0 ∧ ‖aeval w q‖ < 1 := by
  have hint : IsIntegral (LaurentSeries F) w := Algebra.IsIntegral.isIntegral w
  set mp := minpoly (LaurentSeries F) w
  have hmon : mp.Monic := minpoly.monic hint
  have hsv : spectralValue mp ≤ 1 := hw
  have hco := (spectralValue_le_one_iff hmon).1 hsv
  have hf : ∀ n, ∃ f : PowerSeries F, (f : LaurentSeries F) = mp.coeff n := fun n => exists_coe _ (hco n)
  choose f hf using hf
  set d := mp.natDegree
  let q : F[X] := ∑ n ∈ Finset.range (d + 1), C (PowerSeries.constantCoeff (f n)) * X ^ n
  have hqd : q.coeff d = 1 := by
    simp only [q, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single d (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [if_true]
    have h1 : (f d : LaurentSeries F) = ((1 : PowerSeries F) : LaurentSeries F) := by
      rw [hf d, map_one]; exact hmon.coeff_natDegree
    have h2 : f d = 1 := HahnSeries.ofPowerSeries_injective h1
    rw [h2, map_one]
  refine ⟨q, fun h => by simp [h] at hqd, ?_⟩
  have h0 : aeval w mp = 0 := minpoly.aeval _ _
  have hsum : aeval w q = ∑ n ∈ Finset.range (d + 1),
      (algebraMap F (LaurentSeriesAlgClosure F) (PowerSeries.constantCoeff (f n)) -
        algebraMap (LaurentSeries F) (LaurentSeriesAlgClosure F) (mp.coeff n)) * w ^ n := by
    have e1 : aeval w mp = ∑ n ∈ Finset.range (d + 1),
        algebraMap (LaurentSeries F) (LaurentSeriesAlgClosure F) (mp.coeff n) * w ^ n := by
      rw [aeval_eq_sum_range]; simp [Algebra.smul_def]; rfl
    rw [← sub_zero (aeval w q), ← h0, e1]
    simp only [q, map_sum, map_mul, aeval_C, aeval_X_pow]
    rw [← Finset.sum_sub_distrib]
    simp only [sub_mul]
  rw [hsum]
  obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_range_add_one) (fun n => (algebraMap F (LaurentSeriesAlgClosure F) (PowerSeries.constantCoeff (f n)) -
        algebraMap (LaurentSeries F) (LaurentSeriesAlgClosure F) (mp.coeff n)) * w ^ n)
  refine lt_of_le_of_lt hle ?_
  rw [norm_mul, norm_pow]
  have := norm_C_sub_lt (f i)
  rw [hf i] at this
  calc _ ≤ ‖algebraMap F (LaurentSeriesAlgClosure F) (PowerSeries.constantCoeff (f i)) -
        algebraMap (LaurentSeries F) (LaurentSeriesAlgClosure F) (mp.coeff i)‖ * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) hw
    _ < 1 := by rw [mul_one]; exact this

theorem mem_max_iff (b : (ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F))) :
    b ∈ IsLocalRing.maximalIdeal (ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F)) ↔ ‖(b : LaurentSeriesAlgClosure F)‖ < 1 := by
  rw [ValuationSubring.valuation_lt_one_iff]
  exact PadicSections.G.FunctionFieldLanglands.RankOneValuationNorm.val_lt_one_iff _ (fun x : LaurentSeriesAlgClosure F => ‖x‖) (fun x => mem_closedUnitBallSubring_iff x)
    (fun x y => norm_mul x y) (fun x hx => norm_pos_iff.2 hx) norm_zero _ b.2

theorem frob_base (p m : ℕ) [Fact p.Prime] [CharP F p] (hF : ∀ a : F, a ^ (p ^ m) = a)
    (c : LaurentSeries F) (h : algebraMap (LaurentSeries F) (LaurentSeriesAlgClosure F) c ∈ (ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F))) :
    (⟨_, h⟩ : (ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F))) ^ (p ^ m) - ⟨_, h⟩ ∈
      IsLocalRing.maximalIdeal (ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F)) := by
  rw [mem_max_iff]
  have hc : ‖c‖ ≤ 1 := by rw [← norm_alg]; exact h
  obtain ⟨f, rfl⟩ := exists_coe c hc
  simp only [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow]
  rw [← map_pow, ← map_sub, norm_alg, ← map_pow, ← map_sub, norm_coe_lt, map_sub, map_pow, hF,
    sub_self]

end PadicSections.G.FunctionFieldLanglands.FrobeniusOnBase
