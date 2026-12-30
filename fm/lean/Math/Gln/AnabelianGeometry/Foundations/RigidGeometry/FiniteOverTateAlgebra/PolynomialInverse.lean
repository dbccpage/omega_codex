import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FiniteOverTateAlgebra.SeriesEvaluation
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime]

theorem exists_norm_le_of_tendsto_zero_padicComplex {a : ℕ → ℂ_[l]} (ha : Tendsto a atTop (nhds 0)) : ∃ B, 0 ≤ B ∧ ∀ n, ‖a n‖ ≤ B := by
  obtain ⟨B, hB⟩ := (tendsto_zero_iff_norm_tendsto_zero.1 ha).bddAbove_range
  exact ⟨max B 0, le_max_right _ _, fun n => (hB ⟨n, rfl⟩).trans (le_max_left _ _)⟩

theorem tendsto_norm_mul_norm_cofinite {a b : ℕ → ℂ_[l]} (ha : Tendsto a atTop (nhds 0)) (hb : Tendsto b atTop (nhds 0)) :
    Tendsto (fun p : ℕ × ℕ => ‖a p.1‖ * ‖b p.2‖) cofinite (nhds 0) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_le_of_tendsto_zero_padicComplex ha
  obtain ⟨B, hB0, hB⟩ := exists_norm_le_of_tendsto_zero_padicComplex hb
  have ha' := tendsto_zero_iff_norm_tendsto_zero.1 ha
  have hb' := tendsto_zero_iff_norm_tendsto_zero.1 hb
  rw [← Nat.cofinite_eq_atTop] at ha' hb'
  rw [← Filter.coprod_cofinite]
  refine Tendsto.sup ?_ ?_
  · have h1 : Tendsto (fun p : ℕ × ℕ => ‖a p.1‖) (comap Prod.fst cofinite) (nhds 0) := ha'.comp tendsto_comap
    have h2 : Tendsto (fun p : ℕ × ℕ => ‖a p.1‖ * B) (comap Prod.fst cofinite) (nhds 0) := by
      simpa using h1.mul_const B
    exact squeeze_zero (fun p => by positivity) (fun p => mul_le_mul_of_nonneg_left (hB p.2) (norm_nonneg _)) h2
  · have h1 : Tendsto (fun p : ℕ × ℕ => ‖b p.2‖) (comap Prod.snd cofinite) (nhds 0) := hb'.comp tendsto_comap
    have h2 : Tendsto (fun p : ℕ × ℕ => A * ‖b p.2‖) (comap Prod.snd cofinite) (nhds 0) := by
      simpa using h1.const_mul A
    exact squeeze_zero (fun p => by positivity) (fun p => mul_le_mul_of_nonneg_right (hA p.1) (norm_nonneg _)) h2

variable {r : ℕ} {K : Type} [NormedCommRing K] (L : Lr r ℂ_[l] K) [IsUltrametricDist K] [CompleteSpace K]

theorem tateSeriesEval_mul (h1 : ‖(1 : K)‖ ≤ 1) {z : K} (hz : ‖z‖ ≤ 1) {f g : PowerSeries ℂ_[l]}
    (hf : Tendsto (fun n => PowerSeries.coeff n f) atTop (nhds 0))
    (hg : Tendsto (fun n => PowerSeries.coeff n g) atTop (nhds 0)) :
    TateSeriesEval L z (fun n => PowerSeries.coeff n f) * TateSeriesEval L z (fun n => PowerSeries.coeff n g) =
      TateSeriesEval L z (fun n => PowerSeries.coeff n (f * g)) := by
  unfold TateSeriesEval
  have hs1 := summable_const_mul_pow L h1 hz hf
  have hs2 := summable_const_mul_pow L h1 hz hg
  have hs12 : Summable fun p : ℕ × ℕ => (L.c (PowerSeries.coeff p.1 f) * z ^ p.1) * (L.c (PowerSeries.coeff p.2 g) * z ^ p.2) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    refine squeeze_zero_norm (fun p => ?_) (tendsto_norm_mul_norm_cofinite hf hg)
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul (norm_const_mul_pow_le L h1 hz (fun n => PowerSeries.coeff n f) p.1) (norm_const_mul_pow_le L h1 hz (fun n => PowerSeries.coeff n g) p.2) (norm_nonneg _) (norm_nonneg _)
  rw [hs1.tsum_mul_tsum_eq_tsum_sum_antidiagonal hs2 hs12]
  congr 1; funext n
  show _ = L.c (PowerSeries.coeff n (f * g)) * z ^ n
  rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [map_mul, ← hp, pow_add]; ring
end

section
variable {l : ℕ} [Fact l.Prime]

theorem inv_polynomial_coeff_mem_and_tendsto_zero (k : IntermediateField ℚ_[l] ℂ_[l]) (D : Polynomial ℂ_[l]) (hk : ∀ n, D.coeff n ∈ k)
    (h0 : ‖D.coeff 0 - 1‖ < 1) (hn : ∀ n, 1 ≤ n → ‖D.coeff n‖ < 1) :
    (D : PowerSeries ℂ_[l]) * (D : PowerSeries ℂ_[l])⁻¹ = 1 ∧
    (∀ n, PowerSeries.coeff n ((D : PowerSeries ℂ_[l])⁻¹) ∈ k) ∧
    (∀ n, ‖PowerSeries.coeff n ((D : PowerSeries ℂ_[l])⁻¹)‖ ≤ 1) ∧
    Tendsto (fun n => PowerSeries.coeff n ((D : PowerSeries ℂ_[l])⁻¹)) atTop (nhds 0) := by
  set φ : PowerSeries ℂ_[l] := (D : PowerSeries ℂ_[l]) with hφ
  have hc0 : PowerSeries.constantCoeff φ = D.coeff 0 := by
    rw [hφ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  have hn1 : ‖D.coeff 0‖ = 1 := by
    have : D.coeff 0 = 1 + (D.coeff 0 - 1) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simp; linarith)]
    simp; linarith
  have hD0 : D.coeff 0 ≠ 0 := fun h => by rw [h, norm_zero] at hn1; exact zero_ne_one hn1
  have hc0' : PowerSeries.constantCoeff φ ≠ 0 := by rw [hc0]; exact hD0
  refine ⟨PowerSeries.mul_inv_cancel φ hc0', ?_, ?_⟩
  · intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [PowerSeries.coeff_inv, hc0]
      split_ifs with h
      · exact inv_mem (hk 0)
      · refine mul_mem (neg_mem (inv_mem (hk 0))) (sum_mem fun x hx => ?_)
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        split_ifs with hx2
        · rw [hφ, Polynomial.coeff_coe]
          exact mul_mem (hk _) (ih _ hx2)
        · exact zero_mem _
  set m : ℕ := max D.natDegree 1 with hm
  have hm1 : 1 ≤ m := le_max_right _ _
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n, 1 ≤ n → ‖D.coeff n‖ ≤ ρ := by
    by_cases hS : (Finset.Icc 1 D.natDegree).Nonempty
    · obtain ⟨n0, hn0S, hmax⟩ := Finset.exists_max_image _ (fun n => ‖D.coeff n‖) hS
      rw [Finset.mem_Icc] at hn0S
      refine ⟨‖D.coeff n0‖, norm_nonneg _, hn n0 hn0S.1, fun n hn1 => ?_⟩
      by_cases hnd : n ≤ D.natDegree
      · exact hmax n (Finset.mem_Icc.2 ⟨hn1, hnd⟩)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; exact norm_nonneg _
    · refine ⟨0, le_rfl, zero_lt_one, fun n hn1 => ?_⟩
      have : D.natDegree < n := by
        by_contra hc; exact hS ⟨n, Finset.mem_Icc.2 ⟨hn1, by omega⟩⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt this, norm_zero]
  have hbd : ∀ n, ‖PowerSeries.coeff n φ⁻¹‖ ≤ ρ ^ (n / m) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [PowerSeries.coeff_inv, hc0]
      split_ifs with h
      · rw [h, norm_inv, hn1]; simp
      · rw [norm_mul, norm_neg, norm_inv, hn1, inv_one, one_mul]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        split_ifs with hx2
        · rw [hφ, Polynomial.coeff_coe, norm_mul]
          by_cases hxd : x.1 ≤ D.natDegree
          · have hx1 : 1 ≤ x.1 := by omega
            have hdiv : n / m ≤ x.2 / m + 1 := by
              have : n ≤ x.2 + m := by omega
              calc n / m ≤ (x.2 + m) / m := Nat.div_le_div_right this
                _ = x.2 / m + 1 := Nat.add_div_right _ (by omega)
            calc ‖D.coeff x.1‖ * ‖PowerSeries.coeff x.2 φ⁻¹‖ ≤ ρ * ρ ^ (x.2 / m) :=
                  mul_le_mul (hρ _ hx1) (ih _ hx2) (norm_nonneg _) hρ0
              _ = ρ ^ (x.2 / m + 1) := by ring
              _ ≤ ρ ^ (n / m) := pow_le_pow_of_le_one hρ0 hρ1.le hdiv
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]; positivity
        · rw [norm_zero]; positivity
  refine ⟨fun n => (hbd n).trans (pow_le_one₀ hρ0 hρ1.le), ?_⟩
  refine squeeze_zero_norm hbd ?_
  have hdt : Tendsto (fun n : ℕ => n / m) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun c => ⟨c * m, fun n hn => (Nat.le_div_iff_mul_le (by omega)).2 hn⟩
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp hdt
end
end PadicSections.G.LocalCurveModels
