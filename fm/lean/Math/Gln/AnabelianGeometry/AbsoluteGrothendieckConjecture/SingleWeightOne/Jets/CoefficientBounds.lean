import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.DividedDifferences

namespace AbsoluteGrothendieck.MultivariableSenOperator.J

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ} {r : ℝ}
  {φ : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]}

theorem X_mem_tateAlgebraEqualRadius₃ (r : ℝ) (i : Fin g) :
    (X i : MvPowerSeries (Fin g) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] g r := by
  show MvPowerSeries.IsRestricted _ _
  rw [X_def]; exact MvPowerSeries.isRestricted_monomial _ _ _

theorem C_mem_tateAlgebraEqualRadius₅ (r : ℝ) (c : ℂ_[p]) :
    (C c : MvPowerSeries (Fin g) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] g r :=
  MvPowerSeries.isRestricted_C _ c

theorem map_zero_of_powerSeriesMapHypotheses (hφ : PowerSeriesMapHypotheses r φ) : φ 0 = 0 := by
  have h := hφ.map_C 0
  rwa [map_zero] at h

theorem map_sub_of_powerSeriesMapHypotheses (hφ : PowerSeriesMapHypotheses r φ) {f f' : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (hf' : f' ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    φ (f - f') = φ f - φ f' := by
  have h := hφ.add (f - f') (sub_mem hf hf') f' hf'
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem map_sum_of_powerSeriesMapHypotheses (hφ : PowerSeriesMapHypotheses r φ) {ι : Type*} (s : Finset ι)
    (F : ι → MvPowerSeries (Fin g) ℂ_[p]) (hF : ∀ i ∈ s, F i ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    φ (∑ i ∈ s, F i) = ∑ i ∈ s, φ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact map_zero_of_powerSeriesMapHypotheses hφ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hφ.add _ (hF a (Finset.mem_insert_self a s)) _
        (Subring.sum_mem _ fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

theorem eq_zero_of_multiIndexTotalDegree_eq_zero {J : Fin g →₀ ℕ} (h : multiIndexTotalDegree J = 0) : J = 0 := by
  unfold multiIndexTotalDegree at h
  rw [Finsupp.sum, Finset.sum_eq_zero_iff] at h
  ext i
  by_cases hi : i ∈ J.support
  · exact h i hi
  · exact Finsupp.notMem_support_iff.1 hi

theorem coeff_bound_aux (hφ : PowerSeriesMapHypotheses r φ) (d : ℕ) :
    ∃ B : (Fin g →₀ ℕ) → ℝ, (∀ J, 0 ≤ B J) ∧ ∀ J, multiIndexTotalDegree J ≤ d →
      ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, ‖coeff J (φ f)‖ ≤ B J * polyradiusGaussNorm (fun _ => r) f := by
  classical
  induction d with
  | zero =>
    refine ⟨fun _ => 1, fun _ => zero_le_one, fun J hJ f hf => ?_⟩
    rw [eq_zero_of_multiIndexTotalDegree_eq_zero (Nat.le_zero.1 hJ), one_mul, coeff_zero_eq_constantCoeff_apply]
    exact hφ.const_le f hf
  | succ d ih =>
    obtain ⟨B, hB0, hB⟩ := ih
    set z : Fin g → ℂ_[p] := fun i => constantCoeff (φ (X i)) with hz
    set B' : (Fin g →₀ ℕ) → ℝ := fun J => if multiIndexTotalDegree J ≤ d then B J else
      ∑ i, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal J, ‖coeff q.1 (φ (X i) - C (z i))‖ * (B q.2 * r⁻¹)
      with hB'
    have hr := hφ.r_pos
    refine ⟨B', fun J => ?_, fun J hJ f hf => ?_⟩
    · rw [hB']
      dsimp only
      split_ifs
      · exact hB0 J
      · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun q _ =>
          mul_nonneg (norm_nonneg _) (mul_nonneg (hB0 _) (inv_nonneg.2 hr.le))
    by_cases hJd : multiIndexTotalDegree J ≤ d
    · have e : B' J = B J := by rw [hB']; dsimp only; rw [if_pos hJd]
      rw [e]; exact hB J hJd f hf
    have e : B' J = ∑ i, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal J,
        ‖coeff q.1 (φ (X i) - C (z i))‖ * (B q.2 * r⁻¹) := by
      rw [hB']; dsimp only; rw [if_neg hJd]
    rw [e]
    have hJ0 : J ≠ 0 := by
      rintro rfl
      exact hJd (by simp [multiIndexTotalDegree])
    obtain ⟨c, G, hG, hfG⟩ := exists_eq_C_add_sum_X_sub_C_mul hr (z := z) (fun i => hφ.z_le i) hf
    have hmem : ∀ i, (X i - C (z i)) * G i ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun i =>
      mul_mem (sub_mem (X_mem_tateAlgebraEqualRadius₃ r i) (C_mem_tateAlgebraEqualRadius₅ r _)) (hG i).1
    have hφf : φ f = C c + ∑ i, (φ (X i) - C (z i)) * φ (G i) := by
      conv_lhs => rw [hfG]
      rw [hφ.add _ (C_mem_tateAlgebraEqualRadius₅ r c) _ (Subring.sum_mem _ fun i _ => hmem i), hφ.map_C,
        map_sum_of_powerSeriesMapHypotheses hφ _ _ fun i _ => hmem i]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hφ.mul _ (sub_mem (X_mem_tateAlgebraEqualRadius₃ r i) (C_mem_tateAlgebraEqualRadius₅ r _)) _ (hG i).1,
        map_sub_of_powerSeriesMapHypotheses hφ (X_mem_tateAlgebraEqualRadius₃ r i) (C_mem_tateAlgebraEqualRadius₅ r _), hφ.map_C]
    rw [hφf, map_add, coeff_C, if_neg hJ0, zero_add, map_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [coeff_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    rw [norm_mul]
    by_cases hq1 : q.1 = 0
    · have h0 : coeff q.1 (φ (X i) - C (z i)) = 0 := by
        rw [hq1, coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_C, hz, sub_self]
      rw [h0, norm_zero, zero_mul, zero_mul, zero_mul]
    · have hdeg : multiIndexTotalDegree q.2 ≤ d := by
        have h1 := multiIndexTotalDegree_add q.1 q.2
        rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hq] at h1
        have h2 : multiIndexTotalDegree q.1 ≠ 0 := fun h => hq1 (eq_zero_of_multiIndexTotalDegree_eq_zero h)
        omega
      have hb := hB q.2 hdeg (G i) (hG i).1
      calc ‖coeff q.1 (φ (X i) - C (z i))‖ * ‖coeff q.2 (φ (G i))‖
          ≤ ‖coeff q.1 (φ (X i) - C (z i))‖ * (B q.2 * polyradiusGaussNorm (fun _ => r) (G i)) :=
            mul_le_mul_of_nonneg_left hb (norm_nonneg _)
        _ ≤ ‖coeff q.1 (φ (X i) - C (z i))‖ * (B q.2 * (r⁻¹ * polyradiusGaussNorm (fun _ => r) f)) := by
            gcongr
            · exact hB0 _
            · exact (hG i).2
        _ = ‖coeff q.1 (φ (X i) - C (z i))‖ * (B q.2 * r⁻¹) * polyradiusGaussNorm (fun _ => r) f := by
            ring

theorem exists_norm_coeff_map_le_mul_gaussNorm (hφ : PowerSeriesMapHypotheses r φ) (I : Fin g →₀ ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r,
      ‖coeff I (φ f)‖ ≤ C * polyradiusGaussNorm (fun _ => r) f := by
  obtain ⟨B, hB0, hB⟩ := coeff_bound_aux hφ (multiIndexTotalDegree I)
  exact ⟨B I, hB0 I, hB I le_rfl⟩

end

end AbsoluteGrothendieck.MultivariableSenOperator.J
