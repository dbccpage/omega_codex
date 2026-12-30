import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.OrderOneMatrices.LevelInequality

namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.OrderOneMatrices
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.DualityKoszulLatticeNorm Polynomial Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem orderOneMatrixRankBound_holds : OrderOneMatrixRankBound p := by
  intro d σ f C T hσ hf hT hz
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hq0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 hp0
  have hq1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  obtain ⟨v, hv⟩ : ∃ v : ℕ, (p : ℝ)⁻¹ ^ v ≤ ‖((f.eval 0 : ℤ) : ℂ_[p])‖ := by
    have h0 : 0 < ‖((f.eval 0 : ℤ) : ℂ_[p])‖ := norm_pos_iff.2 (Int.cast_ne_zero.2 hf)
    obtain ⟨v, hv⟩ := exists_pow_lt_of_lt_one h0 hq1
    exact ⟨v, hv.le⟩
  obtain ⟨N, hN⟩ : ∃ N, N = f.natDegree := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, C ≤ c := ⟨⌈C⌉₊, Nat.le_ceil C⟩
  have key : ∀ n : ℕ, n * d ≤ (d + (n + c) * N + v) * σ + n * σ := fun n => by
    have hT2 : ∀ i j, T n i j ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧
        polyradiusGaussNorm (fun _ => torsionPointRadius p n) (T n i j) ≤ (p : ℝ) ^ (n + c) := fun i j => by
      refine ⟨(hT n i j).1, (hT n i j).2.trans ?_⟩
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
      push_cast
      linarith
    have h := tate_matrix_rank_level_inequality p d σ f c n (T n) hσ hf hT2 (hz n)
    rw [← hN] at h
    have h2 : (p : ℝ)⁻¹ ^ ((d + (n + c) * N + v) * σ + n * σ) ≤ (p : ℝ)⁻¹ ^ (n * d) := by
      refine le_trans ?_ h
      rw [pow_add, pow_mul, pow_add]
      gcongr
    exact (pow_le_pow_iff_right_of_lt_one₀ hq0 hq1).1 h2
  rw [← hN]
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨m, hm⟩ : ∃ m, m = (d + c * N + v) * σ := ⟨_, rfl⟩
  have h1 := key (m + 1)
  have h3 : (m + 1) * ((N + 1) * σ + 1) ≤ (m + 1) * d := Nat.mul_le_mul_left _ hcon
  nlinarith

end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.OrderOneMatrices
