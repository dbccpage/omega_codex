import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.FourierCoefficientBound

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.E

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D Filter Topology Polynomial

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem division_at_torsion_points : divisionAtTorsionPoints p := by
  intro h k f hf hvan i
  set g : (Fin h → ℂ_[p]) → ℂ_[p] := fun z => evalCpPowerSeries p z (invariantDerivationPadicComplex p i f)
  refine ⟨torsionFourierCoeff p k g, fun a => ?_, fun z hz => (torsionFourierCoeff_inversion p g hz).symm⟩
  have hN : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hG : 0 ≤ polyradiusGaussNorm (fun _ => torsionPointRadius p k) f :=
    MvPowerSeries.gaussNorm_nonneg _ _ _ fun _ => norm_nonneg _
  set S := Fintype.piFinset (fun _ : Fin h => nthRootsFinset (p ^ k) (1 : ℂ_[p]))
  have hgrid : ∀ ζ ∈ S, isLevelTorsionPoint p k (fun m => ζ m - 1) := fun ζ hζ m => by
    simp only [add_sub_cancel]
    exact (mem_nthRootsFinset hN 1).1 (Fintype.mem_piFinset.1 hζ m)
  have hsum : ∀ ζ ∈ S, Summable fun M => quotientTermAtPoint p k i f M (fun m => ζ m - 1) := fun ζ hζ =>
    summable_of_norm_le_tateAlgebra_coeff p p hf fun M => quotientTermAtPoint_norm p i f M (fun m => norm_torsion_point_le_rho p (hgrid ζ hζ m))
  set N : ℂ_[p] := ((p ^ k : ℕ) : ℂ_[p])
  have h1 : ∑ ζ ∈ S, g (fun m => ζ m - 1) * ∏ m, (ζ m ^ (a m).val)⁻¹ =
      ∑ ζ ∈ S, N * ∑' M : Fin h →₀ ℕ,
        quotientTermAtPoint p k i f M (fun m => ζ m - 1) * ∏ m, (ζ m ^ (a m).val)⁻¹ :=
    Finset.sum_congr rfl fun ζ hζ => by
      simp only [g]
      rw [evalCpPowerSeries_invariantDerivation_torsion p hf hvan i (hgrid ζ hζ), tsum_mul_right, mul_assoc]
  have h2 : ∑ ζ ∈ S, ∑' M : Fin h →₀ ℕ,
        quotientTermAtPoint p k i f M (fun m => ζ m - 1) * ∏ m, (ζ m ^ (a m).val)⁻¹ =
      ∑' M : Fin h →₀ ℕ, ∑ ζ ∈ S,
        quotientTermAtPoint p k i f M (fun m => ζ m - 1) * ∏ m, (ζ m ^ (a m).val)⁻¹ :=
    (Summable.tsum_finsetSum fun ζ hζ => (hsum ζ hζ).mul_right _).symm
  have heq : torsionFourierCoeff p k g a = N * ∑' M : Fin h →₀ ℕ, (((p : ℂ_[p]) ^ (k * h))⁻¹ *
      ∑ ζ ∈ S, quotientTermAtPoint p k i f M (fun m => ζ m - 1) * ∏ m, (ζ m ^ (a m).val)⁻¹) := by
    unfold torsionFourierCoeff
    rw [h1, ← Finset.mul_sum, h2, mul_left_comm, ← tsum_mul_left]
  have hNn : ‖N‖ = ((p : ℝ) ^ k)⁻¹ := by
    simp only [N]
    rw [Nat.cast_pow, norm_pow, norm_prime_padicComplex₆, inv_pow]
  have ht := IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
    fun M => norm_fourierCoeff_quotientTermAtPoint_le p i hf M a
  rw [heq, norm_mul, hNn]
  have hpow : (p : ℝ) ^ ((h : ℝ) + 2 - k) = (p : ℝ) ^ (h + 2) * ((p : ℝ) ^ k)⁻¹ := by
    rw [show ((h : ℝ) + 2 - (k : ℝ)) = ((h + 2 : ℕ) : ℝ) - (k : ℝ) by push_cast; ring,
      Real.rpow_sub (by linarith), Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv]
  rw [hpow]
  have hle : (p : ℝ) ^ (h + 1) ≤ (p : ℝ) ^ (h + 2) := pow_le_pow_right₀ hp (by omega)
  calc ((p : ℝ) ^ k)⁻¹ * ‖∑' M : Fin h →₀ ℕ, (((p : ℂ_[p]) ^ (k * h))⁻¹ *
        ∑ ζ ∈ S, quotientTermAtPoint p k i f M (fun m => ζ m - 1) * ∏ m, (ζ m ^ (a m).val)⁻¹)‖
      ≤ ((p : ℝ) ^ k)⁻¹ * ((p : ℝ) ^ (h + 1) * polyradiusGaussNorm (fun _ => torsionPointRadius p k) f) := by
        gcongr
    _ ≤ ((p : ℝ) ^ k)⁻¹ * ((p : ℝ) ^ (h + 2) * polyradiusGaussNorm (fun _ => torsionPointRadius p k) f) := by
        gcongr
    _ = _ := by ring

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.E
