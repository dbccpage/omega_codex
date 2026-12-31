import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Completeness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Monomials

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}
  [CompleteSpace CC]
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt

theorem onL_le (S : thickLeafComponentSetting io β r Ξ) : ∃ K : ℕ, 0 < K ∧ ∀ (f : padicComplexPowerSeries p h) (B : ℝ),
    Tendsto (fun d : Fin h →₀ ℕ => ‖MvPowerSeries.coeff d f‖ * ((1 : ℝ) / 2) ^ (d.degree / K)) cofinite (𝓝 0) →
    (∀ d : Fin h →₀ ℕ, ‖MvPowerSeries.coeff d f‖ * ((1 : ℝ) / 2) ^ (d.degree / K) ≤ B) →
    HLe β r (onL io β f) B := by
  obtain ⟨K, hK, hM⟩ := HLe_mon S
  refine ⟨K, hK, fun f B hl hB => HLe_of_hasSum S _ _ (fun d => by positivity) (fun d => ?_) hl
    (le_trans (by positivity) (hB 0)) hB (onL_hasSum io β f)⟩
  have := HLe_C_mul (Set_nn S) (io (MvPowerSeries.coeff d f)) (hM d)
  rwa [S.hio] at this

theorem onL_mem (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (hr : ∀ i, 0 < r i) (f : padicComplexPowerSeries p h)
    (hf : ∀ ρ ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) : onL io β f ∈ HolomorphicFunctions β r := by
  obtain ⟨Ξ, S⟩ := Set_exists hio lin hr
  obtain ⟨K, hK, hB⟩ := onL_le S
  have hl := W71.Fn.fn_lim hK f hf
  obtain ⟨B, hB'⟩ := hl.bddAbove_range_of_cofinite
  exact ⟨B, hB f B hl fun d => hB' ⟨d, rfl⟩⟩

theorem hle_leafRestriction_zA_one (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (hr : ∀ i, 0 < r i) (g : padicIntMvPowerSeries p h) :
    HLe β r (onL io β (zA p g)) 1 := by
  obtain ⟨Ξ, S⟩ := Set_exists hio lin hr
  obtain ⟨K, hK, hB⟩ := onL_le S
  have hn : ∀ d, ‖MvPowerSeries.coeff d (zA p g)‖ ≤ 1 := fun d => by
    rw [MvPowerSeries.coeff_map, W71.Fn.norm_zc_eq]; exact PadicInt.norm_le_one _
  refine hB _ 1 (squeeze_zero (fun d => by positivity)
    (fun d => mul_le_of_le_one_left (by positivity) (hn d)) (W71.Fn.fn_deg_lim hK)) fun d => ?_
  exact mul_le_one₀ (hn d) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

theorem leafRestriction_zA_mem_Hl (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (hr : ∀ i, 0 < r i) (g : padicIntMvPowerSeries p h) :
    onL io β (zA p g) ∈ HolomorphicFunctions β r := ⟨1, hle_leafRestriction_zA_one hio lin hr g⟩
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
