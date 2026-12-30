import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.LogarithmOfFactor
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.CrossedHomDetermined
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.Walls
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.ConjugateLine
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem exists_weight_mul_factor_eq_cyclotomicCharPow_smul (hC : crossedHomHasWeights p) {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {x y : F} {ρ : H0 →* MulAut F} (hH : isMarkedHodgeTateFreeProPAction p H0 F x y ρ)
    {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} (hψ : IsPPowerOrderChar p ⊤ ψ) (hne : ψ ≠ 1)
    {φ : (⊤ : Subgroup F) → ℂ_[p]} {H : Subgroup (padicInertiaSubgroup p)} {c : padicInertiaSubgroup p → ℂ_[p]}
    (hL : isCrossedHomLine p ρ ψ φ H c) :
    ∃ w : ℤ, HasCohomologyWeights p ρ ⊤ ψ 1 ![w] ∧
      ∃ G1 : Subgroup (padicInertiaSubgroup p), IsOpen (G1 : Set (padicInertiaSubgroup p)) ∧ G1 ≤ H ∧
        ∃ μ : ℂ_[p], μ ≠ 0 ∧ ∀ σ ∈ G1, μ * c σ = cyclotomicCharPow p σ w * (σ • μ) := by
  have hD := det_of_free hH.2.1
  obtain ⟨d, ks, hW⟩ := hC H0 F x y ρ hH ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ) ψ hψ
    ⟨H, hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1⟩
  obtain ⟨w, hW1, H1, hH1, -, -, φ1, hφ1, hD1, htw⟩ :=
    hasW_one hD hψ hne hL.1 hL.2.1 hW
  obtain ⟨G1, hG1, mem_inertiaSubgroup_of_mem, -, μ, hμ, hrel⟩ := exists_open_mul_factor_eq_cyclotomicCharPow_smul hD hψ hne hL hH1 hφ1 hD1 htw
  exact ⟨w, hW1, G1, hG1, mem_inertiaSubgroup_of_mem, μ, hμ, hrel⟩

theorem lineExistence_of_weights (hC : crossedHomHasWeights p) : lineExistence p := by
  intro H0 F _ _ _ _ _ _ x y ρ hH _ ψ hψ hne
  have hD := det_of_free hH.2.1
  refine ⟨line_exists hD hH.1 ρ hH.2.2.1 hψ hne, fun φ H c hL => ?_,
    fun φ H c φ' H' c' hL hL' τ hτ => crossedHomLine_inv_char_conjugate hψ hL hL' τ hτ⟩
  obtain ⟨w, hW1, G1, hG1, mem_inertiaSubgroup_of_mem, μ, hμ, hrel⟩ := exists_weight_mul_factor_eq_cyclotomicCharPow_smul p hC hH hψ hne hL
  exact ⟨w, hW1, log_factor_sub_weight_log_eq_coboundary hG1 mem_inertiaSubgroup_of_mem hμ hrel⟩

theorem lineFactorWeightMul_of_weights (hC : crossedHomHasWeights p) : lineFactorWeightMul p := by
  intro H0 F _ _ _ _ _ _ x y ρ hH _ ψ hψ hne φ H c hL
  obtain ⟨w, hW1, G1, hG1, mem_inertiaSubgroup_of_mem, μ, hμ, hrel⟩ := exists_weight_mul_factor_eq_cyclotomicCharPow_smul p hC hH hψ hne hL
  exact ⟨w, hW1, G1, hG1, mem_inertiaSubgroup_of_mem, μ, hμ, fun σ hσ => by rw [mul_comm]; exact hrel σ hσ⟩

theorem lineFactor_pow_eq_chi_pow_on_wall : lineFactorOnWall p := by
  intro H0 F _ _ _ _ _ _ x y ρ hH ψ hψ hne i hi φ H c hL
  exact factor_pow_eq_cyclotomicChar_pow_on_wall (det_of_free hH.2.1) hH.2.2.2.1 hψ hne i hi hL

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
