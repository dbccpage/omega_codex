import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.HodgeTateGammaModules
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.ConnectionBound.DerivationBound

namespace AbsoluteGrothendieck.SenOperatorRankOne.A

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt MvPowerSeries

theorem norm_invariant_deriv_le_mul : invariantDerivNormLe := by
  intro p _ hp3 n hn x hx
  set Y := multFormalGroupFunctions p hp3 with hY
  have hr : Y.rho n ∈ admissibleNormRadii ℂ_[p] p := Y.rho_mem n
  have hrk : Y.rk n = Y.rho n := rfl
  have hk : Y.k n x ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (Y.rho n) := hrk ▸ Y.k_mem n hn x hx
  have hjm : Y.jt n (Y.k n x) ∈ (rankOneBaseCp p).A n ⊤ := Y.levelRestriction_mem₂ n hn _ hk
  have hsub : Y.k n (Y.jt n (Y.k n x) - x) = 0 := by
    have h1 := Y.k_add n hn _ (sub_mem hjm hx) x hx
    rw [sub_add_cancel, Y.k_levelRestriction n hn _ hk] at h1
    have h2 : Y.k n (Y.jt n (Y.k n x) - x) + Y.k n x = 0 + Y.k n x := by rw [zero_add]; exact h1.symm
    exact add_right_cancel h2
  have hjk : Y.jt n (Y.k n x) = x := sub_eq_zero.mp (Y.k_inj n hn _ (sub_mem hjm hx) hsub)
  obtain ⟨hdm, hdb⟩ := AbsoluteGrothendieck.SenModuleBundle.Bd.gaussNorm_ds_le Y hr hk
  have hcs : ‖Y.cs‖ = 1 := by
    show ‖(1 : ℂ_[p])‖ = 1
    exact norm_one
  have hkn : polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => Y.rho n) (Y.k n x) ≤ (rankOneBaseCp p).snorm x :=
    hrk ▸ Y.k_norm n hn x hx
  have hg0 : 0 ≤ polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => Y.rho n) (Y.k n x) :=
    MvPowerSeries.gaussNorm_nonneg _ _ _ fun a => norm_nonneg a
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hsq : (p : ℝ) ^ ((1 : ℝ) / 2) ≤ p := by
    calc (p : ℝ) ^ ((1 : ℝ) / 2) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
      _ = p := Real.rpow_one _
  calc (rankOneBaseCp p).snorm (Y.dA n x) = (rankOneBaseCp p).snorm (Y.jt n (Y.ds (Y.k n x))) := by
        rw [Y.levelRestriction_leafDeriv n hn _ hk, hjk]
    _ ≤ polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => Y.rho n) (Y.ds (Y.k n x)) := Y.levelRestriction_norm n hn _ hdm
    _ ≤ ‖Y.cs‖ * (p : ℝ) ^ ((1 : ℝ) / 2) *
          polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => Y.rho n) (Y.k n x) := hdb
    _ ≤ (p : ℝ) * (rankOneBaseCp p).snorm x := by
        rw [hcs, one_mul]
        exact mul_le_mul hsq hkn hg0 (by positivity)

end AbsoluteGrothendieck.SenOperatorRankOne.A
