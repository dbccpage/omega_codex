import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.BoundStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SmallExponentSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.LatticeLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.ComponentLemmas

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base

theorem expLattice_stable_subgroup : expLatticeStableSubgroup := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S
  refine ⟨AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.zero_mem_small S, fun a ha b hb => AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.add_mem_small₂ S ha hb,
    fun a ha => AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.neg_mem_small₂ S ha, fun σ a ha => ?_, fun a ha => ?_⟩
  · show S.gnorm (S.act σ a) < expConvergenceRadius p
    rw [AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gnorm_act]
    exact ha
  · show S.gnorm ((p : ℚ_[p]) • a) < expConvergenceRadius p
    have h := AbsoluteGrothendieck.PadicPeriodAnalysis.R.gnorm_ppow S 1 a
    rw [pow_one, pow_one] at h
    rw [h]
    have hp : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
    have hinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
    have h0 := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.gnorm_nonneg₂ S a
    calc (p : ℝ)⁻¹ * S.gnorm a ≤ 1 * S.gnorm a := mul_le_mul_of_nonneg_right hinv h0
      _ = S.gnorm a := one_mul _
      _ < expConvergenceRadius p := ha

end AbsoluteGrothendieck.UniformSenBounds.Core
