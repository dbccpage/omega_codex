import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.BoundStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.LatticeLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.ComponentLemmas

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base

theorem finiteOrderModExpLattice_holds : finiteOrderModExpLattice := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S a
  have hom : 0 < expConvergenceRadius p := by
    unfold expConvergenceRadius
    exact Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have h0 := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.gnorm_nonneg₂ S a
  have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hinv0 : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  rcases eq_or_lt_of_le h0 with hz | hpos
  · refine ⟨0, ?_⟩
    show S.gnorm ((p : ℚ_[p]) ^ 0 • a) < expConvergenceRadius p
    rw [AbsoluteGrothendieck.PadicPeriodAnalysis.R.gnorm_ppow S 0 a, ← hz, mul_zero]
    exact hom
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hom hpos) hinv
    refine ⟨n, ?_⟩
    show S.gnorm ((p : ℚ_[p]) ^ n • a) < expConvergenceRadius p
    rw [AbsoluteGrothendieck.PadicPeriodAnalysis.R.gnorm_ppow S n a]
    calc ((p : ℝ)⁻¹) ^ n * S.gnorm a < (expConvergenceRadius p / S.gnorm a) * S.gnorm a :=
          mul_lt_mul_of_pos_right hn hpos
      _ = expConvergenceRadius p := div_mul_cancel₀ _ (ne_of_gt hpos)

end AbsoluteGrothendieck.UniformSenBounds.Core
