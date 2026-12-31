import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.LogarithmicDerivative.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.CharacterTwist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SpectralNorm

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries

theorem quotient_derivation_lower_bound : quotientDerivationLowerBound := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hW L Y C0 hC0 γ δ hδ hγ
  have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, C0 * ((p : ℝ) ^ M)⁻¹ < δ := by
    rcases le_or_gt C0 0 with h | h
    · refine ⟨0, ?_⟩; simp only [pow_zero, inv_one, mul_one]; linarith
    · obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hδ h) (inv_lt_one_of_one_lt₀ hp)
      refine ⟨M, ?_⟩
      rw [← inv_pow]
      calc C0 * ((p : ℝ)⁻¹) ^ M < C0 * (δ / C0) := mul_lt_mul_of_pos_left hM h
        _ = δ := by field_simp
  have hPM : 0 < (p : ℝ) ^ (S.h * M) := pow_pos hp0 _
  refine ⟨δ / (2 * (p : ℝ) ^ (S.h * M)), by positivity, L.n0 + M, ?_⟩
  intro n hn F hF d hd hd0
  by_cases hF0 : F = 0
  · subst hF0
    rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_zero S, zero_mul, mul_zero]
    exact AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S _
  by_contra hlt'
  have hlt := lt_of_not_ge hlt'
  have hmono : S.mono 0 (MvPowerSeries.C (-γ)) = - S.mono 0 (MvPowerSeries.C γ) := by
    unfold W4Base.mono
    rw [map_neg, AddMonoidAlgebra.single_neg, map_neg]
  have hexpr : Y.dA n F * d - F * Y.dA n d - S.mono 0 (MvPowerSeries.C (-γ)) * (F * d) =
      Y.dA n F * d - F * Y.dA n d + S.mono 0 (MvPowerSeries.C γ) * (F * d) := by
    rw [hmono]; ring
  have hK := AbsoluteGrothendieck.SenFunctionGaussPoints.ApproxLogDerivative.approx_logDeriv_eigenvalue p Cp G S hW L Y C0 hC0 M n (by omega) F hF d hd hF0
    hd0 (-γ) (δ / (2 * (p : ℝ) ^ (S.h * M))) (by rw [hexpr]; exact hlt.le)
  obtain ⟨b, hb, hbd⟩ := hK
  have hnb : -b ∈ S.lat 0 := (S.lat 0).neg_mem hb
  have hbe : S.be (-b) = - S.be b := by
    simp [W4Base.be, map_neg, neg_mul, Finset.sum_neg_distrib]
  have h2 : ‖γ - S.be (-b)‖ = ‖-γ - S.be b‖ := by
    rw [hbe, ← norm_neg]; congr 1; ring
  have h3 : (p : ℝ) ^ (S.h * M) * (δ / (2 * (p : ℝ) ^ (S.h * M))) < δ := by
    field_simp; linarith
  have h4 := hγ (-b) hnb
  rw [h2] at h4
  have h5 := lt_of_le_of_lt hbd (max_lt hM h3)
  linarith

end AbsoluteGrothendieck.UniformSenBounds.Core
