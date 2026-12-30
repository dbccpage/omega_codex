import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Coefficients.PositiveSubstitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Reduction.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution

noncomputable section

def liftedSeriesReductionPolynomial : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ) (r : ℝ), 0 < r → ∀ (a : C'), ‖a‖ = r →
    ∀ (ε : NNReal) [Fact ((ε : ℝ) < 1)], 0 < ε → ∀ (t : MvPowerSeries (Fin g) C'),
      seriesAddFirstVar t ∈ polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r) →
      polyradiusGaussNorm (fun _ : Fin g => r) t = 1 →
      ∃ T ∈ contentOneSubmonoid (unitBallModSmall C' ε) g,
        polyradiusGaussNorm (fun _ : Fin (g + 1) => r) (seriesAddFirstVar t) ≤ 1 ∧
        ∀ I, (MvPolynomial.rename Fin.succ T).coeff I = rescaledCoeffClass ε a (seriesAddFirstVar t) I

theorem unitBallModSmall_nil {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] (ε : NNReal)
    [hε : Fact ((ε : ℝ) < 1)] (hε0 : 0 < ε) :
    ∀ x ∈ IsLocalRing.maximalIdeal (unitBallModSmall C' ε), IsNilpotent x := by
  intro x hx
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hlt : ‖(o : C')‖ < 1 := by
    by_contra h
    have h1 : ‖(o : C')‖ = 1 := le_antisymm o.2 (not_lt.1 h)
    have ho : (o : C') ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    have hinv : (o : C')⁻¹ ∈ unitBallValuationSubring C' := by
      show ‖(o : C')⁻¹‖ ≤ 1
      rw [norm_inv, h1, inv_one]
    have hu : IsUnit o := by
      refine IsUnit.of_mul_eq_one (b := (⟨_, hinv⟩ : unitBallValuationSubring C')) ?_
      ext1
      simp [ho]
    exact hx ((hu.map (Ideal.Quotient.mk _)))
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).eventually
    (ge_mem_nhds (show (0 : ℝ) < ε from hε0))).exists
  refine ⟨N, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  show ‖((o ^ N : unitBallValuationSubring C') : C')‖ ≤ ε
  simpa [norm_pow] using hN

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
