import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.SubfieldSeries

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem constantCoeff_expSeries_sub_one {CC : Type} [NontriviallyNormedField CC] [CharZero CC] (b : CC) :
    MvPowerSeries.constantCoeff (es b - 1 : PowerSeries CC) = 0 := by
  have h : PowerSeries.constantCoeff (es b : PowerSeries CC) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp
  rw [map_sub, map_one]
  exact sub_eq_zero.2 h

theorem subfield_finsum_mem {CC : Type} [Field CC] {ι : Type} (S : Subfield CC) (f : ι → CC) (hf : ∀ i, f i ∈ S) :
    (∑ᶠ i, f i) ∈ S := by
  by_cases h : (Function.support f).Finite
  · rw [finsum_eq_sum f h]
    exact sum_mem fun i _ => hf i
  · rw [finsum_of_infinite_support h]
    exact zero_mem S

theorem In_onS {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ} (S : Subfield CC)
    (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (hβ : ∀ i, β (Pi.single i 1) ∈ S)
    (f : padicComplexPowerSeries p h) (hf : ∀ I, io (MvPowerSeries.coeff I f) ∈ S) : hasCoeffsInSubfield₂ S (onS io β f) := fun e => by
  have ha : MvPowerSeries.HasSubst (fun i : Fin h => (es (β (Pi.single i 1)) - 1 : PowerSeries CC)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => constantCoeff_expSeries_sub_one _
  rw [onS, MvPowerSeries.coeff_subst ha]
  refine subfield_finsum_mem S _ fun d => ?_
  rw [smul_eq_mul, MvPowerSeries.coeff_map]
  refine mul_mem (hf d) ?_
  refine hasCoeffsInSubfield_prod S _ _ (fun i _ => hasCoeffsInSubfield_pow S (hasCoeffsInSubfield_sub S (expSeries_coeff_mem_subfield S (hβ i)) (hasCoeffsInSubfield_one S)) _) e

end
end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
