import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.WeightVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements

namespace AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def zeroMultiIndex (g : ℕ) : multiIndexDegLe g 0 := ⟨0, by rw [a_box_zero]; exact Finset.mem_singleton_self _⟩

theorem eq_zeroMultiIndex {g : ℕ} (K : multiIndexDegLe g 0) : K = zeroMultiIndex g :=
  Subtype.ext (by
    have h : (K : Fin g →₀ ℕ) ∈ ({0} : Finset (Fin g →₀ ℕ)) := by
      rw [← a_box_zero]; exact mem_multiIndicesDegreeLe_iff.2 (mem_multiIndicesDegreeLe_iff.1 K.2)
    exact Finset.mem_singleton.1 h)

theorem taylorCoeffAt_zero₂ {g : ℕ} (z : Fin g → ℂ_[p]) (f : MvPowerSeries (Fin g) ℂ_[p]) :
    taylorCoeffAt z f 0 = evalCpPowerSeries p z f := by
  unfold taylorCoeffAt evalCpPowerSeries
  congr 1
  funext J
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

theorem twistedActionJetMap_order_zero {g R : ℕ} (B : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p g)) (z : Fin g → ℂ_[p])
    (ψ : Fin g → padicComplexPowerSeries p g) (y : Fin R × multiIndexDegLe g 0 → ℂ_[p]) (r : Fin R) :
    twistedActionJetMap (k := 0) B z ψ y (r, zeroMultiIndex g) = ∑ l, taylorCoeffAt z (B r l) 0 * y (l, zeroMultiIndex g) := by
  simp [twistedActionJetMap, zeroMultiIndex, Finset.HasAntidiagonal.antidiagonal_zero, a_deg_zero, a_box_zero, extendByZeroMultiIndex]

theorem pderiv_C_cpSeries {g : ℕ} (i : Fin g) (a : ℂ_[p]) : pderiv (R := ℂ_[p]) i (C a : padicComplexPowerSeries p g) = 0 := by
  ext n
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_add_single_C, zero_mul, map_zero]

theorem taylorCoeffAt_sum₂ {g : ℕ} {r : ℝ} (hr : 0 < r) {z : Fin g → ℂ_[p]} (hz : ∀ i, ‖z i‖ ≤ r) {ι : Type}
    (s : Finset ι) (f : ι → MvPowerSeries (Fin g) ℂ_[p]) (hf : ∀ l, f l ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (I : Fin g →₀ ℕ) : taylorCoeffAt z (∑ l ∈ s, f l) I = ∑ l ∈ s, taylorCoeffAt z (f l) I := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold taylorCoeffAt
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, taylorCoeffAt_add hr hz (hf a)
      (Subring.sum_mem _ fun l _ => hf l), ih]

end
end AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
