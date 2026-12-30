import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CharacterTranslation.GenericCoefficientBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Translation.GaussNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.Exponentials

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g m : ℕ} {G : GaussField₂ p g} (B : LatticeWithFormBasis G m)

def separatedCoordinates (a : Fin B.h → ℤ_[p]) : Fin g ⊕ Fin m → G.CC :=
  Sum.elim (fun k => G.io (form (B.c k) a)) fun i => G.io (form (B.b i) a)

theorem beta_zero_eq_sum_separatedCoordinates (a : Fin B.h → ℤ_[p]) : B.β 0 a = ∑ k, G.θ k * separatedCoordinates B a (Sum.inl k) := rfl
theorem tr_betaS (i : Fin m) (a : Fin B.h → ℤ_[p]) : B.β i.succ a = separatedCoordinates B a (Sum.inr i) := rfl

theorem tr_coeff {ι : Type} (S : Finset ι) (z : ι → G.CC) (u : ι → Fin B.h → ℤ_[p])
    (I : Fin (m + 1) →₀ ℕ) :
    MvPowerSeries.coeff I (∑ i ∈ S, MvPowerSeries.C (z i) * br B.β (u i)) =
      ∑ J ∈ piAntidiag univ (I 0), (∏ k, G.θ k ^ J k) *
        expSumCoeff S z (fun i => separatedCoordinates B (u i)) (Sum.elim J fun i => I i.succ) := by
  classical
  simp only [map_sum, MvPowerSeries.coeff_C_mul, br, coeff_expSeries, Fin.prod_univ_succ]
  have h0 : ∀ a, B.β 0 a ^ I 0 / ((I 0).factorial : G.CC) =
      ∑ J ∈ piAntidiag univ (I 0), ∏ k, G.θ k ^ J k * powDivFactorial (separatedCoordinates B a (Sum.inl k)) (J k) := by
    intro a
    have := powDivFactorial_sum_multinomial univ (fun k => G.θ k * separatedCoordinates B a (Sum.inl k)) (I 0)
    unfold powDivFactorial at this ⊢
    rw [beta_zero_eq_sum_separatedCoordinates, this]
    refine sum_congr rfl fun J _ => prod_congr rfl fun k _ => ?_
    rw [mul_pow]; ring
  simp only [h0, tr_betaS, expSumCoeff, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => sum_congr rfl fun i _ => ?_
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, powDivFactorial]
  ring

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.Tr
