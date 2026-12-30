import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.ConstantTermLift.ConstantTermEigenvectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements

namespace AbsoluteGrothendieck.ConstantClassPlane.Lft
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  MvPowerSeries Matrix Topology Filter

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem senOperator_origin_on_eigenvector_atEveryPrime (hp3 : 2 ≤ p) (hJ : ThetaEigenvalueOnJetsAtEveryPrime p) {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c up U T}
    (hB : Bare p d e R act c up U T) (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (v : Fin R → ℂ_[p]) (w : ℕ)
    (hv : ∀ σ ∈ H, constantTermMatrix (U σ) *ᵥ (fun r => σ • v r) = GaussFieldAbelConverse.zc p (inertiaCyclotomicCharVal p σ) ^ w • v) :
    T.map (constantCoeff (σ := Fin (d + 1 + e)) (R := ℂ_[p])) *ᵥ v = (w : ℂ_[p]) • v := by
  obtain ⟨-, H0, H1, n1, c', -, -, -, -, -, ⟨t, u, htu⟩, -⟩ := id hB
  have hd0 : multiIndexTotalDegree (0 : Fin (d + 1 + e) →₀ ℕ) ≤ 0 := by simp [multiIndexTotalDegree]
  funext r
  have h1 := hJ hp3 d e R act c up U T hB H (fun r => C (v r)) (w : ℤ) 0 hH
    (fun σ hσ r I hI => by
      rw [eq_zero_of_multiIndexTotalDegree_le_zero hI, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_C, zpow_natCast]
      refine Eq.trans ?_ (congrFun (hv σ hσ) r)
      simp only [semilinearVectorAction₂, cocycleOverPadicComplex, powerSeriesAction_C, Matrix.mulVec, dotProduct, map_sum, map_mul,
        constantCoeff_C, Matrix.map_apply, constantCoeff_map, constantTermMatrix]
      rfl) t u htu r 0 hd0
  have hE : senDerivation₂ p d e c t (C (v r)) = 0 := by
    unfold senDerivation₂
    refine Finset.sum_eq_zero fun i _ => ?_
    have : (pderiv (R := ℂ_[p]) i) (C (v r) : padicComplexPowerSeries p (d + 1 + e)) = 0 :=
      Derivation.map_algebraMap _ (v r)
    rw [this, mul_zero]
  rw [hE, zero_add, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_C, Int.cast_natCast] at h1
  refine Eq.trans ?_ h1
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, constantCoeff_C, Matrix.map_apply]

end

end AbsoluteGrothendieck.ConstantClassPlane.Lft
