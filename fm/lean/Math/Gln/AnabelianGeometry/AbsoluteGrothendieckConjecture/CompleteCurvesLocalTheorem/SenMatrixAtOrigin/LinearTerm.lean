import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.SenMatrixAtOrigin.ConstantTerms

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Og
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.TransportRankOne (iA)
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TorsionPointFibre MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem constantCoeff_map_th_eq_one {h : ℕ} (a : Fin h → ℤ_[p]) : constantCoeff (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p a)) = 1 := by
  rw [constantCoeff_map, OpenGroupFoxCalculus.constantCoeff_binomialMonomial, map_one]

theorem constantCoeff_pderiv_map_th {h : ℕ} (a : Fin h → ℤ_[p]) (j : Fin h) :
    constantCoeff (pderiv (R := ℂ_[p]) j (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p a))) = GaussFieldAbelConverse.zc p (a j) := by
  have h1 := congrArg constantCoeff (TransportRankOne.Res.invariantDerivation_iA_th a j)
  unfold AbsoluteGrothendieck.SenOperatorDepthTwo.E.invariantDerivationPadicComplex powerSeriesPartialDeriv iA at h1
  rw [ConstantClassPlane.Top.rankOneBaseCp_iota₂] at h1
  simpa only [map_mul, map_add, map_one, constantCoeff_X, add_zero, one_mul, constantCoeff_C, constantCoeff_map_th_eq_one, mul_one] using h1

theorem exists_linear_term_at_origin {d e R : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c up t u} (hHT : openActionHodgeTateData p d e act c up)
    (hL : isLogHodgeTateDecomposition p d e c up t u) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (δ : Fin R → Fin (d + 1 + e) → ℤ_[p])
    (hD : ∀ r, ∑ i, T i r * (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (δ i)) - 1) =
      senDerivation₂ p d e c t (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (δ r)))) :
    ∃ TB : Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℂ_[p],
      (Matrix.of fun (i : Fin (d + 1 + e)) (r : Fin R) => GaussFieldAbelConverse.zc p (δ r i)) *
        T.map (constantCoeff (σ := Fin (d + 1 + e)) (R := ℂ_[p])) =
      TB * Matrix.of fun (i : Fin (d + 1 + e)) (r : Fin R) => GaussFieldAbelConverse.zc p (δ r i) := by
  classical
  let A : Fin (d + 1 + e) → padicComplexPowerSeries p (d + 1 + e) := fun i => (1 + X i) * (∑ j, C (c j (Pi.single i 1)) * t j)
  have hE : ∀ f, senDerivation₂ p d e c t f = ∑ i, A i * pderiv (R := ℂ_[p]) i f := fun _ => rfl
  have hA : ∀ i, constantCoeff (A i) = 0 := fun i => by
    have := constantCoeff_euler_eq_zero hHT hL (X i)
    rw [hE, Finset.sum_eq_single i (fun j _ hj => by rw [pderiv_X_of_ne (Ne.symm hj), mul_zero]) (by simp),
      pderiv_X_self, mul_one] at this
    exact this
  refine ⟨Matrix.of fun j i => constantCoeff (pderiv (R := ℂ_[p]) j (A i)), ?_⟩
  ext j r
  have h1 := congrArg (fun f => constantCoeff (pderiv (R := ℂ_[p]) j f)) (hD r)
  simp only [hE, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_sub, map_one, constantCoeff_map_th_eq_one, constantCoeff_pderiv_map_th, hA,
    sub_self, zero_mul, add_zero, zero_add, Derivation.map_one_eq_zero, sub_zero, map_zero] at h1
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]
  simpa only [mul_comm] using h1

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Og
