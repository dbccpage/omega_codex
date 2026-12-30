import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FlatConnection.TorsionPointFibre

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e R m q n : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
  {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}

theorem map_derivation_matrix_mul₂ (A : Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (B : Matrix (Fin m) (Fin n) (padicComplexPowerSeries p (d + 1 + e))) :
    (A * B).map (senDerivation₂ p d e c t) = A * B.map (senDerivation₂ p d e c t) + A.map (senDerivation₂ p d e c t) * B := by
  simp only [matrix_map_E_eq_sum_smul_map_dth, matrix_map_dth_mul, smul_add, Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul]

theorem map_derivation_matrix_smul (a : padicComplexPowerSeries p (d + 1 + e)) (B : Matrix (Fin m) (Fin n) (padicComplexPowerSeries p (d + 1 + e))) :
    (a • B).map (senDerivation₂ p d e c t) = a • B.map (senDerivation₂ p d e c t) + senDerivation₂ p d e c t a • B := by
  simp only [matrix_map_E_eq_sum_smul_map_dth, matrix_map_dth_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum, sz_E_eq, Finset.sum_smul,
    mul_smul, smul_comm a]

theorem map_derivation_matrix_add (A B : Matrix (Fin m) (Fin n) (padicComplexPowerSeries p (d + 1 + e))) :
    (A + B).map (senDerivation₂ p d e c t) = A.map (senDerivation₂ p d e c t) + B.map (senDerivation₂ p d e c t) := by
  simp only [matrix_map_E_eq_sum_smul_map_dth, matrix_map_dth_add, smul_add, Finset.sum_add_distrib]

theorem map_inertia_sum_smul (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u) (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G)
    (a : Fin (d + 1) → Matrix (Fin m) (Fin n) (padicComplexPowerSeries p (d + 1 + e)))
    (a' : Fin e → Matrix (Fin m) (Fin n) (padicComplexPowerSeries p (d + 1 + e))) :
    (∑ j, t j • a j + ∑ l, u l • a' l).map (inertiaActionPowerSeriesHom act σ) =
      ∑ j, t j • (C (chi p (σ : padicAbsGaloisGroup p)) : padicComplexPowerSeries p (d + 1 + e)) • (a j).map (inertiaActionPowerSeriesHom act σ) +
        ∑ l, u l • (a' l).map (inertiaActionPowerSeriesHom act σ) := by
  obtain ⟨h1, h2⟩ := action_logarithmSolution_eq_cyclotomic hHT hL σ hσ
  simp only [actA_eq_inertiaActionPowerSeriesHom] at h1 h2
  have h1' : ∀ j, inertiaActionPowerSeriesHom act σ (t j) = C (chi p (σ : padicAbsGaloisGroup p)) * t j := h1
  refine Matrix.ext fun i k => ?_
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_add, map_sum,
    map_mul, h1', h2]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem inertia_comm_derivation (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u) (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G)
    (f : padicComplexPowerSeries p (d + 1 + e)) : inertiaActionPowerSeriesHom act σ (senDerivation₂ p d e c t f) = senDerivation₂ p d e c t (inertiaActionPowerSeriesHom act σ f) := by
  obtain ⟨h1, -⟩ := action_logarithmSolution_eq_cyclotomic hHT hL σ hσ
  simp only [actA_eq_inertiaActionPowerSeriesHom] at h1
  have h1' : ∀ j, inertiaActionPowerSeriesHom act σ (t j) = C (chi p (σ : padicAbsGaloisGroup p)) * t j := h1
  simp only [sz_E_eq, map_sum, map_mul, h1', dth_polydiscAction hHT σ hσ]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem eq_zero_of_sum_smul_add_sum_smul_eq_zero₂ (hD : TransportRankOne.PowerSeriesDivisionStep p) (hp : 3 ≤ p) (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u)
    (a : Fin (d + 1) → Matrix (Fin m) (Fin n) (padicComplexPowerSeries p (d + 1 + e)))
    (a' : Fin e → Matrix (Fin m) (Fin n) (padicComplexPowerSeries p (d + 1 + e))) (ha : ∀ k i j, a k i j ∈ boundedFunctionSubring₂ hD hp _)
    (ha' : ∀ k i j, a' k i j ∈ boundedFunctionSubring₂ hD hp _) (h0 : ∑ j, t j • a j + ∑ l, u l • a' l = 0) (j : Fin (d + 1)) :
    a j = 0 := Matrix.ext fun i k => eq_zero_of_sum_coordinates_mul_eq_zero hD hp hHT hL (fun j => a j i k) (fun l => a' l i k)
      (fun _ => ha _ _ _) (fun _ => ha' _ _ _) (by
    have := congrFun (congrFun h0 i) k
    rwa [Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply] at this) j

theorem smul_mul_theta_eq_of_mul_eq_zero {A : Type} [CommRing A] (g dg : A) (Ub dU T sT : Matrix (Fin R) (Fin R) A)
    (E dE sE dsE : Matrix (Fin R) (Fin m) A) (W dW : Matrix (Fin R) (Fin q) A) (L : Matrix (Fin n) (Fin R) A)
    (cc dc : Matrix (Fin m) (Fin m) A) (dd ddd : Matrix (Fin q) (Fin m) A) (Λ : Matrix (Fin q) (Fin q) A)
    (hU : Ub * sT = dU + T * Ub) (hg : g • (Ub * sE) = E * cc + W * dd)
    (h2 : g • (Ub * dsE + dU * sE) + dg • (Ub * sE) = E * dc + dE * cc + (W * ddd + dW * dd))
    (hW : dW + T * W = W * Λ) (hLW : L * W = 0) :
    g • (L * (Ub * (dsE + sT * sE))) = L * (dE + T * E) * cc + L * E * dc - dg • (L * (Ub * sE)) := by
  have h2 := congrArg (L * ·) h2
  have h3 := congrArg (fun M => L * (T * M)) hg
  have h4 := congrArg (fun M => L * (M * sE)) hU
  have h5 := congrArg (fun M => L * (M * dd)) hW
  have h6 : ∀ M : Matrix (Fin q) (Fin m) A, L * (W * M) = 0 := fun M => by
    rw [← Matrix.mul_assoc, hLW, Matrix.zero_mul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_assoc, h6] at h2 h3 h4 h5 ⊢
  linear_combination (norm := module) h2 + h3 + g • h4 + h5

theorem gauge_identity_of_theta_expansion {A : Type} [CommRing A] {k : ℕ} (t dg : Fin k → A) (u : Fin e → A) (g sg χ : A)
    (Ub : Matrix (Fin R) (Fin R) A) (E sE sΘ : Matrix (Fin R) (Fin m) A) (sW : Matrix (Fin R) (Fin q) A)
    (L : Matrix (Fin n) (Fin R) A) (cc : Matrix (Fin m) (Fin m) A) (sF : Matrix (Fin q) (Fin m) A)
    (sC dc : Fin k → Matrix (Fin m) (Fin m) A) (sC' : Fin e → Matrix (Fin m) (Fin m) A)
    (sb : Fin k → Matrix (Fin R) (Fin m) A) (sb' : Fin e → Matrix (Fin R) (Fin m) A)
    (a : Fin k → Matrix (Fin n) (Fin m) A) (a' : Fin e → Matrix (Fin n) (Fin m) A) (h3 : L * (Ub * sW) = 0)
    (h4 : g • (L * (Ub * sΘ)) = (∑ j, t j • a j + ∑ l, u l • a' l) * cc + L * E * (∑ j, t j • dc j) -
      (∑ j, t j * dg j) • (L * (Ub * sE)))
    (h5 : sg • sΘ = sE * (∑ j, t j • χ • sC j + ∑ l, u l • sC' l) + sW * sF +
      (∑ j, t j • χ • sb j + ∑ l, u l • sb' l)) :
    ∑ j, t j • (g • χ • (L * (Ub * sE) * sC j + L * (Ub * sb j)) -
      sg • (a j * cc + L * E * dc j - dg j • (L * (Ub * sE)))) +
      ∑ l, u l • (g • (L * (Ub * sE) * sC' l + L * (Ub * sb' l)) - sg • (a' l * cc)) = 0 := by
  have h6 := congrArg (fun M => L * (Ub * M)) h5
  have h7 : L * (Ub * (sW * sF)) = 0 := by
    rw [← Matrix.mul_assoc Ub, ← Matrix.mul_assoc L, h3, Matrix.zero_mul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc, h7, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_smul,
    mul_smul, smul_comm (t _) g, smul_comm (u _) g, smul_comm (t _) sg, smul_comm (u _) sg,
    ← Finset.smul_sum] at h4 h6 ⊢
  linear_combination (norm := module) sg • h4 - g • h6

theorem senDerivation_gauge_rule_key (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u) (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G)
    (Ub : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (hU : Ub * T.map (semilinearSeriesAction₂ p act σ) = Ub.map (senDerivation₂ p d e c t) + T * Ub)
    (E : Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e))) (W : Matrix (Fin R) (Fin q) (padicComplexPowerSeries p (d + 1 + e)))
    (L : Matrix (Fin n) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (cc : Matrix (Fin m) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (dd : Matrix (Fin q) (Fin m) (padicComplexPowerSeries p (d + 1 + e))) (Λ : Matrix (Fin q) (Fin q) (padicComplexPowerSeries p (d + 1 + e)))
    (g : padicComplexPowerSeries p (d + 1 + e)) (hg : g • (Ub * E.map (inertiaActionPowerSeriesHom act σ)) = E * cc + W * dd)
    (hW : W.map (senDerivation₂ p d e c t) + T * W = W * Λ) (hLW : L * W = 0) :
    g • (L * (Ub * (E.map (senDerivation₂ p d e c t) + T * E).map (inertiaActionPowerSeriesHom act σ))) =
      L * (E.map (senDerivation₂ p d e c t) + T * E) * cc + L * E * cc.map (senDerivation₂ p d e c t) -
        senDerivation₂ p d e c t g • (L * (Ub * E.map (inertiaActionPowerSeriesHom act σ))) := by
  have hT : T.map (semilinearSeriesAction₂ p act σ) = T.map (inertiaActionPowerSeriesHom act σ) := Matrix.ext fun _ _ => actA_eq_inertiaActionPowerSeriesHom _ _
  have h1 : (E.map (senDerivation₂ p d e c t) + T * E).map (inertiaActionPowerSeriesHom act σ) =
      (E.map (inertiaActionPowerSeriesHom act σ)).map (senDerivation₂ p d e c t) + T.map (inertiaActionPowerSeriesHom act σ) * E.map (inertiaActionPowerSeriesHom act σ) := by
    rw [← Matrix.map_mul]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, map_add, inertia_comm_derivation hHT hL σ hσ]
  have h2 : (g • (Ub * E.map (inertiaActionPowerSeriesHom act σ))).map (senDerivation₂ p d e c t) = (E * cc + W * dd).map (senDerivation₂ p d e c t) := by
    rw [hg]
  rw [map_derivation_matrix_smul, map_derivation_matrix_add, map_derivation_matrix_mul₂, map_derivation_matrix_mul₂, map_derivation_matrix_mul₂] at h2
  rw [hT] at hU
  rw [h1]
  exact smul_mul_theta_eq_of_mul_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Λ hU hg h2 hW hLW

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
