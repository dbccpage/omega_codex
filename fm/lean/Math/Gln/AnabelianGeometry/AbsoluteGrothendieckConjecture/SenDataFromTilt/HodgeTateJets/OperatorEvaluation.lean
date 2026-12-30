import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.ValueAndJet

namespace AbsoluteGrothendieck.SenDataFromTilt.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two
  MvPowerSeries Filter Topology Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Th

variable (hp3 : 3 ≤ p) {R : ℕ} {r : ℝ} {x : ℂ_[p]}

theorem asOneVarSeries_senOperator_apply (T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS) (v : Fin R → (rankOneBaseCp p).PS)
    (i : Fin R) :
    asOneVarSeries ((multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds (v i) + (T *ᵥ v) i) =
      asOneVarSeries (multFormalGroupFunctions p hp3).sF * ((1 + X 0) * pderiv (R := ℂ_[p]) 0 (asOneVarSeries (v i))) +
        ∑ j, asOneVarSeries (T i j) * asOneVarSeries (v j) := by
  have h : asOneVarSeries ((multFormalGroupFunctions p hp3).ds (v i)) = (1 + X 0) * pderiv (R := ℂ_[p]) 0 (asOneVarSeries (v i)) :=
    multFormalGroupFunctions_ds_eq hp3 _
  rw [← h]
  rfl

theorem val_Th (hr0 : 0 < r) (hx : ‖x‖ ≤ r)
    (hsF : asOneVarSeries (multFormalGroupFunctions p hp3).sF ∈ tateAlgebraEqualRadius ℂ_[p] 1 r)
    (hsF0 : seriesEvalCp x (asOneVarSeries (multFormalGroupFunctions p hp3).sF) = 0)
    (T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS) (hT : ∀ i j, asOneVarSeries (T i j) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r)
    (v : Fin R → (rankOneBaseCp p).PS) (hv : ∀ i, asOneVarSeries (v i) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) (i : Fin R) :
    seriesEvalCp x (asOneVarSeries ((multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds (v i) + (T *ᵥ v) i)) =
      ∑ j, seriesEvalCp x (asOneVarSeries (T i j)) * seriesEvalCp x (asOneVarSeries (v j)) := by
  have hD := one_add_X_mul_pderiv_mem_tateAlgebra hr0 (hv i)
  have hS : ∀ j ∈ Finset.univ, asOneVarSeries (T i j) * asOneVarSeries (v j) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
    fun j _ => Subring.mul_mem _ (hT i j) (hv j)
  rw [asOneVarSeries_senOperator_apply, seriesEvalCp_add hx (Subring.mul_mem _ hsF hD) (Subring.sum_mem _ hS),
    seriesEvalCp_mul hx hsF hD, hsF0, zero_mul, zero_add,
    seriesEvalCp_sum hx Finset.univ (fun j => asOneVarSeries (T i j) * asOneVarSeries (v j)) hS]
  exact Finset.sum_congr rfl fun j _ => seriesEvalCp_mul hx (hT i j) (hv j)

theorem der_Th (hr0 : 0 < r) (hx : ‖x‖ ≤ r)
    (hsF : asOneVarSeries (multFormalGroupFunctions p hp3).sF ∈ tateAlgebraEqualRadius ℂ_[p] 1 r)
    (hsF0 : seriesEvalCp x (asOneVarSeries (multFormalGroupFunctions p hp3).sF) = 0)
    (hsF1 : (1 + x) * seriesEvalCp x (pderiv (R := ℂ_[p]) 0 (asOneVarSeries (multFormalGroupFunctions p hp3).sF)) = 1)
    (T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS) (hT : ∀ i j, asOneVarSeries (T i j) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r)
    (v : Fin R → (rankOneBaseCp p).PS) (hv : ∀ i, asOneVarSeries (v i) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) (i : Fin R) :
    seriesEvalCp x (pderiv (R := ℂ_[p]) 0 (asOneVarSeries ((multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds (v i) + (T *ᵥ v) i))) =
      seriesEvalCp x (pderiv (R := ℂ_[p]) 0 (asOneVarSeries (v i))) +
        ∑ j, (seriesEvalCp x (asOneVarSeries (T i j)) * seriesEvalCp x (pderiv (R := ℂ_[p]) 0 (asOneVarSeries (v j))) +
          seriesEvalCp x (pderiv (R := ℂ_[p]) 0 (asOneVarSeries (T i j))) * seriesEvalCp x (asOneVarSeries (v j))) := by
  have h1X : (1 + X 0 : MvPowerSeries (Fin 1) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
    add_mem (one_mem _) (X_mem_tateAlgebraEqualRadius₄ r)
  have hD := one_add_X_mul_pderiv_mem_tateAlgebra hr0 (hv i)
  have hD' := (hodgeTateJet_pderiv_mem hr0 hD).1
  have hs' := (hodgeTateJet_pderiv_mem hr0 hsF).1
  have hv' := fun j => (hodgeTateJet_pderiv_mem hr0 (hv j)).1
  have hT' := fun j => (hodgeTateJet_pderiv_mem hr0 (hT i j)).1
  have hS : ∀ j ∈ Finset.univ, asOneVarSeries (T i j) * pderiv (R := ℂ_[p]) 0 (asOneVarSeries (v j)) +
      asOneVarSeries (v j) * pderiv (R := ℂ_[p]) 0 (asOneVarSeries (T i j)) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
    fun j _ => add_mem (Subring.mul_mem _ (hT i j) (hv' j)) (Subring.mul_mem _ (hv j) (hT' j))
  have hprod : pderiv (R := ℂ_[p]) 0 (asOneVarSeries (multFormalGroupFunctions p hp3).sF * ((1 + X 0) * pderiv (R := ℂ_[p]) 0 (asOneVarSeries (v i)))) =
      asOneVarSeries (multFormalGroupFunctions p hp3).sF * pderiv (R := ℂ_[p]) 0 ((1 + X 0) * pderiv (R := ℂ_[p]) 0 (asOneVarSeries (v i))) +
        (1 + X 0) * pderiv (R := ℂ_[p]) 0 (asOneVarSeries (v i)) * pderiv (R := ℂ_[p]) 0 (asOneVarSeries (multFormalGroupFunctions p hp3).sF) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hsum : (∑ j, pderiv (R := ℂ_[p]) 0 (asOneVarSeries (T i j) * asOneVarSeries (v j))) =
      ∑ j, (asOneVarSeries (T i j) * pderiv (R := ℂ_[p]) 0 (asOneVarSeries (v j)) +
        asOneVarSeries (v j) * pderiv (R := ℂ_[p]) 0 (asOneVarSeries (T i j))) :=
    Finset.sum_congr rfl fun j _ => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  rw [asOneVarSeries_senOperator_apply, map_add, map_sum, hprod, hsum]
  rw [seriesEvalCp_add hx (add_mem (Subring.mul_mem _ hsF hD') (Subring.mul_mem _ hD hs'))
      (Subring.sum_mem _ hS),
    seriesEvalCp_add hx (Subring.mul_mem _ hsF hD') (Subring.mul_mem _ hD hs'),
    seriesEvalCp_mul hx hsF hD', hsF0, zero_mul, zero_add, seriesEvalCp_mul hx hD hs',
    seriesEvalCp_mul hx h1X (hv' i), seriesEvalCp_add hx (one_mem _) (X_mem_tateAlgebraEqualRadius₄ r), seriesEvalCp_one,
    seriesEvalCp_X, seriesEvalCp_sum hx Finset.univ (fun j => asOneVarSeries (T i j) * pderiv (R := ℂ_[p]) 0 (asOneVarSeries (v j)) +
      asOneVarSeries (v j) * pderiv (R := ℂ_[p]) 0 (asOneVarSeries (T i j))) hS]
  congr 1
  · linear_combination (seriesEvalCp x (pderiv (R := ℂ_[p]) 0 (asOneVarSeries (v i)))) * hsF1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [seriesEvalCp_add hx (Subring.mul_mem _ (hT i j) (hv' j)) (Subring.mul_mem _ (hv j) (hT' j)),
      seriesEvalCp_mul hx (hT i j) (hv' j), seriesEvalCp_mul hx (hv j) (hT' j)]
    ring

end Th

end

end AbsoluteGrothendieck.SenDataFromTilt.J
