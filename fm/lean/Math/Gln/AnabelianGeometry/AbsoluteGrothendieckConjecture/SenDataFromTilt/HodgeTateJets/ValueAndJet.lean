import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.GenericStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.GaloisActionTorsionPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.LinearAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.TorsionPointRelations

namespace AbsoluteGrothendieck.SenDataFromTilt.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two
  MvPowerSeries Filter Topology Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {R : ℕ} {r : ℝ} {ζ : ℂ_[p]} {n : ℕ}

theorem asOneVarSeries_Ui_mem_tateAlgebra (hr0 : 0 ≤ r) (hr1 : r < 1) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (σ : padicInertiaSubgroup p) (i j : Fin R) : asOneVarSeries (senCocycleMatrixCp p U σ i j) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
  (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.map_padicIntSeries_mem_and_gaussNorm_le_one (U σ i j) r hr0 hr1).1

theorem senCocycleFibre_apply (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (σ : padicInertiaSubgroup p) (i j : Fin R) :
    senCocycleFibre p U ζ σ i j = seriesEvalCp (ζ - 1) (asOneVarSeries (senCocycleMatrixCp p U σ i j)) :=
  AbsoluteGrothendieck.SenOperatorRankOne.A.padicSeriesEval_eq _ _

theorem cocycleDerivFibre_eq_seriesEvalCp_pderiv (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (σ : padicInertiaSubgroup p) (i j : Fin R) :
    cocycleDerivFibre p (fun _ => U σ) ζ (inertiaCyclotomicCharVal p σ) i j =
      seriesEvalCp (ζ - 1) (pderiv (R := ℂ_[p]) 0 (asOneVarSeries (senCocycleMatrixCp p U σ i j))) := by
  show padicSeriesEval p (ζ - 1) (pderiv (R := ℤ_[p]) 0 (U σ i j)) = _
  rw [AbsoluteGrothendieck.SenOperatorRankOne.A.padicSeriesEval_eq, AbsoluteGrothendieck.SenOperatorRankOne.A.map_pderiv_padicIntSeries]
  rfl

theorem seriesGaloisAction_apply (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (σ : padicInertiaSubgroup p)
    (v : Fin R → (rankOneBaseCp p).PS) (i : Fin R) :
    asOneVarSeries (senSemilinearAction p hp3 U σ v i) =
      ∑ j, asOneVarSeries (senCocycleMatrixCp p U σ i j) * seriesGaloisAction hp3 σ (asOneVarSeries (v j)) := rfl

theorem seriesGaloisAction_mem_tateAlgebraEqualRadius (hr0 : 0 ≤ r) (hr1 : r < 1) (σ : padicInertiaSubgroup p) {f : MvPowerSeries (Fin 1) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) : seriesGaloisAction hp3 σ f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
  seriesGaloisAction_mem hp3 σ hr0 hr1 hf

theorem seriesEvalCp_seriesGaloisAction (hr0 : 0 ≤ r) (hr1 : r < 1) (hζ : ζ ^ (p ^ n) = 1) (hx : ‖ζ - 1‖ ≤ r)
    (σ : padicInertiaSubgroup p) (hσ : isOneModPow p n (inertiaCyclotomicCharVal p σ)) {f : MvPowerSeries (Fin 1) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    seriesEvalCp (ζ - 1) (seriesGaloisAction hp3 σ f) = σ • seriesEvalCp (ζ - 1) f :=
  seriesEvalCp_multFormalGroupFunctions_act hp3 hr0 hr1 hζ hx σ hσ hf

theorem senSemilinearAction_mem_tateAlgebraEqualRadius (hr0 : 0 ≤ r) (hr1 : r < 1) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (σ : padicInertiaSubgroup p) {v : Fin R → (rankOneBaseCp p).PS} (hv : ∀ i, asOneVarSeries (v i) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r)
    (i : Fin R) : asOneVarSeries (senSemilinearAction p hp3 U σ v i) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := by
  rw [seriesGaloisAction_apply]
  exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (asOneVarSeries_Ui_mem_tateAlgebra hr0 hr1 U σ i j)
    (seriesGaloisAction_mem_tateAlgebraEqualRadius hp3 hr0 hr1 σ (hv j))

theorem seriesEvalCp_senSemilinearAction (hr0 : 0 < r) (hr1 : r < 1) (hζ : ζ ^ (p ^ n) = 1) (hx : ‖ζ - 1‖ ≤ r)
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (σ : padicInertiaSubgroup p)
    (hσ : isOneModPow p n (inertiaCyclotomicCharVal p σ)) {v : Fin R → (rankOneBaseCp p).PS}
    (hv : ∀ i, asOneVarSeries (v i) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) (i : Fin R) :
    seriesEvalCp (ζ - 1) (asOneVarSeries (senSemilinearAction p hp3 U σ v i)) =
      ∑ j, senCocycleFibre p U ζ σ i j * σ • seriesEvalCp (ζ - 1) (asOneVarSeries (v j)) := by
  rw [seriesGaloisAction_apply, seriesEvalCp_sum hx Finset.univ
    (fun j => asOneVarSeries (senCocycleMatrixCp p U σ i j) * seriesGaloisAction hp3 σ (asOneVarSeries (v j))) fun j _ =>
      Subring.mul_mem _ (asOneVarSeries_Ui_mem_tateAlgebra hr0.le hr1 U σ i j) (seriesGaloisAction_mem_tateAlgebraEqualRadius hp3 hr0.le hr1 σ (hv j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [seriesEvalCp_mul hx (asOneVarSeries_Ui_mem_tateAlgebra hr0.le hr1 U σ i j) (seriesGaloisAction_mem_tateAlgebraEqualRadius hp3 hr0.le hr1 σ (hv j)),
    senCocycleFibre_apply]
  congr 1
  exact seriesEvalCp_seriesGaloisAction hp3 hr0.le hr1 hζ hx σ hσ (hv j)

theorem seriesEvalCp_pderiv_senSemilinearAction (hr0 : 0 < r) (hr1 : r < 1) (hζ : ζ ^ (p ^ n) = 1) (hx : ‖ζ - 1‖ ≤ r)
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (σ : padicInertiaSubgroup p)
    (hσ : isOneModPow p n (inertiaCyclotomicCharVal p σ)) {v : Fin R → (rankOneBaseCp p).PS}
    (hv : ∀ i, asOneVarSeries (v i) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) (i : Fin R) :
    seriesEvalCp (ζ - 1) (pderiv (R := ℂ_[p]) 0 (asOneVarSeries (senSemilinearAction p hp3 U σ v i))) =
      ∑ j, (cocycleDerivFibre p (fun _ => U σ) ζ (inertiaCyclotomicCharVal p σ) i j * σ • seriesEvalCp (ζ - 1) (asOneVarSeries (v j)) +
        ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) • senCocycleFibre p U ζ σ) i j *
          σ • seriesEvalCp (ζ - 1) (pderiv (R := ℂ_[p]) 0 (asOneVarSeries (v j)))) := by
  have hU := fun j => asOneVarSeries_Ui_mem_tateAlgebra hr0.le hr1 U σ i j
  have hA := fun j => seriesGaloisAction_mem_tateAlgebraEqualRadius hp3 hr0.le hr1 σ (hv j)
  have hU' := fun j => (hodgeTateJet_pderiv_mem hr0 (hU j)).1
  have hA' := fun j => (hodgeTateJet_pderiv_mem hr0 (hA j)).1
  rw [seriesGaloisAction_apply, map_sum]
  simp only [Derivation.leibniz, smul_eq_mul]
  rw [seriesEvalCp_sum hx Finset.univ (fun j => asOneVarSeries (senCocycleMatrixCp p U σ i j) *
      pderiv (R := ℂ_[p]) 0 (seriesGaloisAction hp3 σ (asOneVarSeries (v j))) +
      seriesGaloisAction hp3 σ (asOneVarSeries (v j)) * pderiv (R := ℂ_[p]) 0 (asOneVarSeries (senCocycleMatrixCp p U σ i j)))
    fun j _ => add_mem (Subring.mul_mem _ (hU j) (hA' j)) (Subring.mul_mem _ (hA j) (hU' j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [seriesEvalCp_add hx (Subring.mul_mem _ (hU j) (hA' j)) (Subring.mul_mem _ (hA j) (hU' j)),
    seriesEvalCp_mul hx (hU j) (hA' j), seriesEvalCp_mul hx (hA j) (hU' j),
    ev_act_d hp3 hr0 hr1 hζ hx σ hσ (hv j), seriesEvalCp_seriesGaloisAction hp3 hr0.le hr1 hζ hx σ hσ (hv j),
    cocycleDerivFibre_eq_seriesEvalCp_pderiv, Matrix.smul_apply, smul_eq_mul, senCocycleFibre_apply]
  ring

end

end AbsoluteGrothendieck.SenDataFromTilt.J
