import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Action.Semilinear

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)

theorem Ui_eq_map_iota {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (σ : padicInertiaSubgroup p) :
    senCocycleMatrixCp p U σ = (U σ).map (MvPowerSeries.map (rankOneBaseCp p).ι) := rfl

theorem Ui_cocycle_mul {R : ℕ} {H0 : Subgroup (padicInertiaSubgroup p)}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)} (hG : isSenGaloisData p R H0 U)
    {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ H0) (hτ : τ ∈ H0) :
    senCocycleMatrixCp p U (σ * τ) = senCocycleMatrixCp p U σ * (senCocycleMatrixCp p U τ).map ((multFormalGroupFunctions p hp3).act σ) := by
  rw [Ui_eq_map_iota, hG.2.2.1 σ hσ τ hτ]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, Ui_eq_map_iota]
  show (MvPowerSeries.map (rankOneBaseCp p).ι (∑ k, U σ i k *
      binomialSubstPadicInt p (inertiaCyclotomicCharVal p σ) (U τ k j)) : MvPowerSeries (Fin 1) ℂ_[p]) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]
  exact congrArg₂ (· * ·) rfl (AbsoluteGrothendieck.SenOperatorRankOne.A.cocycleVectorAction_map p hp3 σ _).symm

theorem cm_act_mulVec {R : ℕ} (σ : padicInertiaSubgroup p) (A : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS)
    (x : Fin R → (rankOneBaseCp p).PS) :
    (fun i => (multFormalGroupFunctions p hp3).act σ (A.mulVec x i)) =
      (A.map ((multFormalGroupFunctions p hp3).act σ)).mulVec (fun i => (multFormalGroupFunctions p hp3).act σ (x i)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [← AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.seriesActionHom_apply (multFormalGroupFunctions p hp3), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.seriesActionHom_apply, AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.seriesActionHom_apply]

theorem cm_rho_mul {R : ℕ} {H0 : Subgroup (padicInertiaSubgroup p)}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)} (hG : isSenGaloisData p R H0 U)
    {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ H0) (hτ : τ ∈ H0) (v : Fin R → (rankOneBaseCp p).PS) :
    senSemilinearAction p hp3 U (σ * τ) v = senSemilinearAction p hp3 U σ (senSemilinearAction p hp3 U τ v) := by
  unfold senSemilinearAction
  rw [cm_act_mulVec, Matrix.mulVec_mulVec, ← Ui_cocycle_mul hp3 hG hσ hτ]
  congr 1
  funext i
  exact (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_act (multFormalGroupFunctions p hp3) σ τ (v i)).symm

theorem cm_rho_sub {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (σ : padicInertiaSubgroup p)
    (v w : Fin R → (rankOneBaseCp p).PS) :
    senSemilinearAction p hp3 U σ (v - w) = senSemilinearAction p hp3 U σ v - senSemilinearAction p hp3 U σ w := by
  unfold senSemilinearAction
  rw [← Matrix.mulVec_sub]
  congr 1
  funext i
  rw [← AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.seriesActionHom_apply (multFormalGroupFunctions p hp3), Pi.sub_apply, map_sub]
  rfl

theorem cm_rho_add {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (σ : padicInertiaSubgroup p)
    (v w : Fin R → (rankOneBaseCp p).PS) :
    senSemilinearAction p hp3 U σ (v + w) = senSemilinearAction p hp3 U σ v + senSemilinearAction p hp3 U σ w := by
  unfold senSemilinearAction
  rw [← Matrix.mulVec_add]
  congr 1
  funext i
  rw [Pi.add_apply, AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_add]
  rfl

theorem cm_rho_smul {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (σ : padicInertiaSubgroup p) (c : ℂ_[p]) (v : Fin R → (rankOneBaseCp p).PS) :
    senSemilinearAction p hp3 U σ (fun i => C c * v i) = fun i => C (σ • c) * senSemilinearAction p hp3 U σ v i := by
  unfold senSemilinearAction
  have e : (fun i => (multFormalGroupFunctions p hp3).act σ (C c * v i)) =
      (C (σ • c) : (rankOneBaseCp p).PS) • fun i => (multFormalGroupFunctions p hp3).act σ (v i) := by
    funext i
    rw [AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_mul, AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_C]
    rfl
  rw [e, Matrix.mulVec_smul]
  rfl

theorem cm_rho_zero {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (σ : padicInertiaSubgroup p) : senSemilinearAction p hp3 U σ 0 = 0 := by
  have := cm_rho_sub hp3 U σ 0 0
  rw [sub_self] at this
  rw [this, sub_self]

theorem cm_rho_bd {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (σ : padicInertiaSubgroup p) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (x : Fin R → (rankOneBaseCp p).PS)
    (hx : ∀ i, x i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) :
    (∀ i, senSemilinearAction p hp3 U σ x i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) ∧
      vectorGaussNorm r (senSemilinearAction p hp3 U σ x) ≤ vectorGaussNorm r x := by
  have ha := fun i => AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.act_tate_le (multFormalGroupFunctions p hp3) σ hr0 hr1 (hx i)
  have hb := AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_mulVec_le₂ r hr0.le (senCocycleMatrixCp p U σ) 1 zero_le_one
    (fun i j => (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.map_padicIntSeries_mem_and_gaussNorm_le_one (U σ i j) r hr0.le hr1).1)
    (fun i j => (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.map_padicIntSeries_mem_and_gaussNorm_le_one (U σ i j) r hr0.le hr1).2)
    (fun i => (multFormalGroupFunctions p hp3).act σ (x i)) (fun i => (ha i).1)
  refine ⟨hb.1, hb.2.trans ?_⟩
  rw [one_mul]
  refine AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_le_of_forall_le r _ (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_nonneg r x) _ fun i => ?_
  exact (ha i).2.trans (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.polyradiusGaussNorm_le_vectorGaussNorm r x i)

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
