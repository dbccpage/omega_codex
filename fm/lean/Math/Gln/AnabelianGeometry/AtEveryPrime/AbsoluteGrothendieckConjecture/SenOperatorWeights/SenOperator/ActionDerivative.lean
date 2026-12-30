import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.ActionDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.GroupEigenvectors

namespace AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
open AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 MvPowerSeries Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {c : ℂ_[p]}
  {Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]}
  {E : Fin 1 × (Fin h →₀ ℕ) → Fin 1 × (Fin h →₀ ℕ) → ℂ_[p]}

theorem functionDerivative_eq_senDerivation (hL : IsHodgeTateLatticeWithSenMatrixAtEveryPrime p act N) (D : radiusDerivativeData (semilinearSeriesAction₂ p act) a act.G U c Th E) :
    ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖, functionDerivative c E f = LogarithmicVectorField p N f := by
  have hmem : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖, LogarithmicVectorField p N f ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖ :=
    fun f hf => eulerDerivation_mem_tateAlgebra N D.hc0 D.hc1 hf
  have hadd : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖,
      LogarithmicVectorField p N (f + f') = LogarithmicVectorField p N f + LogarithmicVectorField p N f' := fun f _ f' _ => eulerDerivation_add N f f'
  have hsmul : ∀ (b : ℂ_[p]), ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖, LogarithmicVectorField p N (C b * f) = C b * LogarithmicVectorField p N f :=
    fun b f _ => eulerDerivation_C_mul N b f
  have hleib : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖,
      LogarithmicVectorField p N (f * f') = LogarithmicVectorField p N f * f' + f * LogarithmicVectorField p N f' := fun f _ f' _ => eulerDerivation_mul N f f'
  have hbd := exists_gaussNorm_eulerDerivation_le N D.hc0 D.hc1
  obtain ⟨A, w, K, hA, hK, hKG, hs⟩ := exists_eigencoordinates hL
  have hJ : (Matrix.of fun k j : Fin h => coeff (Finsupp.single j 1) (matrixLogSeries₂ A k)) = A := by
    ext k j
    exact coeff_single_matrixLogSeries A k j
  have D1 := radiusDerivativeData_trivial_cocycle D
  have hr0 := D.hc0
  have hEfadd : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖,
      functionDerivative c E (f + f') = functionDerivative c E f + functionDerivative c E f' := by
    intro f hf f' hf'
    unfold functionDerivative
    rw [show (fun _ : Fin 1 => f + f') = (fun _ : Fin 1 => f) + (fun _ : Fin 1 => f') from rfl,
      seriesOperatorOfMatrix_add c D.hc0 D.hE (fun _ => hf) (fun _ => hf')]
    rfl
  have hEfsmul : ∀ (b : ℂ_[p]), ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖,
      functionDerivative c E (C b * f) = C b * functionDerivative c E f := by
    intro b f _
    unfold functionDerivative
    rw [show (fun _ : Fin 1 => C b * f) = (fun i : Fin 1 => C b * (fun _ : Fin 1 => f) i) from rfl,
      seriesOperatorOfMatrix_smul]
  have hEfleib : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖,
      functionDerivative c E (f * f') = functionDerivative c E f * f' + f * functionDerivative c E f' := by
    intro f hf f' hf'
    have := seriesOperatorOfMatrix_mul_leibniz D1 f hf (fun _ => f') (fun _ => hf')
    exact congrFun this 0
  obtain ⟨Cd, hCd⟩ := hbd
  have hz := bounded_derivation_eq_zero_of_coordinates hr0 D.hc1 (fun f => functionDerivative c E f - LogarithmicVectorField p N f)
    (fun f hf => Subring.sub_mem _ (functionDerivative_mem D hf).1 (hmem f hf))
    (fun f hf f' hf' => by
      rw [hEfadd f hf f' hf', hadd f hf f' hf']
      abel)
    (fun b f hf => by
      rw [hEfsmul b f hf, hsmul b f hf, mul_sub])
    ⟨matrixSupNorm E + max Cd 0, fun f hf => by
      have hg0 := polyradiusGaussNorm_nonneg (fun _ : Fin h => ‖c‖) f
      refine (der_gauss_sub hr0 (functionDerivative_mem D hf).1 (hmem f hf)).trans (max_le ?_ ?_)
      · refine (functionDerivative_mem D hf).2.trans ?_
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (le_max_right _ _)) hg0
      · refine (hCd f hf).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ hg0
        exact (le_max_left Cd 0).trans (le_add_of_nonneg_left (matrixSupNorm_nonneg _))⟩
    (fun f hf f' hf' => by
      rw [hEfleib f hf f' hf', hleib f hf f' hf']
      ring)
    (matrixLogSeries₂ A) (matrixLogSeries_mem_tateAlgebra A D.hc0.le D.hc1) (by rw [hJ]; exact hA) (fun k => by
      have hd := eig_diff (semilinearSeriesAction₂ p act) D.hc0
        (cocyclePadicComplexCoeff (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h)))) hK hKG (v := fun _ => matrixLogSeries₂ A k)
        (fun _ => matrixLogSeries_mem_tateAlgebra A D.hc0.le D.hc1 k) (w k) (fun σ hσ => by rw [cocycleTwistedAction_trivial_cocycle, (hs k).1 σ hσ])
      have := eq_seriesOperatorOfMatrix_of_hasSenDerivative one_pos D.hY D.hι D.hc0 D.hc1 D.dE hd
      have e : functionDerivative c E (matrixLogSeries₂ A k) = C (w k : ℂ_[p]) * matrixLogSeries₂ A k := (congrFun this 0).symm
      rw [(hs k).2, e, sub_self])
  intro f hf
  exact sub_eq_zero.1 (hz f hf)

end

end AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
