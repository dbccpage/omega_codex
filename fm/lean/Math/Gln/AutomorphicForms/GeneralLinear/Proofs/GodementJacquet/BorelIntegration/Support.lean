import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BorelIntegration.BorelSubgroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BorelIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [MeasurableSpace K] [BorelSpace K] [ProperSpace K] {n : ℕ}
  {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)}

theorem nullSingletonClass_of_localData (hL : Lc μ Kp Ts) : NullSingletonClass μ := ⟨fun x => by
  haveI := hL.haar
  have : (fun h => -x + h) ⁻¹' ({0} : Set K) = {x} := by
    ext h; simp [neg_add_eq_zero, eq_comm]
  rw [← this, measure_preimage_add, hL.null]⟩

theorem isLocallyFiniteMeasure_triangular_withDensity (hL : Lc μ Kp Ts) : IsLocallyFiniteMeasure ((Measure.pi fun _ : Tri n => μ).withDensity BorelDiagonalWeight) := by
  haveI := hL.haar
  exact IsLocallyFiniteMeasure.withDensity_ofReal
    (continuous_finsetProd _ fun _ _ => (continuous_norm.comp (continuous_apply _)).pow _)

theorem lam_ne (hL : Lc μ Kp Ts) : ((Measure.pi fun _ : Tri n => μ).withDensity BorelDiagonalWeight).map Tm ≠ 0 := by
  haveI := hL.haar
  intro h0
  have h1 := congrArg (fun m : Measure (Mx n K) => m Set.univ) h0
  simp only [Measure.map_apply continuous_triangularToMatrix.measurable MeasurableSet.univ, Set.preimage_univ,
    Measure.coe_zero, Pi.zero_apply] at h1
  rw [withDensity_apply_eq_zero measurable_borelDiagonalWeight, Set.inter_univ] at h1
  have hopen : IsOpen {b : Tri n → K | BorelDiagonalWeight b ≠ 0} := isOpen_ne_fun continuous_borelDiagonalWeight continuous_const
  have hne : ({b : Tri n → K | BorelDiagonalWeight b ≠ 0}).Nonempty := ⟨fun _ => 1, by simp [BorelDiagonalWeight]⟩
  exact hopen.measure_ne_zero _ hne h1

theorem lam_fin (hL : Lc μ Kp Ts) : IsFiniteMeasureOnCompacts (((Measure.pi fun _ : Tri n => μ).withDensity BorelDiagonalWeight).map Tm) := by
  haveI := isLocallyFiniteMeasure_triangular_withDensity (n := n) hL
  refine ⟨fun S hS => ?_⟩
  rw [Measure.map_apply continuous_triangularToMatrix.measurable hS.measurableSet]
  let R : Mx n K → (Tri n → K) := fun x q => x q.1.1 q.1.2
  have hR : Continuous R := continuous_pi fun q => (continuous_apply q.1.2).comp (continuous_apply q.1.1)
  have hsub : Tm ⁻¹' S ⊆ R '' S := fun b hb => ⟨Tm b, hb, funext fun q => by
    show tri b q.1.1 q.1.2 = b q
    simp only [tri, of_apply, dif_pos q.2]⟩
  exact lt_of_le_of_lt (measure_mono hsub) ((hS.image hR).measure_lt_top)

theorem lam_ae (hL : Lc μ Kp Ts) :
    ∀ᵐ x ∂((Measure.pi fun _ : Tri n => μ).withDensity BorelDiagonalWeight).map Tm, ∃ p ∈ BorelSubgroup₄ n K, p.val = of x := by
  haveI := hL.haar
  haveI := nullSingletonClass_of_localData hL
  have hd : Continuous (fun x : Mx n K => (of x).det) := by
    show Continuous (fun x : Matrix (Fin n) (Fin n) K => x.det)
    exact continuous_id.matrix_det
  have hS : MeasurableSet {x : Mx n K | IsUpperTriangularMatrix₂ (of x) ∧ (of x).det ≠ 0} := by
    rw [Set.ofPred_and]
    refine MeasurableSet.inter ?_ (hd.measurable (measurableSet_singleton 0).compl)
    simp only [IsUpperTriangularMatrix₂, Set.ofPred_forall]
    refine MeasurableSet.iInter fun d => MeasurableSet.iInter fun c => ?_
    by_cases h : c < d
    · simp only [h, true_implies]
      have hc : Continuous fun x : Mx n K => x d c := by fun_prop
      exact MeasurableSet.iInter fun _ => (isClosed_eq hc continuous_const).measurableSet
    · simp [h]
  refine Filter.Eventually.mono ((ae_map_iff continuous_triangularToMatrix.aemeasurable hS).2 ?_) fun x hx => ?_
  · refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    have hall : ∀ᵐ b ∂(Measure.pi fun _ : Tri n => μ), ∀ i : Fin n, b (dgT i) ≠ 0 :=
      ae_all_iff.2 fun i => Measure.ae_eval_ne (fun _ => μ) (dgT i) 0
    refine hall.mono fun b hb => ⟨isUpperTriangularMatrix_triangular b, ?_⟩
    show (tri b).det ≠ 0
    rw [det_eq_prod_diag_of_isUpperTriangularMatrix _ (isUpperTriangularMatrix_triangular b)]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by
      simp only [tri, of_apply, dif_pos (le_refl i)]; exact hb i
  · exact ⟨((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hx.2)).unit, hx.1, rfl⟩
end

end GeneralLinearForms.GodementJacquet.BorelIntegrationFormula
