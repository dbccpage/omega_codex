import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.Shuffle
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2000
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

section Maps
variable {n r j : ℕ} (H : IsLevelReductionRange n r j)

def levelLastRowSumEquiv : (Fin (j - 1 - r) × Fin r) ⊕ Fin r ≃ Fin (j - r) × Fin r := lastRowSumEquiv (by have := H.2.1; omega)
def deltaIndexLevelEquiv : QL.TYd n r (j - 1) ⊕ Fin (n - j) ≃ QL.TYd n r j := tydLevelSplitEquiv H.1 H.2.1 H.2.2.1 H.2.2.2
def baseIndexLevelEquiv : QL.TYk n r j ⊕ Fin (n - j) ≃ QL.TYk n r (j - 1) := tykLevelSplitEquiv H.1 H.2.1 H.2.2.1 H.2.2.2

def SR (q : MixedParameterSpace Q n r j × RowVectorPair Q n r j) : BlockSectionParams Q n r j × RowVectorPair Q n r j :=
  ((splitE (levelLastRowSumEquiv H) q.1.1, (splitE (deltaIndexLevelEquiv H) q.1.2.1, q.1.2.2)), q.2)

def LeftSidePushforwardPoint (w : BlockSectionParams Q n r j × RowVectorPair Q n r j) :
    ((Fin (j - 1 - r) × Fin r → Q.x.K) × ((QL.TYd n r (j - 1) → Q.x.K) × (((QL.TYk n r (j - 1) → Q.x.K) ×
      (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)) × ((QL.TYk n r (j - 1) → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K))))) ×
    ((Fin r → Q.x.K) × (Fin r → Q.x.K)) :=
  ((w.1.1.1, (w.1.2.1.1, (((splitE (baseIndexLevelEquiv H)).symm (w.1.2.2.1.1, w.1.2.1.2), w.1.2.2.1.2),
    ((splitE (baseIndexLevelEquiv H)).symm (w.1.2.2.2.1, w.2.2), w.1.2.2.2.2)))), (w.2.1, w.1.1.2))

theorem measurePreserving_to_splitQuotientMeasure_prod : MeasurePreserving (SR Q H) ((MixedParameterMeasure Q n r j).prod (muExt Q n r j))
    ((muCore Q n r j Q.splitQuotientMeasure).prod (muExt Q n r j)) := by
  have : Q.splitQuotientMeasure.IsAddHaarMeasure := splitQuotientMeasure_haar' Q
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  unfold MixedParameterMeasure
  exact ((split_mp (levelLastRowSumEquiv H) Q.splitQuotientMeasure).prod ((split_mp (deltaIndexLevelEquiv H) Q.splitQuotientMeasure).prod (MeasurePreserving.id _))).prod
    (MeasurePreserving.id _)

theorem measurePreserving_to_factoredOrbitalMeasure_pred : MeasurePreserving (LeftSidePushforwardPoint Q H) ((muCore Q n r j Q.D.dx).prod (muExt Q n r j))
    ((Q.FactoredOrbitalMeasure n r (j - 1)).prod (mu2 Q r)) := by
  have : Q.splitQuotientMeasure.IsAddHaarMeasure := splitQuotientMeasure_haar' Q
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  have sh := shuffle_mp (Measure.pi fun _ : Fin (j - 1 - r) × Fin r => Q.splitQuotientMeasure) (Measure.pi fun _ : Fin r => Q.D.dx)
    (Measure.pi fun _ : QL.TYd n r (j - 1) => Q.splitQuotientMeasure) (Measure.pi fun _ : Fin (n - j) => Q.D.dx)
    (Measure.pi fun _ : QL.TYk n r j => Q.D.dx) (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)
    (Measure.pi fun _ : QL.TYk n r j => Q.D.dx) (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)
    (Measure.pi fun _ : Fin r => Q.D.dx) (Measure.pi fun _ : Fin (n - j) => Q.D.dx)
  have jn := (split_mp (baseIndexLevelEquiv H) Q.D.dx).symm
  have J := ((MeasurePreserving.id (Measure.pi fun _ : Fin (j - 1 - r) × Fin r => Q.splitQuotientMeasure)).prod
    ((MeasurePreserving.id (Measure.pi fun _ : QL.TYd n r (j - 1) => Q.splitQuotientMeasure)).prod
      ((jn.prod (MeasurePreserving.id (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx))).prod
        (jn.prod (MeasurePreserving.id (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)))))).prod
    (MeasurePreserving.id ((Measure.pi fun _ : Fin r => Q.D.dx).prod (Measure.pi fun _ : Fin r => Q.D.dx)))
  unfold QS.FactoredOrbitalMeasure
  convert J.comp sh using 1
  funext w; rfl

theorem pi_splitQuotientMeasure {ι : Type} [Fintype ι] : Measure.pi (fun _ : ι => Q.splitQuotientMeasure) =
    (ENNReal.ofReal (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ Fintype.card ι) • Measure.pi fun _ : ι => Q.D.dx := by
  have : Q.splitQuotientMeasure.IsAddHaarMeasure := splitQuotientMeasure_haar' Q
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  have : SigmaFinite (ENNReal.ofReal (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) • Q.D.dx) :=
    (inferInstance : SigmaFinite Q.splitQuotientMeasure)
  exact pi_smul_const Q.D.dx _

theorem muCore_q : muCore Q n r j Q.splitQuotientMeasure =
    (ENNReal.ofReal (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ r *
      ENNReal.ofReal (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ (n - j)) • muCore Q n r j Q.D.dx := by
  have : Q.splitQuotientMeasure.IsAddHaarMeasure := splitQuotientMeasure_haar' Q
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  simp only [muCore]
  rw [pi_splitQuotientMeasure Q (ι := Fin r), pi_splitQuotientMeasure Q (ι := Fin (n - j)), Fintype.card_fin, Fintype.card_fin]
  simp only [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  rw [mul_comm]

theorem map_Psi (a₁ g₂ : Q.x.G r) :
    ((MixedParameterMeasure Q n r j).prod (muExt Q n r j)).map (LeftSidePushforwardPoint Q H ∘ Sig Q H a₁ g₂ ∘ SR Q H) =
      ((ENNReal.ofReal (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ r *
        ENNReal.ofReal (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ (n - j)) *
        (ENNReal.ofReal ‖a₁.val.det‖⁻¹ * ENNReal.ofReal ‖(-g₂).val.det‖⁻¹)) •
        (Q.FactoredOrbitalMeasure n r (j - 1)).prod (mu2 Q r) := by
  have : Q.splitQuotientMeasure.IsAddHaarMeasure := splitQuotientMeasure_haar' Q
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  rw [← Measure.map_map (measurePreserving_to_factoredOrbitalMeasure_pred Q H).measurable ((meas_Sig Q H a₁ g₂).comp (measurePreserving_to_splitQuotientMeasure_prod Q H).measurable),
    ← Measure.map_map (meas_Sig Q H a₁ g₂) (measurePreserving_to_splitQuotientMeasure_prod Q H).measurable, (measurePreserving_to_splitQuotientMeasure_prod Q H).map_eq, muCore_q,
    Measure.prod_smul_left, Measure.map_smul (hf := (meas_Sig Q H a₁ g₂).aemeasurable), map_Sig]
  rw [Measure.map_smul (hf := (measurePreserving_to_factoredOrbitalMeasure_pred Q H).measurable.aemeasurable),
    Measure.map_smul (hf := (measurePreserving_to_factoredOrbitalMeasure_pred Q H).measurable.aemeasurable)]
  rw [(measurePreserving_to_factoredOrbitalMeasure_pred Q H).map_eq, smul_smul]

end Maps
end ArtinGaloisProofs.StepLeftSideReduction
