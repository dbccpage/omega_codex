import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMoveIntegrability.Measurability
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnMoveIntegrability
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

section
variable {n r j : ℕ} (h2r : 2 * r < n) (hr0 : 0 < r) (hrj : r < j) (hjn : j < n) (hnj : n < j + r)
include h2r hr0 hrj hjn hnj

theorem tmp (c : Fin (j - 1 + r - n + 1) → Q.x.K) : MeasurePreserving (Tm Q c) (MixedParameterMeasure Q n r j) (MixedParameterMeasure Q n r j) := by
  have := sigmaFinite_split_dx Q
  have := sigmaFinite_qmeas Q
  have := dinv Q
  have := splitQuotientMeasure_isAddLeftInvariant Q
  have : SigmaFinite (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : QL.TYk n r j => Q.D.dx) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : QL.TYd n r j => Q.splitQuotientMeasure) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin (j - r) × Fin r => Q.splitQuotientMeasure) := inferInstance
  have : SFinite ((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)) := inferInstance
  have : SFinite (((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)).prod ((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx))) := inferInstance
  have : SFinite ((Measure.pi fun _ : QL.TYd n r j => Q.splitQuotientMeasure).prod (((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)).prod ((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)))) := inferInstance
  have G1 : MeasurePreserving (fun w : (QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K) =>
      (w.1, movedFirstZ Q c w.1 w.2))
      ((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx))
      ((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)) :=
    MeasurePreserving.skew_product (MeasurePreserving.id _) (measurable_movedFirstZ Q measurable_const measurable_fst measurable_snd)
      (Filter.Eventually.of_forall fun yk => (measurePreserving_movedFirstZ Q h2r hr0 hrj hjn hnj c yk).map_eq)
  have G2 : MeasurePreserving (fun w : (QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K) =>
      (w.1, movedSecondZ Q c w.1 w.2))
      ((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx))
      ((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)) := by
    refine MeasurePreserving.skew_product (MeasurePreserving.id _) (measurable_movedSecondZ Q measurable_const measurable_fst measurable_snd)
      (Filter.Eventually.of_forall fun yk => ?_)
    have e : movedSecondZ Q c yk = fun z => z + (fun p : Fin r × Fin (n - (j - 1) - 1) => -(cHat Q r c p.1 * sectionUnipotentRowEntry Q yk p.2)) := by
      funext z p; simp only [movedSecondZ, Pi.add_apply, sub_eq_add_neg]
    rw [e]
    exact (trans_mp Q.D.dx _).map_eq
  have hW : ∀ X : Fin (j - r) × Fin r → Q.x.K, MeasurePreserving
      (fun w : (QL.TYd n r j → Q.x.K) × (((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)) ×
        ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K))) =>
        (w.1 + shF Q c X w.2.1.1, ((w.2.1.1, movedFirstZ Q c w.2.1.1 w.2.1.2), (w.2.2.1, movedSecondZ Q c w.2.2.1 w.2.2.2))))
      ((Measure.pi fun _ : QL.TYd n r j => Q.splitQuotientMeasure).prod (((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod
        (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)).prod ((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod
        (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx))))
      ((Measure.pi fun _ : QL.TYd n r j => Q.splitQuotientMeasure).prod (((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod
        (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)).prod ((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod
        (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)))) := by
    intro X
    have hA := (MeasurePreserving.id (Measure.pi fun _ : QL.TYd n r j => Q.splitQuotientMeasure)).prod (G1.prod G2)
    have hB := skew_mp (Measure.pi fun _ : QL.TYd n r j => Q.splitQuotientMeasure) (((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod
        (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)).prod ((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod
        (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)))
      (fun (rest : ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)) ×
        ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K))) (yd : QL.TYd n r j → Q.x.K) =>
          yd + shF Q c X rest.1.1)
      (measurable_snd.add (sh_meas Q measurable_const measurable_const (measurable_fst.comp (measurable_fst.comp measurable_fst))))
      (fun rest => trans_mp Q.splitQuotientMeasure _)
    exact hB.comp hA
  have Φ1 := MeasurePreserving.skew_product (MeasurePreserving.id (Measure.pi fun _ : Fin (j - r) × Fin r => Q.splitQuotientMeasure))
    (g := fun (X : Fin (j - r) × Fin r → Q.x.K) (w : (QL.TYd n r j → Q.x.K) × (((QL.TYk n r j → Q.x.K) ×
        (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)) × ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)))) =>
        (w.1 + shF Q c X w.2.1.1, ((w.2.1.1, movedFirstZ Q c w.2.1.1 w.2.1.2), (w.2.2.1, movedSecondZ Q c w.2.2.1 w.2.2.2))))
    ?_ (Filter.Eventually.of_forall fun X => (hW X).map_eq)
  · have Φ2 := (mpX Q h2r hr0 hrj hjn hnj c).prod (MeasurePreserving.id ((Measure.pi fun _ : QL.TYd n r j => Q.splitQuotientMeasure).prod
      (((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod
        (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)).prod ((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod
        (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)))))
    exact Φ2.comp Φ1
  · refine Measurable.prodMk ((measurable_fst.comp measurable_snd).add (sh_meas Q measurable_const measurable_fst
      (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))) (Measurable.prodMk
        (Measurable.prodMk ?_ ?_) (Measurable.prodMk ?_ ?_))
    · exact measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
    · exact measurable_movedFirstZ Q measurable_const (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
        (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    · exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    · exact measurable_movedSecondZ Q measurable_const (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
end

end ArtinGaloisProofs.ColumnMoveIntegrability
