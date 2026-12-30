import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FirstRowBlockMatrices

open NumberField IsDedekindDomain RamanujanSelberg MeasureTheory
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.GodementJacquet GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.MeasurePreservingFinCons

theorem measurePreserving_finCons {α : Type} [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν] (m : ℕ) :
    MeasurePreserving (fun p : α × (Fin m → α) => (Fin.cons p.1 p.2 : Fin (m + 1) → α)) (ν.prod (Measure.pi fun _ => ν)) (Measure.pi fun _ => ν) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0).symm
  have e : (fun p : α × (Fin m → α) => (Fin.cons p.1 p.2 : Fin (m + 1) → α)) = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) 0).symm := by
    funext p
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove]
  rw [e]
  exact h

theorem main : GodementJacquet.AdicCompletionProperMeasure → BlockDecompositionMeasurePreserving := by
  intro hlc k _ _ v μ _ m
  haveI := (hlc k v).1
  haveI : SigmaFinite μ := inferInstance
  have A := measurePreserving_finCons μ m
  have B1 := (measurePreserving_arrowProdEquivProdArrow (v.adicCompletion k) (Fin m → v.adicCompletion k) (Fin m) (fun _ => μ) (fun _ => Measure.pi fun _ : Fin m => μ)).symm
  have B2 := measurePreserving_pi (fun _ : Fin m => μ.prod (Measure.pi fun _ : Fin m => μ)) (fun _ : Fin m => Measure.pi fun _ : Fin (m + 1) => μ) (fun _ => A)
  have B := B2.comp B1
  have C := measurePreserving_finCons (Measure.pi fun _ : Fin (m + 1) => μ) m
  have D := C.comp (A.prod B)
  exact D

end GeneralLinearForms.Proofs₂.MeasurePreservingFinCons
