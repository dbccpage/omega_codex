import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMoveIntegrability.MovedIntegrand
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.ColumnMoveIntegrability

theorem ArtinGalois.EllipticWhittakerLocal.xColMoveInt_holds : ArtinGalois.EllipticWhittakerLocal.XColMoveInt := by
  unfold ArtinGalois.EllipticWhittakerLocal.XColMoveInt ArtinGalois.EllipticWhittakerLocal.ColMoveIntSt
  intro F k _ _ _ _ _ G Q n r j h2r hr0 hrj hjn hnj Φ a₁ a₂ h U f hI
  have : SigmaFinite Q.splitQuotientMeasure := sigmaFinite_qmeas Q
  have : SFinite (MixedParameterMeasure Q n r j) := sFinite_mixedMeasure Q
  refine transfer (MixedParameterMeasure Q n r j) (Measure.pi fun _ : Fin (j - 1 + r - n + 1) => Q.splitQuotientMeasure)
    (fun c q => Tm Q c q) (tmeas Q) (fun c => tmp Q h2r hr0 hrj hjn hnj c) _ _ (fun x => ?_) hI
  dsimp only
  rw [mixedIntegrand_columnMove Q h2r hr0 hrj hjn hnj Φ a₁ a₂ h U x.2 x.1, c1 Q h2r hr0 hrj hjn hnj x.2 x.1,
    c2 Q h2r hr0 hrj hjn hnj x.2 x.1]
