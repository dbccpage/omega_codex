import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.Measurability
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2000
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

section Shuffle
variable {A B C D E F' G' H' P R : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  [MeasurableSpace D] [MeasurableSpace E] [MeasurableSpace F'] [MeasurableSpace G'] [MeasurableSpace H']
  [MeasurableSpace P] [MeasurableSpace R]
  (ma : Measure A) (mb : Measure B) (mc : Measure C) (md : Measure D) (me : Measure E) (mf : Measure F')
  (mg : Measure G') (mh : Measure H') (mp : Measure P) (mq : Measure R)
  [SFinite ma] [SFinite mb] [SFinite mc] [SFinite md] [SFinite me] [SFinite mf] [SFinite mg] [SFinite mh]
  [SFinite mp] [SFinite mq]

theorem measurePreserving_prod_prod_comm {M N M' N' : Type} [MeasurableSpace M] [MeasurableSpace N] [MeasurableSpace M'] [MeasurableSpace N']
    (μM : Measure M) (μN : Measure N) (μM' : Measure M') (μN' : Measure N') [SFinite μM] [SFinite μN] [SFinite μM']
    [SFinite μN'] :
    MeasurePreserving (fun q : (M × N) × (M' × N') => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((μM.prod μN).prod (μM'.prod μN')) ((μM.prod μM').prod (μN.prod μN')) := by
  have h1 := measurePreserving_prodAssoc μM μN (μM'.prod μN')
  have h2 := (MeasurePreserving.id μM).prod (measurePreserving_prodAssoc μN μM' μN').symm
  have h3 := (MeasurePreserving.id μM).prod ((Measure.measurePreserving_swap (μ := μN) (ν := μM')).prod
    (MeasurePreserving.id μN'))
  have h4 := (MeasurePreserving.id μM).prod (measurePreserving_prodAssoc μM' μN μN')
  have h5 := (measurePreserving_prodAssoc μM μM' (μN.prod μN')).symm
  convert h5.comp (h4.comp (h3.comp (h2.comp h1))) using 1
  funext w; rfl

theorem shuffle_mp :
    MeasurePreserving (fun w : ((A × B) × ((C × D) × ((E × F') × (G' × H')))) × (P × R) =>
      ((w.1.1.1, (w.1.2.1.1, (((w.1.2.2.1.1, w.1.2.1.2), w.1.2.2.1.2), ((w.1.2.2.2.1, w.2.2), w.1.2.2.2.2)))),
        (w.2.1, w.1.1.2)))
      (((ma.prod mb).prod ((mc.prod md).prod ((me.prod mf).prod (mg.prod mh)))).prod (mp.prod mq))
      ((ma.prod (mc.prod (((me.prod md).prod mf).prod ((mg.prod mq).prod mh)))).prod (mp.prod mb)) := by
  have s1 := measurePreserving_prod_prod_comm (ma.prod mb) ((mc.prod md).prod ((me.prod mf).prod (mg.prod mh))) mp mq
  have t1 := (measurePreserving_prodAssoc ma mb mp)
  have t2 := (MeasurePreserving.id ma).prod (Measure.measurePreserving_swap (μ := mb) (ν := mp))
  have u1 := measurePreserving_prodAssoc (mc.prod md) ((me.prod mf).prod (mg.prod mh)) mq
  have u2 := measurePreserving_prodAssoc mc md (((me.prod mf).prod (mg.prod mh)).prod mq)
  have v1 := (measurePreserving_prodAssoc md ((me.prod mf).prod (mg.prod mh)) mq).symm
  have v2 := (measurePreserving_prodAssoc md (me.prod mf) (mg.prod mh)).symm.prod (MeasurePreserving.id mq)
  have v3 := measurePreserving_prodAssoc (md.prod (me.prod mf)) (mg.prod mh) mq
  have w1 := (measurePreserving_prodAssoc md me mf).symm
  have w2 := (Measure.measurePreserving_swap (μ := md) (ν := me)).prod (MeasurePreserving.id mf)
  have x1 := measurePreserving_prodAssoc mg mh mq
  have x2 := (MeasurePreserving.id mg).prod (Measure.measurePreserving_swap (μ := mh) (ν := mq))
  have x3 := (measurePreserving_prodAssoc mg mq mh).symm
  have vv := (w2.comp w1).prod (x3.comp (x2.comp x1))
  have uu := (MeasurePreserving.id mc).prod (vv.comp (v3.comp (v2.comp v1)))
  have s2 := (t2.comp t1).prod (uu.comp (u2.comp u1))
  have y1 := measurePreserving_prodAssoc ma (mp.prod mb)
    (mc.prod (((me.prod md).prod mf).prod ((mg.prod mq).prod mh)))
  have y2 := (MeasurePreserving.id ma).prod (Measure.measurePreserving_swap (μ := mp.prod mb)
    (ν := mc.prod (((me.prod md).prod mf).prod ((mg.prod mq).prod mh))))
  have y3 := (measurePreserving_prodAssoc ma (mc.prod (((me.prod md).prod mf).prod ((mg.prod mq).prod mh)))
    (mp.prod mb)).symm
  convert y3.comp (y2.comp (y1.comp (s2.comp s1))) using 1
  funext w; rfl

end Shuffle
end ArtinGaloisProofs.StepLeftSideReduction
