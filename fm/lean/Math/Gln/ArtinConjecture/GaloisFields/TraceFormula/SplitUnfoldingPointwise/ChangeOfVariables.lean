import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfoldingPointwise.SideMeasure
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnfolding
open ArtinGalois.EllipticWhittakerLocal

section shuffle
variable {A B C D' E : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D']
  [MeasurableSpace E] (μa : Measure A) (μb : Measure B) (μc : Measure C) (μd : Measure D') (μe : Measure E)
  [SigmaFinite μa] [SigmaFinite μb] [SigmaFinite μc] [SigmaFinite μd] [SigmaFinite μe]

theorem measurePreserving_shuffle_ac_bd : MeasurePreserving (fun q : (A × B) × (C × D') => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
    ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 := measurePreserving_shuffle_a_cb_d μa μb μc μd
  have h2 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)
  have h3 := (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm MeasurableEquiv.prodAssoc
  have h4 := h3.comp (h2.comp h1)
  convert h4 using 1
  funext q; rfl

theorem measurePreserving_shuffle_ad_be_c : MeasurePreserving (fun q : (A × B) × (C × (D' × E)) => (((q.1.1, q.2.2.1), (q.1.2, q.2.2.2)), q.2.1))
    ((μa.prod μb).prod (μc.prod (μd.prod μe))) (((μa.prod μd).prod (μb.prod μe)).prod μc) := by
  have h1 := (MeasurePreserving.id (μa.prod μb)).prod (Measure.measurePreserving_swap (μ := μc) (ν := μd.prod μe))
  have h2 := (measurePreserving_prodAssoc (μa.prod μb) (μd.prod μe) μc).symm MeasurableEquiv.prodAssoc
  have h3 := (measurePreserving_shuffle_ac_bd μa μb μd μe).prod (MeasurePreserving.id μc)
  have h4 := h3.comp (h2.comp h1)
  convert h4 using 1
  funext q; rfl

theorem measurePreserving_shuffle_ca_eb_d : MeasurePreserving (fun q : ((A × B) × (C × D')) × E => ((q.1.2.1, q.1.1.1), ((q.2, q.1.1.2), q.1.2.2)))
    (((μa.prod μb).prod (μc.prod μd)).prod μe) ((μc.prod μa).prod ((μe.prod μb).prod μd)) := by
  have h1 := (measurePreserving_shuffle_ac_bd μa μb μc μd).prod (MeasurePreserving.id μe)
  have h2 := ((Measure.measurePreserving_swap (μ := μa) (ν := μc)).prod (MeasurePreserving.id (μb.prod μd))).prod
    (MeasurePreserving.id μe)
  have h3 := measurePreserving_prodAssoc (μc.prod μa) (μb.prod μd) μe
  have h4 := (MeasurePreserving.id (μc.prod μa)).prod (measurePreserving_prodAssoc μb μd μe)
  have h5 := (MeasurePreserving.id (μc.prod μa)).prod ((MeasurePreserving.id μb).prod
    (Measure.measurePreserving_swap (μ := μd) (ν := μe)))
  have h6 := (MeasurePreserving.id (μc.prod μa)).prod ((measurePreserving_prodAssoc μb μe μd).symm MeasurableEquiv.prodAssoc)
  have h7 := (MeasurePreserving.id (μc.prod μa)).prod ((Measure.measurePreserving_swap (μ := μb) (ν := μe)).prod
    (MeasurePreserving.id μd))
  have h8 := h7.comp (h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1)))))
  convert h8 using 1
  funext q; rfl

end shuffle

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

def unfoldingChangeOfVariables {n r : ℕ} (h : 2 * r < n) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (q : ((Fin r → Q.x.K) × (Fin r → Q.x.K)) × ((QL.TA n r → Q.x.K) × (((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)) ×
      ((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K))))) :
    ((QL.Tri r → Q.x.K) × (QL.Tri r → Q.x.K)) × (((QL.InertMiddleCoordinates n r → Q.x.K) × (QL.OffBlockIndex n r → Q.x.K)) × (QL.OffBlockIndex n r → Q.x.K)) :=
  ((triInv r (lowerRightBlockCoords Q h q.2.2.2.1), triInv r (lowerRightBlockCoords Q h q.2.2.1.1)),
    ((middleCoordsOf Q q.2.1, outerCoordsOf Q h a₁ ((-(2 * Q.dv)) • a₁)⁻¹ q.1.1 q.2.2.1.1 q.2.2.1.2),
      outerCoordsOf Q h a₂ ((2 * Q.dv) • a₂)⁻¹ q.1.2 q.2.2.2.1 q.2.2.2.2))

theorem phi_map {n r : ℕ} (h : 2 * r < n) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) (h₁ : IsUnit a₁.det) (h₂ : IsUnit a₂.det) :
    Measurable (unfoldingChangeOfVariables Q h a₁ a₂) ∧
    (((Measure.pi fun _ : Fin r => Q.D.dx).prod (Measure.pi fun _ : Fin r => Q.D.dx)).prod (Q.SplitOrbitalMeasure n r)).map (unfoldingChangeOfVariables Q h a₁ a₂) =
      ENNReal.ofReal ((‖a₁.det‖ * ‖a₂.det‖) ^ (n - r - 1)) •
        (((Measure.pi fun _ : QL.Tri r => Q.D.dx).prod (Measure.pi fun _ : QL.Tri r => Q.D.dx)).prod (Q.SplitSliceProductMeasure n r)) := by
  have := Q.D.haar
  obtain ⟨m₁, s₁⟩ := side_map Q h a₁ ((-(2 * Q.dv)) • a₁)⁻¹ h₁
  obtain ⟨m₂, s₂⟩ := side_map Q h a₂ ((2 * Q.dv) • a₂)⁻¹ h₂
  have hR1 := measurePreserving_shuffle_ad_be_c (Measure.pi fun _ : Fin r => Q.D.dx) (Measure.pi fun _ : Fin r => Q.D.dx)
    (Measure.pi fun _ : QL.TA n r => Q.splitQuotientMeasure)
    ((Measure.pi fun _ : QL.UpperTriangularTailIndex n r => Q.D.dx).prod (Measure.pi fun _ : Fin r × Fin (n - r - 1) => Q.D.dx))
    ((Measure.pi fun _ : QL.UpperTriangularTailIndex n r => Q.D.dx).prod (Measure.pi fun _ : Fin r × Fin (n - r - 1) => Q.D.dx))
  have hR2 := measurePreserving_shuffle_ca_eb_d (Measure.pi fun _ : QL.Tri r => Q.D.dx) (Measure.pi fun _ : QL.OffBlockIndex n r => Q.D.dx)
    (Measure.pi fun _ : QL.Tri r => Q.D.dx) (Measure.pi fun _ : QL.OffBlockIndex n r => Q.D.dx) (Measure.pi fun _ : QL.InertMiddleCoordinates n r => Q.splitQuotientMeasure)
  have hM := reidx_mp Q.splitQuotientMeasure (middleIndexEquiv n r)
  have eM : (fun v : QL.TA n r → Q.x.K => fun i' => v (middleIndexEquiv n r i')) = middleCoordsOf Q := rfl
  rw [eM] at hM
  let mid := Prod.map (Prod.map (oneSidedChangeOfVariables Q h a₁ ((-(2 * Q.dv)) • a₁)⁻¹) (oneSidedChangeOfVariables Q h a₂ ((2 * Q.dv) • a₂)⁻¹)) (middleCoordsOf Q (n := n) (r := r))
  have hmid : Measurable mid := (m₁.prodMap m₂).prodMap hM.measurable
  have e : unfoldingChangeOfVariables Q h a₁ a₂ = (fun q : ((_ × _) × (_ × _)) × _ => ((q.1.2.1, q.1.1.1), ((q.2, q.1.1.2), q.1.2.2))) ∘ mid ∘
      (fun q : (_ × _) × (_ × (_ × _)) => (((q.1.1, q.2.2.1), (q.1.2, q.2.2.2)), q.2.1)) := by
    funext q; rfl
  haveI i0 : SigmaFinite (Measure.pi fun _ : Fin r => Q.D.dx) := inferInstance
  haveI i1 : SigmaFinite ((Measure.pi fun _ : Fin r => Q.D.dx).prod ((Measure.pi fun _ : QL.UpperTriangularTailIndex n r => Q.D.dx).prod
      (Measure.pi fun _ : Fin r × Fin (n - r - 1) => Q.D.dx))) := inferInstance
  haveI i2 : SigmaFinite (((Measure.pi fun _ : Fin r => Q.D.dx).prod ((Measure.pi fun _ : QL.UpperTriangularTailIndex n r => Q.D.dx).prod
      (Measure.pi fun _ : Fin r × Fin (n - r - 1) => Q.D.dx))).prod ((Measure.pi fun _ : Fin r => Q.D.dx).prod
      ((Measure.pi fun _ : QL.UpperTriangularTailIndex n r => Q.D.dx).prod (Measure.pi fun _ : Fin r × Fin (n - r - 1) => Q.D.dx)))) := inferInstance
  have hmm : (((((Measure.pi fun _ : Fin r => Q.D.dx).prod ((Measure.pi fun _ : QL.UpperTriangularTailIndex n r => Q.D.dx).prod
      (Measure.pi fun _ : Fin r × Fin (n - r - 1) => Q.D.dx))).prod ((Measure.pi fun _ : Fin r => Q.D.dx).prod
      ((Measure.pi fun _ : QL.UpperTriangularTailIndex n r => Q.D.dx).prod (Measure.pi fun _ : Fin r × Fin (n - r - 1) => Q.D.dx)))).prod
      (Measure.pi fun _ : QL.TA n r => Q.splitQuotientMeasure))).map mid =
      ENNReal.ofReal ((‖a₁.det‖ * ‖a₂.det‖) ^ (n - r - 1)) •
      ((((Measure.pi fun _ : QL.Tri r => Q.D.dx).prod (Measure.pi fun _ : QL.OffBlockIndex n r => Q.D.dx)).prod
        ((Measure.pi fun _ : QL.Tri r => Q.D.dx).prod (Measure.pi fun _ : QL.OffBlockIndex n r => Q.D.dx))).prod
        (Measure.pi fun _ : QL.InertMiddleCoordinates n r => Q.splitQuotientMeasure)) := by
    rw [← Measure.map_prod_map _ _ (m₁.prodMap m₂) hM.measurable, ← Measure.map_prod_map _ _ m₁ m₂, s₁, s₂, hM.map_eq,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_smul_left, mul_pow,
      ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal _)]
  refine ⟨e ▸ hR2.measurable.comp (hmid.comp hR1.measurable), ?_⟩
  rw [QS.SplitOrbitalMeasure, e, ← Measure.map_map hR2.measurable (hmid.comp hR1.measurable), ← Measure.map_map hmid hR1.measurable,
    hR1.map_eq, hmm, Measure.map_smul (hf := hR2.measurable.aemeasurable), hR2.map_eq]
  rfl

end ArtinGaloisProofs.SplitUnfolding
