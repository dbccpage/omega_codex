import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.UnipotentCoordinates
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.QuotientMeasure

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentInvariantMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {m : ℕ} [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem core (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (ν' : Measure (ι → GL (Fin m) 𝕜)) [SFinite ν'] (h1 : ∀ᵐ g ∂ν', ∀ i, Uni (g i))
    (h2 : ∀ z : ι → GL (Fin m) 𝕜, (∀ i, Uni (z i)) → ν'.map (z * ·) = ν') :
    ∃ c : ℝ≥0∞, ν' = c • (Measure.pi fun _ : ι => Measure.pi fun _ : {p : Fin m × Fin m // p.1 < p.2} => μ).map fun u i => nN (u i) := by
  have := hμ
  obtain ⟨-, -, -, -, hL⟩ := GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.main GeneralLinearForms.Proofs₂.ArchimedeanShearInvariance.main 𝕜 μ hμ m
  set π := Measure.pi fun _ : ι => Measure.pi fun _ : {p : Fin m × Fin m // p.1 < p.2} => μ with hπ
  have p1 : SigmaFinite (Measure.pi fun _ : {p : Fin m × Fin m // p.1 < p.2} => μ) := inferInstance
  have p2 : (Measure.pi fun _ : {p : Fin m × Fin m // p.1 < p.2} => μ).IsOpenPosMeasure := inferInstance
  have p3 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : {p : Fin m × Fin m // p.1 < p.2} => μ) := inferInstance
  have q1 : SigmaFinite π := by rw [hπ]; infer_instance
  have q2 : π.IsOpenPosMeasure := by rw [hπ]; infer_instance
  have q3 : IsFiniteMeasureOnCompacts π := by rw [hπ]; infer_instance
  have hρ : Measurable (fun g : ι → GL (Fin m) 𝕜 => ph (ps g)) := measurable_unipotent_parametrisation.comp ps_meas
  set ν1 : Measure (UnipotentProductSubgroup 𝕜 ι m) := ν'.map (fun g => ph (ps g)) with hν1
  set ν2 : Measure (UnipotentProductSubgroup 𝕜 ι m) := π.map eH with hν2
  have sf2 : SigmaFinite ν2 := eH.sigmaFinite_map
  have i1 : ν1.IsMulLeftInvariant := ⟨fun h => by
    calc (ν'.map (fun g => ph (ps g))).map (h * ·) = ν'.map (fun g => h * ph (ps g)) := Measure.map_map (measurable_const_mul h) hρ
      _ = ν'.map (fun g => ph (ps (h.val * g))) := Measure.map_congr (h1.mono fun g hg => by
          apply Subtype.ext
          show h.val * (ph (ps g)).val = (ph (ps (h.val * g))).val
          rw [ph_ps_val_of_Uni g hg, ph_ps_val_of_Uni _ ((UnipotentProductSubgroup 𝕜 ι m).mul_mem h.2 (show g ∈ UnipotentProductSubgroup 𝕜 ι m from hg))])
      _ = (ν'.map (h.val * ·)).map (fun g => ph (ps g)) := (Measure.map_map hρ (measurable_const_mul h.val)).symm
      _ = _ := by rw [h2 h.val h.2]⟩
  have i2 : ν2.IsMulLeftInvariant := ⟨fun h => by
    have mp : MeasurePreserving (fun (u : ι → {p : Fin m × Fin m // p.1 < p.2} → 𝕜) i => cN (h.val i * nN (u i))) π π :=
      measurePreserving_pi _ _ fun i => (hL (h.val i) (h.2 i)).2
    calc (π.map eH).map (h * ·) = π.map (fun u => h * eH u) := Measure.map_map (measurable_const_mul h) eH.measurable
      _ = π.map (fun u => eH (fun i => cN (h.val i * nN (u i)))) := by
          congr 1; funext u
          apply Subtype.ext; funext i
          exact (unipotentOfCoords_coords _ (GeneralLinearForms.Proofs₂.ModulusPowerProductNorm.uni_mul (h.2 i) (nN_uni _))).symm
      _ = (π.map (fun u i => cN (h.val i * nN (u i)))).map eH := (Measure.map_map eH.measurable mp.measurable).symm
      _ = _ := by rw [mp.map_eq]⟩
  set s : Set (UnipotentProductSubgroup 𝕜 ι m) := eH.symm ⁻¹' Metric.closedBall 0 1 with hs
  have sm : MeasurableSet s := eH.symm.measurable Metric.isClosed_closedBall.measurableSet
  have e2 : ν2 s = π (Metric.closedBall 0 1) := by
    rw [hν2, eH.map_apply, hs, ← Set.preimage_comp]; simp
  have hu := uniq ν1 ν2 sm (by rw [e2]; exact (Metric.measure_closedBall_pos π 0 one_pos).ne')
    (by rw [e2]; exact (isCompact_closedBall 0 1).measure_lt_top.ne)
  refine ⟨ν1 s / ν2 s, ?_⟩
  have a1 : ν1.map Subtype.val = ν' := by
    rw [hν1, Measure.map_map measurable_subtype_coe hρ]
    conv_rhs => rw [← Measure.map_id (μ := ν')]
    exact Measure.map_congr (h1.mono fun g hg => ph_ps_val_of_Uni g hg)
  have a2 : ν2.map Subtype.val = π.map fun u i => nN (u i) := by
    rw [hν2, Measure.map_map measurable_subtype_coe eH.measurable]; rfl
  rw [← a2, ← Measure.map_smul _ measurable_subtype_coe.aemeasurable, ← hu, a1]

theorem main : ArchimedeanParameters.ArchimedeanGLProductIdentification → UnipotentInvariantMeasureIsProduct := by
  intro hS k _ _ 𝕜 _ _ _ ι _ A μ hμ m ni _ hu hinv
  obtain ⟨hb, hc, -, hU⟩ := hS k 𝕜 ι A m
  refine core μ hμ (ni.map (gP A)) ?_ fun z hz => ?_
  · rw [ae_map_iff hc.measurable.aemeasurable measurableSet_forall_unipotent]
    exact hu.mono fun x hx => (hU x).1 hx
  · obtain ⟨x, rfl⟩ := hb.2 z
    have cx : Measurable (x * · : GL (Fin m) (EE k) → _) := (continuous_const.mul continuous_id).measurable
    calc (ni.map (gP A)).map (gP A x * ·) = ni.map (fun y => gP A x * gP A y) := Measure.map_map (measurable_const_mul _) hc.measurable
      _ = ni.map (fun y => gP A (x * y)) := by
          congr 1; funext y; funext i; exact (map_mul (A.gI i) x y).symm
      _ = (ni.map (x * ·)).map (gP A) := (Measure.map_map hc.measurable cx).symm
      _ = _ := by rw [hinv x ((hU x).2 hz)]

end GeneralLinearForms.Proofs₂.UnipotentInvariantMeasure
