import Gln.ArtinConjecture.GaloisFields.TraceFormula.MixedIntegrability.FourierSubstitution
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.MixedParameterIntegrability
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal.QS ArtinGaloisProofs.SplitOrbitStepPositive

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

abbrev LevelParameters {G : Glob F k} (Q : QS G) (n r j : ℕ) : Type :=
  (Fin (j - r) × Fin r → Q.x.K) × ((QL.TYd n r j → Q.x.K) × (((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)) ×
    ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))))

set_option synthInstance.maxHeartbeats 200000 in
theorem joint_moved (hOJ : SplitOrbitalJointIntegrable (F := F) (k := k)) (G : Glob F k) (Q : QS G) (n r j : ℕ) (h2r : 2 * r < n)
    (hr0 : 0 < r) (hrj : r < j) (hjn : j < n) (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ)
    (hΦ : Q.Test ω Φ) (η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ) (h1 : IsLocallyConstant η)
    (h2 : HasCompactSupport η) (g₁ g₂ : Q.x.G r) :
    Integrable (fun x : (QL.Tri (j + r - n + 1) → Q.x.K) × MixedParameterSpace Q n r j =>
        MixedIntegrand Q n r j Φ g₁.val g₂.val x.1 x.2 *
          SR Q n r j η g₁.val g₂.val x.1 (firstColumn Q x.2.2.2.1.2) (firstColumn Q x.2.2.2.2.2))
      ((Measure.pi fun _ => Q.splitQuotientMeasure).prod (MixedParameterMeasure Q n r j)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  have : Q.splitQuotientMeasure.IsAddHaarMeasure := splitQuotientMeasure_haar Q
  have : SigmaFinite Q.D.dx := inferInstance
  have : SigmaFinite Q.splitQuotientMeasure := inferInstance
  have : SigmaFinite (Q.FactoredOrbitalMeasure (m + 1) (r' + 1) j) := by unfold QS.FactoredOrbitalMeasure; infer_instance
  have : SigmaFinite (muP Q.D (r' + 1)) := by unfold muP; infer_instance
  let M := fun a : (QL.Tri (j + (r' + 1) - (m + 1) + 1) → Q.x.K) × LevelParameters Q (m + 1) (r' + 1) j =>
    (Q.factoredUnipotentSection (m + 1) (r' + 1) j a.2.1 a.2.2.1 a.2.2.2.1.1 a.2.2.2.1.2 *
      upperLeftBlockEmbed (m + 1) (Q.upperLeftEmbedSplit (j + (r' + 1) - (m + 1) + 1) (r' + 1) (Q.uT a.1) * g₁.val))⁻¹ *
      Q.sX (m + 1) (r' + 1) (Q.shiftedIndicatorMatrix (m + 1) (r' + 1) j) *
      (Q.factoredUnipotentSection (m + 1) (r' + 1) j 0 0 a.2.2.2.2.1 a.2.2.2.2.2 * upperLeftBlockEmbed (m + 1) g₂.val)
  let χ := fun a : (QL.Tri (j + (r' + 1) - (m + 1) + 1) → Q.x.K) × LevelParameters Q (m + 1) (r' + 1) j =>
    conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection (m + 1) (r' + 1) j a.2.1 a.2.2.1 a.2.2.2.1.1 a.2.2.2.1.2)) *
      Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection (m + 1) (r' + 1) j 0 0 a.2.2.2.2.1 a.2.2.2.2.2)
  let S0 := fun z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K) =>
    ∫ y, η y * (Q.D.ψ (-(∑ i, y.1 i * z.1 i) + ∑ i, y.2 i * z.2 i) : ℂ) ∂muP Q.D (r' + 1)
  have hw : IsLocallyConstant S0 ∧ HasCompactSupport S0 := pairHat_lc_cs Q.D h1 h2
  have hF : ∀ b : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K),
      Integrable (fun a => Φ ((upperUnipotentColumn (m + 1) (r' + 1) j b.1)⁻¹ * M a * upperUnipotentColumn (m + 1) (r' + 1) j b.2) * χ a)
        ((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Q.FactoredOrbitalMeasure (m + 1) (r' + 1) j)) := by
    intro b
    have ht := test_translate Q ω Φ hΦ (upperUnipotentColumn (m + 1) (r' + 1) j b.1) (upperUnipotentColumn (m + 1) (r' + 1) j b.2)
      (isUnit_det_colUnipotent _ _ _ hrj.le _) (isUnit_det_colUnipotent _ _ _ hrj.le _)
    have := hOJ G m r' h2r Q ω _ ht j hrj.le hjn g₁ g₂
    refine this.congr (Filter.Eventually.of_forall fun a => ?_)
    simp only [QS.FactoredOrbitalIntegrand, M, χ]
    ring
  obtain ⟨V, hV, hinv⟩ := hΦ.1
  have hJ0 := joint_int2 Q ((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Q.FactoredOrbitalMeasure (m + 1) (r' + 1) j)) (muP Q.D (r' + 1))
    Φ V hV hinv M χ (fun z => upperUnipotentColumn (m + 1) (r' + 1) j z.1) (fun z => upperUnipotentColumn (m + 1) (r' + 1) j z.2)
    ((continuous_colUnipotent _ _ j hrj.le).comp continuous_fst) ((continuous_colUnipotent _ _ j hrj.le).comp continuous_snd)
    (fun _ => isUnit_det_colUnipotent _ _ _ hrj.le _) (fun _ => isUnit_det_colUnipotent _ _ _ hrj.le _) S0
    (hw.1.continuous.integrable_of_hasCompactSupport hw.2) hw.2 hF
  have hA : ∀ i c, Measurable fun a : (QL.Tri (j + (r' + 1) - (m + 1) + 1) → Q.x.K) × LevelParameters Q (m + 1) (r' + 1) j =>
      (cornerG Q (j + (r' + 1) - (m + 1) + 1) (r' + 1) a.1 g₁).val i c := fun i c =>
    ((((continuous_upperLeftEmbedSplit_unitriangular Q (j + (r' + 1) - (m + 1) + 1) (r' + 1)).matrix_mul continuous_const).matrix_elem i c).measurable.comp measurable_fst :)
  have hAi : ∀ i c, Measurable fun a : (QL.Tri (j + (r' + 1) - (m + 1) + 1) → Q.x.K) × LevelParameters Q (m + 1) (r' + 1) j =>
      (cornerG Q (j + (r' + 1) - (m + 1) + 1) (r' + 1) a.1 g₁)⁻¹.val i c := fun i c => by
    simp only [corner_inv]
    exact (((((continuous_upperLeftEmbedSplit_unitriangular Q (j + (r' + 1) - (m + 1) + 1) (r' + 1)).matrix_mul continuous_const).matrix_adjugate.const_smul
      (Ring.inverse g₁.val.det)).matrix_elem
      i c).measurable.comp measurable_fst :)
  have hd : ∀ a : (QL.Tri (j + (r' + 1) - (m + 1) + 1) → Q.x.K) × LevelParameters Q (m + 1) (r' + 1) j,
      ‖(cornerG Q (j + (r' + 1) - (m + 1) + 1) (r' + 1) a.1 g₁).val.det‖ = ‖g₁.val.det‖ := fun a => by
    rw [cornerG_val, det_mul, det_upperLeftEmbedSplit_uT, one_mul]
  have hsk := skew_int Q.D ((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Q.FactoredOrbitalMeasure (m + 1) (r' + 1) j))
    (fun a => cornerG Q (j + (r' + 1) - (m + 1) + 1) (r' + 1) a.1 g₁) hA hAi ‖g₁.val.det‖
    (norm_pos_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero g₁)) hd g₂
    (fun x => MixedIntegrand Q (m + 1) (r' + 1) j Φ g₁.val g₂.val x.1.1 (mergeP Q x.1.2 x.2) *
      SR Q (m + 1) (r' + 1) j η g₁.val g₂.val x.1.1 x.2.1 x.2.2)
    ((hJ0.const_mul ((‖g₁.val.det‖⁻¹ * ‖g₂.val.det‖⁻¹ : ℝ) : ℂ)).congr (Filter.Eventually.of_forall fun q => by
      simp only
      rw [sr_subst Q (m + 1) (r' + 1) j η g₁ g₂]
      simp only [MixedIntegrand, mergeP, M, χ]
      rw [redR_matrix Q (m + 1) (r' + 1) j hrj hjn, psiS_factoredUnipotentSection Q _ _ j hrj, psiS_factoredUnipotentSection Q _ _ j hrj]
      simp only [cornerG_val, S0]
      ring))
  have hm : m + 1 - (j - 1) - 1 = m + 1 - j - 1 + 1 := by omega
  have hmp : MeasurePreserving (mergeE Q (m + 1) (r' + 1) j hm) ((Q.FactoredOrbitalMeasure (m + 1) (r' + 1) j).prod (muP Q.D (r' + 1)))
      (MixedParameterMeasure Q (m + 1) (r' + 1) j) := by
    have := mergeP_mp Q (m + 1) (r' + 1) j (by omega) hjn
    convert this using 1
    funext q
    exact mergeE_apply Q _ _ _ hm q
  let T := (MeasurableEquiv.prodAssoc (α := QL.Tri (j + (r' + 1) - (m + 1) + 1) → Q.x.K)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (QL.Tri (j + (r' + 1) - (m + 1) + 1) → Q.x.K))
      (mergeE Q (m + 1) (r' + 1) j hm))
  have hT : MeasurePreserving T (((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Q.FactoredOrbitalMeasure (m + 1) (r' + 1) j)).prod
      (muP Q.D (r' + 1))) ((Measure.pi fun _ => Q.splitQuotientMeasure).prod (MixedParameterMeasure Q (m + 1) (r' + 1) j)) :=
    ((MeasurePreserving.id _).prod hmp).comp (measurePreserving_prodAssoc _ _ _)
  refine (hT.integrable_comp_emb T.measurableEmbedding).mp (hsk.congr (Filter.Eventually.of_forall fun x => ?_))
  show _ = MixedIntegrand Q (m + 1) (r' + 1) j Φ g₁.val g₂.val x.1.1 (mergeE Q (m + 1) (r' + 1) j hm (x.1.2, x.2)) *
    SR Q (m + 1) (r' + 1) j η g₁.val g₂.val x.1.1 (firstColumn Q (mergeE Q (m + 1) (r' + 1) j hm (x.1.2, x.2)).2.2.1.2)
      (firstColumn Q (mergeE Q (m + 1) (r' + 1) j hm (x.1.2, x.2)).2.2.2.2)
  rw [mergeE_apply]
  simp only [mergeP]
  rw [firstColumn_columnMerge Q (by omega), firstColumn_columnMerge Q (by omega)]

end ArtinGaloisProofs.MixedParameterIntegrability
