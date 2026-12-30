import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.FactorContinuity
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix IsDedekindDomain Topology Filter
open scoped Classical ComplexConjugate NNReal ENNReal
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Fg ArtinGalois.AutomorphicHeckeAnalysis.SupportNonzeroScalar ArtinGalois.PW DworkFamily.St ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L8
variable {k : Fld} [NumberField k] [IsCMField k]

theorem meas_split (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {n : ℕ} (D : FiniteLocalData g n) (v : (places k).V) (h : (places k).split v)
    (hT : TestAt g n D v) :
    Measurable fun y : QL.Tri (2 * n + 1) → (g.Qs v h).x.K =>
      fv g n D v (fun a => singleTerm₂ (g.Qs v h).w (y a) - g.c (singleTerm₂ (g.Qs v h).w (y a))) := by
  have he : (fun y : QL.Tri (2 * n + 1) → (g.Qs v h).x.K =>
      fv g n D v (fun a => singleTerm₂ (g.Qs v h).w (y a) - g.c (singleTerm₂ (g.Qs v h).w (y a)))) = fun y =>
      D.Φs v h ((QL.uT0 y)⁻¹ * QL.uT0 (-y)) *
        conj ((((g.Qs v h).D.ψ (superdiagonalEntrySum y) * (g.Qs v h).D.ψ (superdiagonalEntrySum y) : Circle)) : ℂ) :=
    funext fun y => localFactor_eq_of_split hC g D v h y
  rw [he]
  obtain ⟨ω, hω⟩ := hT.1 h
  obtain ⟨V, hV, hΦ⟩ := hω.1
  refine Continuous.measurable ((cont_split_phi _ V hV hΦ).mul ?_)
  have hψ : Continuous fun y : QL.Tri (2 * n + 1) → (g.Qs v h).x.K => (g.Qs v h).D.ψ (superdiagonalEntrySum y) :=
    (g.Qs v h).D.cont.comp cont_superdiagonalEntrySum
  exact Complex.continuous_conj.comp (continuous_subtype_val.comp (hψ.mul hψ))

theorem meas_inert (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {n : ℕ} (D : FiniteLocalData g n) (v : (places k).V)
    (h : ¬ (places k).split v) (hT : TestAt g n D v) :
    Measurable fun b : QL.Tri (2 * n + 1) → (g.Qi v h).y.K =>
      fv g n D v (fun a => singleTerm₂ (g.Qi v h).w ((g.Qi v h).δv * (g.Qi v h).e.f (b a))) := by
  have he := funext fun b => localFactor_eq_of_inert hC g D v h b
  rw [he]
  obtain ⟨ω, hω⟩ := hT.2 h
  obtain ⟨V, hV, hΦ⟩ := hω.2.1
  refine Continuous.measurable ((cont_inert_phi _ _ V hV hΦ).mul ?_)
  refine Complex.continuous_conj.comp (continuous_subtype_val.comp ((g.Qi v h).Dy.cont.comp ?_))
  refine continuous_finset_sum _ fun p _ => ?_
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem ennreal_smul_measure {X : Type*} [MeasurableSpace X] (c : ℝ≥0) (μ : Measure X) :
    ((c : ℝ≥0∞) • μ) = c • μ := by
  ext s _
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul]
  rfl

def cayleyConstant (hCay : Cayley) (g : GlobalChoices k) (n : ℕ) (v : (places k).V) (h : (places k).split v) : ℝ :=
  Classical.choose (hCay (g.Qs v h).x (2 * n + 1) (g.Qs v h).D.dx (g.Qs v h).D.haar)

theorem cayleyConstant_spec (hCay : Cayley) (g : GlobalChoices k) (n : ℕ) (v : (places k).V) (h : (places k).split v) :
    0 < cayleyConstant hCay g n v h ∧ ∀ F : (QL.Tri (2 * n + 1) → (g.Qs v h).x.K) → ℂ,
      ∫ y, F (cay y) ∂Measure.pi (fun _ => (g.Qs v h).D.dx) = cayleyConstant hCay g n v h * ∫ b, F b ∂Measure.pi fun _ => (g.Qs v h).D.dx :=
  Classical.choose_spec (hCay (g.Qs v h).x (2 * n + 1) (g.Qs v h).D.dx (g.Qs v h).D.haar)

def splitQuotientMeasureScale (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) : ℝ≥0 :=
  Real.toNNReal (‖(2 : (g.Qs v h).x.K) * (g.Qs v h).dv‖ ^ (-(1 / 2 : ℝ)))

theorem localIntegral_eq_Wv_of_inert (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {n : ℕ} (D : FiniteLocalData g n) (v : (places k).V)
    (h : ¬ (places k).split v) : LocalComponentIntegral g (QL.Tri (2 * n + 1)) v (fv g n D v) = LocalWhittakerValueAtOne g n D v := by
  unfold LocalComponentIntegral LocalWhittakerValueAtOne
  rw [dif_neg h, dif_neg h]
  unfold QL.InertWhittakerOfTestFunction
  exact integral_congr_ae (ae_of_all _ fun b => localFactor_eq_of_inert hC g D v h b)

theorem splitQuotientMeasureScale_pos (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) : 0 < splitQuotientMeasureScale g v h := by
  unfold splitQuotientMeasureScale
  rw [Real.toNNReal_pos]
  apply Real.rpow_pos_of_pos
  rw [norm_pos_iff]
  have : (2 : (g.Qs v h).x.K) * (g.Qs v h).dv = algebraMap k (g.Qs v h).x.K (2 * g.G.δ) := by
    rw [map_mul, map_ofNat]; rfl
  rw [this]
  exact (map_ne_zero _).mpr (mul_ne_zero two_ne_zero g.G.δne)

theorem localIntegral_split_eq_const_mul (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (hCay : Cayley) (g : GlobalChoices k) {n : ℕ} (D : FiniteLocalData g n) (v : (places k).V)
    (h : (places k).split v) : LocalComponentIntegral g (QL.Tri (2 * n + 1)) v (fv g n D v) =
      (cayleyConstant hCay g n v h / ((splitQuotientMeasureScale g v h : ℝ) ^ Fintype.card (QL.Tri (2 * n + 1))) : ℝ) * LocalWhittakerValueAtOne g n D v := by
  let F : (QL.Tri (2 * n + 1) → (g.Qs v h).x.K) → ℂ := fun b =>
    D.Φs v h ((QL.uT0 b)⁻¹) * conj (((g.Qs v h).D.ψ (superdiagonalEntrySum b) : Circle) : ℂ)
  have hL : LocalComponentIntegral g (QL.Tri (2 * n + 1)) v (fv g n D v) =
      ∫ y, F (cay y) ∂Measure.pi (fun _ => (g.Qs v h).D.dx) := by
    unfold LocalComponentIntegral
    rw [dif_pos h]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [localFactor_eq_of_split hC g D v h y]
    simp only [F]
    rw [uT0_cayley_inv, superdiagonalSum_cayley, AddChar.map_add_eq_mul]
  have hW : LocalWhittakerValueAtOne g n D v = ((splitQuotientMeasureScale g v h ^ Fintype.card (QL.Tri (2 * n + 1)) : ℝ≥0) : ℝ) *
      ∫ b, F b ∂Measure.pi (fun _ => (g.Qs v h).D.dx) := by
    unfold LocalWhittakerValueAtOne
    rw [dif_pos h]
    unfold QS.SplitWhittakerOfTestFunction QS.splitQuotientMeasure
    haveI := (g.Qs v h).D.haar
    haveI : SigmaCompactSpace (g.Qs v h).x.K := sigmaCompactSpace_of_locallyCompact_secondCountable
    have hq : ENNReal.ofReal (‖(2 : (g.Qs v h).x.K) * (g.Qs v h).dv‖ ^ (-(1 / 2 : ℝ))) • (g.Qs v h).D.dx =
        splitQuotientMeasureScale g v h • (g.Qs v h).D.dx := ennreal_smul_measure _ _
    rw [hq, pi_smul, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    simp only [F, Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one]
    unfold QS.splitUnipotentCharacter
    rw [sum_tri]
    rfl
  have hpos : ((splitQuotientMeasureScale g v h : ℝ) ^ Fintype.card (QL.Tri (2 * n + 1))) ≠ 0 :=
    pow_ne_zero _ (NNReal.coe_ne_zero.mpr (splitQuotientMeasureScale_pos g v h).ne')
  have hposC : ((splitQuotientMeasureScale g v h : ℝ) : ℂ) ^ Fintype.card (QL.Tri (2 * n + 1)) ≠ 0 := by exact_mod_cast hpos
  rw [hL, (cayleyConstant_spec hCay g n v h).2 F, hW]
  push_cast
  rw [← mul_assoc, div_mul_cancel₀ _ hposC]

end ArtinGaloisProofs.LocalOrbitalIntegrals
