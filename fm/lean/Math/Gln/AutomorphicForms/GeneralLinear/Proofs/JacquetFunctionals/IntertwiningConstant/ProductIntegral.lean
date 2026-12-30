import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.IntertwiningConstant.Shear

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem contDiff_Gs_apply (i0 i : IncreasingIndexPair n) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : IncreasingIndexPair n → 𝕜 => ShearTerm i0 x i) := by
  unfold ShearTerm; split_ifs with h
  · exact (contDiff_apply ℝ 𝕜 _).mul (contDiff_apply ℝ 𝕜 _)
  · exact contDiff_const
theorem contDiff_shearMap (i0 : IncreasingIndexPair n) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ShearMap₂ i0 : (IncreasingIndexPair n → 𝕜) → _) :=
  contDiff_pi.2 fun i => (contDiff_apply ℝ 𝕜 i).add (contDiff_Gs_apply i0 i)
theorem contDiff_shearInverse (i0 : IncreasingIndexPair n) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ShI i0 : (IncreasingIndexPair n → 𝕜) → _) :=
  contDiff_pi.2 fun i => (contDiff_apply ℝ 𝕜 i).sub (contDiff_Gs_apply i0 i)

def ShH (i0 : IncreasingIndexPair n) : (IncreasingIndexPair n → 𝕜) ≃ₜ (IncreasingIndexPair n → 𝕜) where
  toFun := ShearMap₂ i0
  invFun := ShI i0
  left_inv := shearInverse_shearMap i0
  right_inv := shearMap_shearInverse i0
  continuous_toFun := (contDiff_shearMap i0).continuous
  continuous_invFun := (contDiff_shearInverse i0).continuous

theorem bump_prod_coordinates (b : IncreasingIndexPair n → 𝕜 → ℂ) (hb : ∀ i, IsSmoothCompactlySupported (b i)) : IsSmoothCompactlySupported (fun x : IncreasingIndexPair n → 𝕜 => ∏ i, b i (x i)) := by
  constructor
  · exact contDiff_prod fun i _ => (hb i).1.comp (contDiff_apply ℝ 𝕜 i)
  · refine HasCompactSupport.intro (isCompact_univ_pi fun i => (hb i).2) fun x hx => ?_
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)

theorem bump_prod_comp_shearInverse (i0 : IncreasingIndexPair n) (b : IncreasingIndexPair n → 𝕜 → ℂ) (hb : ∀ i, IsSmoothCompactlySupported (b i)) : IsSmoothCompactlySupported (fun x : IncreasingIndexPair n → 𝕜 => ∏ i, b i (ShI i0 x i)) :=
  ⟨(bump_prod_coordinates b hb).1.comp (contDiff_shearInverse i0), (bump_prod_coordinates b hb).2.comp_homeomorph (ShH i0).symm⟩

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem Sh_mp (shr : TriangularShearPreservesHaar) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (i0 : IncreasingIndexPair n) :
    MeasurePreserving (ShearMap₂ i0 : (IncreasingIndexPair n → 𝕜) → _) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  have := shr 𝕜 μ hμ (IncreasingIndexPair n) (fun i => if i.1.1 = i0.1.1 ∧ i0.1.2 < i.1.2 then 1 else 0) (fun _ => 1) (fun i u => ShearTerm i0 u i)
    (fun _ => Or.inl rfl) (fun i => (contDiff_Gs_apply i0 i).continuous.measurable) (by
      intro i u u' h
      by_cases hi : i.1.1 = i0.1.1 ∧ i0.1.2 < i.1.2
      · rw [if_pos hi] at h
        refine congrFun (Gs_congr_of_eq_on_row i0 (h _ ?_) fun b hb => h _ ?_) i
        · rw [if_neg]; · exact one_pos
          rintro ⟨_, h⟩; exact lt_irrefl _ h
        · rw [if_neg]; · exact one_pos
          rintro ⟨h', _⟩; exact (ne_of_gt i0.2) h'
      · simp [ShearTerm, hi])
  simp only [one_mul] at this
  exact this

theorem integrable_and_integral_eq_prod_of_comp_shearMap (shr : TriangularShearPreservesHaar) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (i0 : IncreasingIndexPair n) (H : (IncreasingIndexPair n → 𝕜) → ℂ) (g : IncreasingIndexPair n → 𝕜 → ℂ)
    (hg : ∀ i, Integrable (g i) μ) (hH : ∀ x, H (ShearMap₂ i0 x) = ∏ i, g i (x i)) :
    Integrable H (Measure.pi fun _ => μ) ∧ ∫ x, H x ∂(Measure.pi fun _ => μ) = ∏ i, ∫ t, g i t ∂μ := by
  have me : MeasurableEmbedding (ShearMap₂ i0 : (IncreasingIndexPair n → 𝕜) → _) := (ShH i0).measurableEmbedding
  have mp := Sh_mp shr μ hμ i0
  have e : (H ∘ ShearMap₂ i0) = fun x => ∏ i, g i (x i) := funext hH
  constructor
  · rw [← mp.integrable_comp_emb me, e]
    exact Integrable.fintype_prod hg
  · rw [← mp.integral_comp me, ← integral_fintype_prod_eq_prod]
    exact integral_congr_ae (Eventually.of_forall hH)

end GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant
