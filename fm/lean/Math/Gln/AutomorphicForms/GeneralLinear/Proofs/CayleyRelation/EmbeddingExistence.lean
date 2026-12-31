import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.ZetaIntegralRecursion

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyEmbeddingExistence

lemma not_ringEquiv_complex_real (f : ℂ ≃+* ℝ) : False := by
  have h : f Complex.I * f Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  nlinarith [mul_self_nonneg (f Complex.I)]

lemma extensionEmbedding_algebraMap {k : Type} [Field k] [NumberField k] (v : InfinitePlace k) (x : k) :
    extensionEmbedding v (algebraMap k _ x) = v.embedding x :=
  extensionEmbedding_coe v ((WithAbs.equiv v.1).symm x)

theorem main : GeneralLinearForms.CayleyRelation.CompletionRealOrComplex := by
  intro k _ _ σ
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e⟩
    by_contra h
    exact not_ringEquiv_complex_real ((ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp h)).symm.trans e)
  · rintro ⟨e⟩ h
    exact not_ringEquiv_complex_real (e.symm.trans (ringEquivRealOfIsReal h))
  · by_cases h : (InfinitePlace.mk σ).IsReal
    · exact Or.inl ⟨ringEquivRealOfIsReal h⟩
    · right
      have hc := not_isReal_iff_isComplex.mp h
      rcases mk_eq_iff.mp (mk_embedding (InfinitePlace.mk σ)) with h1 | h1
      · refine ⟨ringEquivComplexOfIsComplex hc, (isometry_extensionEmbedding _).continuous, fun x => ?_⟩
        rw [ringEquivComplexOfIsComplex_apply, extensionEmbedding_algebraMap, h1]
      · refine ⟨(ringEquivComplexOfIsComplex hc).trans (starRingAut (R := ℂ)),
          Complex.continuous_conj.comp (isometry_extensionEmbedding _).continuous, fun x => ?_⟩
        rw [RingEquiv.trans_apply, ringEquivComplexOfIsComplex_apply, extensionEmbedding_algebraMap]
        exact congrArg (fun g : k →+* ℂ => g x) h1

end GeneralLinearForms.Proofs₂.CayleyEmbeddingExistence
