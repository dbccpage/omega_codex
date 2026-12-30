import Gln.ArtinConjecture.GaloisFields.Analysis.ConeRadialIntegration.OrientationSign
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ConeRadialIntegral
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
variable (hq : X.q + X.q' + 1 = Fintype.card X.ι) (σ : Fin (Fintype.card X.ι) → X.Z) (a : FiniteAdelicGeneralLinear₂ K N)

theorem measurableSet_openStdSimplexCoords (n : ℕ) : MeasurableSet (openStdSimplexCoords n) := by
  have : openStdSimplexCoords n = (⋂ i, {t : Fin n → ℝ | 0 < t i}) ∩ {t | ∑ i, t i < 1} := by ext t; simp [openStdSimplexCoords]
  rw [this]
  exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)).inter
    (measurableSet_lt (by fun_prop) measurable_const)

variable (hσ : ∀ i, (σ i).1 ∈ X.cone)
include hσ

theorem simplexIntegral_eq_zero_of_det_eq_zero (η : X.ValuedDifferentialForm X.q) (β : X.ValuedDifferentialForm X.q') (hη : X.Closed0 false η) (hβ : X.Closed0 true β)
    (hdet : (bH X).det (V X hq σ) = 0) : ArtinGalois.CupProductOnCone.sint X hq β η a σ = 0 := by
  unfold ArtinGalois.CupProductOnCone.sint
  rw [← setIntegral_congr_set (simp_ae _)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  have hp := pt_cone X hq σ hσ ht
  set p := X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) t
  have h1 := radialProductAlternating_eq_det_mul X p (β p a) (η p a) (Sum.elim (fun _ => p) (fun k => wv X hq σ (finSumFinEquiv k)))
  rw [det_pt, hdet, Complex.ofReal_zero, zero_mul,
    radialProductAlternating_basic_self X p _ _ (fun v i h => hβ.basic p hp a v i h) (fun v i h => hη.basic p hp a v i h), dlog_self X hp] at h1
  have hk : ((Fintype.card X.Φ * N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (radialConstant_pos X hq).ne'
  have h2 := (mul_eq_zero.mp h1).resolve_left hk
  unfold ArtinGalois.CupProductOnCone.wedgeProductValue
  beta_reduce
  simp only [wv] at h2
  rw [h2, mul_zero]

theorem lhs_eq (η : X.ValuedDifferentialForm X.q) (β : X.ValuedDifferentialForm X.q') (hη : X.Closed0 false η) (hβ : X.Closed0 true β)
    (hdet : (bH X).det (V X hq σ) ≠ 0) :
    ∫ y in X.openSimplexCone σ ∩ ArtinGalois.CupProductOnCone.determinantSlab X a, X.top y (β y a) (η y a) =
      ((SignType.sign ((bH X).det (V X hq σ)) : ℝ) : ℂ) * ArtinGalois.CupProductOnCone.sint X hq β η a σ := by
  rw [← image_eq X hq σ a hσ]
  have hmp := (mp_πm X).symm
  rw [← hmp.setIntegral_preimage_emb (πm X).symm.measurableEmbedding (fun y => X.top y (β y a) (η y a))]
  let πC := (πLE X).toContinuousLinearEquiv.toContinuousLinearMap
  have hpre : (πm X).symm ⁻¹' (Ψ X hq σ a '' S0 X) = (⇑πC ∘ Ψ X hq σ a) '' S0 X := by
    ext z
    constructor
    · rintro ⟨z0, hz0, h⟩
      refine ⟨z0, hz0, ?_⟩
      show πLE X (Ψ X hq σ a z0) = z
      rw [← πm_eq, h, MeasurableEquiv.apply_symm_apply]
    · rintro ⟨z0, hz0, rfl⟩
      exact ⟨z0, hz0, by show Ψ X hq σ a z0 = (πm X).symm (πLE X (Ψ X hq σ a z0)); rw [← πm_eq, MeasurableEquiv.symm_apply_apply]⟩
  rw [hpre]
  have hS : MeasurableSet (S0 X) := measurableSet_Icc.prod (measurableSet_openStdSimplexCoords _)
  have : (volume : Measure (E X)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (f' := fun z => πC.comp (Ψ' X hq σ a z))
    (fun z hz => ((πC.hasFDerivAt).comp z (hasFDeriv_Ψ X hq σ a hσ hz.2)).hasFDerivWithinAt)
    (fun z hz z' hz' h => injOn X hq σ a hσ hdet hz hz' ((πLE X).injective h))]
  rw [setIntegral_congr_fun hS (g := fun z => (1 : ℂ) * (((SignType.sign ((bH X).det (V X hq σ)) : ℝ) : ℂ) *
      ArtinGalois.CupProductOnCone.wedgeProductValue X β η (X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) z.2) a (fun i => ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ i.succ - ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ 0)))]
  · rw [Measure.volume_eq_prod, S0, setIntegral_prod_mul (fun _ => (1 : ℂ))
      (fun t => ((SignType.sign ((bH X).det (V X hq σ)) : ℝ) : ℂ) *
        ArtinGalois.CupProductOnCone.wedgeProductValue X β η (X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) t) a (fun i => ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ i.succ - ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ 0))]
    rw [setIntegral_const, integral_const_mul, setIntegral_congr_set (simp_ae _)]
    simp [Measure.real, Real.volume_Icc, ArtinGalois.CupProductOnCone.sint]
  · intro z hz
    simp only [Function.comp_apply, one_mul]
    have hh : (πm X).symm (πC (Ψ X hq σ a z)) = Ψ X hq σ a z := by
      show (πm X).symm (πLE X _) = _
      rw [← πm_eq, MeasurableEquiv.symm_apply_apply]
    rw [hh]
    exact integrand X hq σ a hσ η β hη hβ hz.2

end ArtinGaloisProofs.ConeRadialIntegral
