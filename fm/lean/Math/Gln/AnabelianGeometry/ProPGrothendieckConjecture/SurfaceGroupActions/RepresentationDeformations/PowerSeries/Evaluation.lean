import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.IdentityTheorem
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.TranslatedFamily

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B

theorem ek : PowerSeriesEvaluationSubalgebra := by
  refine ⟨fun p _ σ _ => ⟨openPolydiscSubalgebra p σ, polydiscEvalAlgHomTotal, mem_openPolydiscSubalgebra, fun t ht => ⟨fun f => ⟨?_, fun η hη => ?_, fun h0 ε hε => ?_⟩, exists_integral_evalRingHom ht⟩⟩,
    fun p _ X σ n _ _ _ _ ρ h t ht => exists_integral_specializationAt h ht⟩
  · rw [polydiscEvalAlgHomTotal_apply ht]; exact hasSum_polydiscEval f.2 ht
  · obtain ⟨ε, a, b⟩ := exists_norm_eval_sub_le_of_norm_lt_one f.2 ht hη
    exact ⟨ε, a, fun s hs => by rw [polydiscEvalAlgHomTotal_apply ht, polydiscEvalAlgHomTotal_apply (b s hs).1]; exact (b s hs).2⟩
  · by_contra hc
    refine h0 (Subtype.ext (eq_zero_of_polydiscEval_eq_zero_near f.2 ht hε fun s hs => ?_))
    by_contra h1
    exact hc ⟨s, hs, by rwa [polydiscEvalAlgHomTotal_apply fun i => (hs i).2]⟩

end ProPGrothendieck.SurfaceGroupOuterActions.B
