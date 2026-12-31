import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.TwistPullback
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsLemmas.KatzMeasureTwistPullback
open ArtinSoluble ArtinSoluble.Z

theorem twist_of (hKF : ArtinAllFieldsProofs.C.KatzMeasureRankOne.IsKatzAtPrimesOverP) (hKT : ArtinAllFieldsProofs.C.KatzMeasureRankOne.KatzPT) (hUF : ArtinAllFieldsProofs.C.KatzMeasureRankOne.UniqueF) (hUT : ArtinAllFieldsProofs.C.KatzMeasureRankOne.UniqueT) :
    ArtinAllFieldsProofs.C.KatzMeasureRankOne.Twist := by
  intro p _ B hs h hL hTr hAv hDv hCj star π S n1 le hm χ π' c t f hf
  have hk : B.IsKatz star π S (B.P star) (B.katzThetaMeasure star π S (B.P star)) := by
    cases star
    exacts [hKF B hs h hL hTr hAv hDv π S n1 le hm, hKT B hs h hL hTr hAv hDv hCj π S n1 le hm]
  have hk' : B.IsKatz star π' S (B.P star) (B.katz star π' S) := by
    have ex : ∃ θ, B.IsKatz star π' S (B.P star) θ := ⟨_, katz_push hL hTr hDv c t hk⟩
    exact Classical.epsilon_spec ex
  have u : ∀ θ, B.IsKatz star π S (B.P star) θ → ∀ g, IsFn π.G S g → θ g = B.katz star π S g := by
    cases star
    exacts [hUF B hs h hL hTr hAv hDv π S n1 le hm, hUT B hs h hL hTr hAv hDv hCj π S n1 le hm]
  rw [← u _ (katz_pull hL hTr hDv c t hk') _ (fn_mul c hf)]
  obtain ⟨d, hd, e⟩ : ∃ d : GQ → ℂ_[p], (∀ g ∈ π.G, d g = 0) ∧ f = χ⁻¹ * (χ * f) + d :=
    ⟨f - χ⁻¹ * (χ * f), fun g hg => by simp [char_ne c hg], by abel⟩
  have d0 : B.katz star π' S d = 0 := by
    refine norm_le_zero_iff.1 (hk'.bound d ?_ 0 fun g hg => ?_)
    · rw [t.field]
      exact ⟨(continuousOn_const (c := (0 : ℂ_[p]))).congr fun g hg => hd g hg,
        fun g hg a ha b hb => by rw [hd _ (mul_mem hg (mul_mem ha hb)), hd _ (mul_mem hg (mul_mem hb ha))],
        fun v _ g hg i hi _ => by rw [hd _ (mul_mem hg hi), hd _ hg]⟩
    · rw [t.field] at hg
      simp [hd g hg]
  conv_lhs => rw [e, map_add, d0, add_zero]
  simp

end ArtinAllFieldsLemmas.KatzMeasureTwistPullback
