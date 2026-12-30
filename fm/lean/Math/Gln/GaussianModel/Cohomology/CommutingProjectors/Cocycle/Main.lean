import Gln.GaussianModel.Cohomology.CommutingProjectors.Cocycle.OrthogonalCocycle
namespace GaussianCohomology.Spin
open Set Function Filter MeasureTheory GaussianFoundations.Laurent Cocycle
open scoped RealInnerProductSpace

theorem Overlap.exists_events {R : Type} [OpField R] [AlgClosed R] {κ b : ℝ} (o : Overlap R κ b) (p : 0 < κ) :
    ∃ (n : ℕ) (f : Frame →[Sym] Frame) (B : Fin n → Frame →[Sym] R), b = n ∧ (∀ i a, B i a * B i a = B i a) ∧
      (∀ x : Frame →[Sym] R, (∀ a a', a ⫫ a' → ∀ S, Commute (x a) (o.g a a' S)) → ∀ i a, Commute (x (f a)) (B i a)) ∧
      ∃ a a', a ⫫ a' ∧ (Matrix.of fun i j => moment (B i a * B j a') [o.g (f a) (f a')]).det ≠ 0 := by
  obtain ⟨n, rfl⟩ := exists_nat o p
  obtain ⟨v, g, c⟩ := exists_vector o p
  obtain ⟨F, sep, -⟩ := Frame.exists_family ℕ (default : Frame)
  obtain ⟨μ, _, law⟩ : ∃ μ, IsProbabilityMeasure μ ∧ ∀ a, (v a).law = μ := ⟨(v (F 0)).law, inferInstance, fun a => by
    obtain ⟨γ, rfl⟩ := Frame.exists_smul_eq (F 0) a; simp⟩
  obtain ⟨P, e⟩ := exists_joint (fun i => v (F i)) fun i j => by
    obtain rfl | d := eq_or_ne i j; · simp
    have : F i ⫫ F j := sep d
    exact Apart.labels (by apart)
  have sep' : Pairwise fun i j => part 0 (F i) ⫫ part 0 (F j) := fun _ _ d => (((sep d).hom _).symm.hom _).symm
  have spans := ae_spans sep' o p (P := P) (fun i j => by
    obtain rfl | d := eq_or_ne i j; · simp [off, Label.map_const]
    simp [label_eq₂ o (sep' d), g _ _ (sep d), ← e, off, d]) injective_id
  have int {S} (k : IsCompact S) : IntegrableOn (fun x => x) S μ := continuousOn_id.integrableOn_compact k
  have top : Submodule.span ℝ ((∫ x in ·, x ∂μ) '' {S | IsCompact S}) = ⊤ := by
    refine Submodule.orthogonal_eq_bot_iff.1 (eq_bot_iff.2 fun y m => ?_)
    have z := ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' (μ := μ) (f := (⟪y, ·⟫)) (Continuous.locallyIntegrable (by fun_prop)) fun S k => by
      rw [integral_inner (int k), real_inner_comm]; exact m _ (Submodule.subset_span ⟨S, k, rfl⟩)
    have z i : ∀ᵐ w ∂P.law, ⟪y, w i⟫ = 0 := ae_of_ae_map (μ := P.law) (f := (· i)) (p := (⟪y, ·⟫ = 0)) (Measurable.aemeasurable (by fun_prop)) <| by
      rwa [← law (F i), ← e, Label.law_map] at z
    obtain ⟨w, s, z⟩ := (spans.and (ae_all_iff.2 z)).exists
    exact s.1 y 0 (by simp [real_inner_comm y, z])
  obtain ⟨x, m, -, ind⟩ := by have := Submodule.exists_fun_fin_finrank_span_eq ℝ ((∫ x in ·, x ∂μ) '' {S | IsCompact S}); rwa [top, finrank_top, finrank_euclideanSpace_fin] at this
  choose S k x using m
  obtain rfl := funext x
  have h : F 0 ⫫ F 1 := sep (by simp)
  refine ⟨n, part 0, fun i => ⟨(v · (S i)), by simp⟩, rfl, fun _ _ => Label.idem .., fun x h _ a => c x h a _, _, _, h, ?_⟩
  convert Matrix.det_gram_ne_zero_iff_linearIndependent.2 ind
  ext i j
  have d : v (F 0) ⫫ v (F 1) := by apart
  have m i := (k i).measurableSet
  have := moment_map ((v (F 0)).pair (v (F 1))) (f := fun (_ : Unit) p => ⟪p.1, p.2⟫) (by fun_prop)
    (fun _ => small_map.1 (g _ _ h ▸ o.small (by apart))) [()] ((m i).prod (m j))
  rw [d.labels.pair_apply (m i) (m j), ← g _ _ h, Label.law_pair d, law, law] at this
  refine this.trans ?_
  simp only [List.map_singleton, List.prod_singleton, Matrix.gram_apply]
  rw [setIntegral_prod _ (ContinuousOn.integrableOn_compact ((k i).prod (k j)) (by fun_prop))]
  simp only [integral_inner (int (k _)), real_inner_comm (∫ x in S j, x ∂μ)]

end GaussianCohomology.Spin
