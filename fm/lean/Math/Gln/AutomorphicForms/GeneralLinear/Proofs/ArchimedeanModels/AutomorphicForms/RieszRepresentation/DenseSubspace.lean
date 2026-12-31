import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InducedPairing.UnitarySupNorm

open Filter Complex MeasureTheory
open scoped ComplexConjugate ENNReal Topology NNReal BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.RieszRepresentationAutomorphic

theorem riesz_dense {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {V₀ : Type} [AddCommGroup V₀] [Module ℂ V₀]
    (j : V₀ →ₗ[ℂ] E) (Λ : V₀ →ₗ[ℂ] ℂ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ b, ‖Λ b‖ ≤ c * ‖j b‖) :
    ∃ (y : E) (b : ℕ → V₀), Tendsto (fun m => j (b m)) atTop (𝓝 y) ∧ ‖y‖ ≤ c ∧ ∀ a, (inner ℂ y (j a) : ℂ) = Λ a := by
  set W := LinearMap.range j with hW
  obtain ⟨s, hs⟩ := j.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict j)
  have hjs : ∀ w : W, j (s w) = w.1 := fun w => by
    have := LinearMap.congr_fun hs w
    exact congrArg Subtype.val this
  have hΛs : ∀ a (ha : j a ∈ W), Λ (s ⟨j a, ha⟩) = Λ a := fun a ha => by
    have h1 := h (s ⟨j a, ha⟩ - a)
    rw [map_sub, map_sub, hjs, sub_self, norm_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  let L : W →L[ℂ] ℂ := (Λ ∘ₗ s).mkContinuous c fun w => by
    have := h (s w); rw [hjs] at this; exact this
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq W L
  have hgc : ‖g‖ ≤ c := by rw [hgn]; exact LinearMap.mkContinuous_norm_le _ hc _
  set K := W.topologicalClosure with hK
  haveI : CompleteSpace K := W.isClosed_topologicalClosure.completeSpace_coe
  set gK : K →L[ℂ] ℂ := g.comp K.subtypeL with hgK
  set y := (InnerProductSpace.toDual ℂ K).symm gK with hy
  have hyn : ‖y‖ ≤ c := by
    rw [hy, LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
    exact (g.le_opNorm x.1).trans (mul_le_mul_of_nonneg_right hgc (norm_nonneg _))
  have hmem : y.1 ∈ closure (W : Set E) := by
    have h2 : y.1 ∈ (W.topologicalClosure : Set E) := y.2
    rwa [Submodule.topologicalClosure_coe] at h2
  obtain ⟨x, hx, hxt⟩ := mem_closure_iff_seq_limit.1 hmem
  choose b hb using hx
  refine ⟨y.1, b, by simpa only [hb] using hxt, hyn, fun a => ?_⟩
  have ha : j a ∈ W := ⟨a, rfl⟩
  have haK : j a ∈ K := W.le_topologicalClosure ha
  have e1 : (inner ℂ y.1 (j a) : ℂ) = inner ℂ y (⟨j a, haK⟩ : K) := rfl
  rw [e1, hy, InnerProductSpace.toDual_symm_apply]
  show g (j a) = _
  rw [hg ⟨j a, ha⟩]
  exact hΛs a ha

end GeneralLinearForms.Proofs₂.RieszRepresentationAutomorphic
