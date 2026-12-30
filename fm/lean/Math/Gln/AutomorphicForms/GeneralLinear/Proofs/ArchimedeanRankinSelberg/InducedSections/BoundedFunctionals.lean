import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.PrincipalSeries

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedSectionFunctionalIntegral

theorem hb {V E : Type} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [NormedSpace ℂ E] (ι : V →ₗ[ℂ] E) (l : V →ₗ[ℂ] ℂ) (C : ℝ)
    (h : ∀ v, ‖l v‖ ≤ C * ‖ι v‖) : ∃ Λ : E →L[ℂ] ℂ, ∀ v, Λ (ι v) = l v := by
  obtain ⟨s, hs⟩ := ι.rangeRestrict.exists_rightInverse_of_surjective ι.range_rangeRestrict
  have hs' : ∀ e : LinearMap.range ι, ι (s e) = e.1 := fun e => by
    have := congrArg Subtype.val (LinearMap.congr_fun hs e)
    simpa using this
  let l' : (LinearMap.range ι) →L[ℂ] ℂ := (l ∘ₗ s).mkContinuous C (fun e => by
    have := h (s e); rw [hs'] at this; exact this)
  obtain ⟨Λ, hΛ, -⟩ := exists_extension_norm_eq _ l'
  refine ⟨Λ, fun v => ?_⟩
  have h1 := hΛ ⟨ι v, LinearMap.mem_range_self ι v⟩
  have h2 : l (s ⟨ι v, LinearMap.mem_range_self ι v⟩ - v) = 0 := by
    have := h (s ⟨ι v, LinearMap.mem_range_self ι v⟩ - v)
    rw [map_sub ι, hs', sub_self, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  rw [map_sub, sub_eq_zero] at h2
  exact h1.trans h2

theorem gl_sc (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : SecondCountableTopology (GL (Fin n) 𝕜) := by
  have h0 : SecondCountableTopology 𝕜 := secondCountable_of_proper
  have h1 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → 𝕜))
  have h2 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

theorem stronglyMeasurable_continuous_comp {G E X : Type} [TopologicalSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [MeasurableSpace X]
    (J : G → E) (hJ : Continuous J) (ξ : X → G) (hξ : Measurable ξ) : StronglyMeasurable fun x => J (ξ x) := by
  borelize E
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨hJ.measurable.comp hξ, ?_⟩
  exact (TopologicalSpace.isSeparable_range hJ).mono (Set.range_comp_subset_range ξ J)

theorem int_bool (u : Bool → ℂ) : ∫ b, u b ∂(Measure.dirac true + Measure.dirac false) = u true + u false := by
  rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite), integral_dirac, integral_dirac]

theorem pass {V E X : Type} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [MeasurableSpace X] (α : Measure X)
    (ι : V →ₗ[ℂ] E) (l : V →ₗ[ℂ] ℂ) (C : ℝ) (h : ∀ v, ‖l v‖ ≤ C * ‖ι v‖) (T : X → V) (κ : X → ℂ) (Φ : V)
    (hi : Integrable (fun x => κ x • ι (T x)) α) (hΦ : ι Φ = ∫ x, κ x • ι (T x) ∂α) : l Φ = ∫ x, κ x * l (T x) ∂α := by
  obtain ⟨Λ, hΛ⟩ := hb ι l C h
  rw [← hΛ, hΦ, ← Λ.integral_comp_comm hi]
  simp [hΛ]

end GeneralLinearForms.Proofs₂.InducedSectionFunctionalIntegral
