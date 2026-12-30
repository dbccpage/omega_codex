import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Convolution.Integrability

open MeasureTheory Measure Set Filter Complex
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnitsConvolutionProperties
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem main : ModulusCharacterKernelRules → UnitsIntegralIsHaar → UnitsConvolutionRules := by
  intro hch hhu 𝕜 _ _ _ μ hμ
  obtain ⟨hB, ν, hν, H⟩ := hhu 𝕜 μ hμ
  obtain ⟨-, -, -, chr, -, -, -, kd⟩ := hch 𝕜
  have hcv : ∀ a b : 𝕜ˣ → ℂ, cvU μ a b = cv ν a b := fun a b => by
    funext t; exact (H _).2
  have hint : ∀ k : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → Integrable k ν := fun k hk => (H k).1.1 (integrable_units_of_kernel_decay μ hk)
  have chne : ∀ (x : CharacterEntry) (t : 𝕜ˣ), ch x t ≠ 0 := fun x t => ((chr x).2.2 t t).2.1
  have chdiv : ∀ (x : CharacterEntry) (t u : 𝕜ˣ), ch x (t / u) = ch x t / ch x u := fun x t u => by
    rw [div_eq_mul_inv, ((chr x).2.2 t u⁻¹).1, ((chr x).2.2 u u).2.2.1, div_eq_mul_inv]
  have chnorm : ∀ (σ : ℝ) (t : 𝕜ˣ), ‖ch ((0, (σ : ℂ)) : CharacterEntry) t‖ = md t.val ^ σ := fun σ t => by
    rw [((chr _).2.2 t t).2.2.2.2.1]; simp
  have hbd : ∀ k : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → ∃ C, ∀ t, ‖k t‖ ≤ C := fun k hk => by
    obtain ⟨C, hC⟩ := hk.2 0
    exact ⟨C, fun t => by simpa using hC t⟩
  have htw : ∀ (a b : 𝕜ˣ → ℂ) (x : CharacterEntry) (t : 𝕜ˣ),
      cv ν a b t / ch x t = cv ν (fun u => a u / ch x u) (fun u => b u / ch x u) t := fun a b x t => by
    unfold cv
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    rw [chdiv]
    have h1 := chne x t
    have h2 := chne x u
    field_simp
  have hKD : ∀ a b : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity a → IsRapidDecayAtZeroAndInfinity b → IsRapidDecayAtZeroAndInfinity (cv ν a b) := fun a b ha hb => by
    refine ⟨?_, fun σ => ?_⟩
    · obtain ⟨C, hC⟩ := hbd b hb
      refine continuous_of_dominated (F := fun t u => a u * b (t / u)) (bound := fun u => ‖a u‖ * C)
        (fun t => ?_) (fun t => Eventually.of_forall fun u => ?_) ((hint a ha).norm.mul_const C)
        (Eventually.of_forall fun u => ?_)
      · exact (ha.1.mul (hb.1.comp (continuous_const.div' continuous_id))).aestronglyMeasurable
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
      · exact continuous_const.mul (hb.1.comp (continuous_id.div' continuous_const))
    · obtain ⟨C, hC⟩ := hb.2 σ
      have hi := (hint _ ((kd a ha).2.1 ((0, (σ : ℂ)) : CharacterEntry))).norm
      refine ⟨(∫ u, ‖a u / ch ((0, (σ : ℂ)) : CharacterEntry) u‖ ∂ν) * C, fun t => ?_⟩
      have := norm_integral_le_of_norm_le (f := fun u => a u * b (t / u)) (hi.mul_const (C * md t.val ^ σ))
        (Eventually.of_forall fun u => ?_)
      · rw [integral_mul_const, ← mul_assoc] at this
        exact this
      · have e := hC (t / u)
        rw [← chnorm, chdiv, norm_div] at e
        rw [norm_mul, norm_div, ← chnorm]
        have h2 : 0 < ‖ch ((0, (σ : ℂ)) : CharacterEntry) u‖ := norm_pos_iff.2 (chne _ u)
        calc ‖a u‖ * ‖b (t / u)‖ ≤ ‖a u‖ * (C * (‖ch ((0, (σ : ℂ)) : CharacterEntry) t‖ / ‖ch ((0, (σ : ℂ)) : CharacterEntry) u‖)) :=
              mul_le_mul_of_nonneg_left e (norm_nonneg _)
          _ = _ := by field_simp
  intro k k' hk hk'
  refine ⟨integrable_units_of_kernel_decay μ hk, ?_, ?_, fun x => ?_, fun x t => ?_, fun k'' hk'' => ?_⟩
  · rw [hcv]; exact hKD k k' hk hk'
  · rw [hcv, hcv]; exact groupConvolution_comm ν k k'
  · unfold UnitsMellinTransform
    rw [(H _).2, (H _).2, (H _).2, hcv, ← integral_groupConvolution ν (hint _ ((kd k hk).2.1 x)) (hint _ ((kd k' hk').2.1 x))]
    exact integral_congr_ae (Eventually.of_forall fun t => htw k k' x t)
  · rw [hcv, hcv]; exact htw k k' x t
  · obtain ⟨C, hC⟩ := hbd k'' hk''
    rw [hcv, hcv, hcv, hcv]
    exact groupConvolution_assoc ν (hint k hk) (hint k' hk') hk''.1 hC

end GeneralLinearForms.Proofs₂.UnitsConvolutionProperties
