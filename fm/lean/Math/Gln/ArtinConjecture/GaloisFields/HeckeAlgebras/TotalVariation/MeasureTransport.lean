import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.TotalVariation
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureTransport

section inv
variable {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]

theorem exists_inv {A : Set α} (hA : MeasurableSet A) {p : α → α} (hp : Measurable p) (hinj : Set.InjOn p A) :
    ∃ q : α → α, Measurable q ∧ ∀ x ∈ A, q (p x) = x := by
  have := hA.standardBorel
  have hemb : MeasurableEmbedding (fun x : A => p x) :=
    Measurable.measurableEmbedding (hp.comp measurable_subtype_coe) fun a b h => Subtype.ext (hinj a.2 b.2 h)
  obtain ⟨q, hq, hqe⟩ := hemb.exists_measurable_extend measurable_subtype_coe fun _ => inferInstance
  exact ⟨q, hq, fun x hx => congrFun hqe ⟨x, hx⟩⟩

end inv

section tr
variable {α : Type*} [MeasurableSpace α] [MeasurableEq α] {ν : Measure α} {p q : α → α}

omit [MeasurableEq α] in
theorem map_back (hp : Measurable p) (hq : Measurable q) (hqp : ∀ᵐ x ∂ν, q (p x) = x) :
    (ν.map p).map q = ν := by
  rw [Measure.map_map hq hp]
  exact (Measure.map_congr (f := q ∘ p) (g := id) hqp).trans Measure.map_id

theorem ae_map_rightInverse (hp : Measurable p) (hq : Measurable q) (hqp : ∀ᵐ x ∂ν, q (p x) = x) :
    ∀ᵐ y ∂(ν.map p), p (q y) = y := by
  have hs : MeasurableSet {y | p (q y) = y} :=
    measurableSet_diagonal.preimage ((hp.comp hq).prodMk measurable_id)
  rw [ae_map_iff hp.aemeasurable hs]
  filter_upwards [hqp] with x hx
  rw [hx]

theorem aestronglyMeasurable_map_of_ae_leftInverse {E : Type*} [TopologicalSpace E] (hp : Measurable p) (hq : Measurable q)
    (hqp : ∀ᵐ x ∂ν, q (p x) = x) {f : α → E} (hf : AEStronglyMeasurable (f ∘ p) ν) :
    AEStronglyMeasurable f (ν.map p) := by
  have h1 : AEStronglyMeasurable ((f ∘ p) ∘ q) (ν.map p) := by
    refine AEStronglyMeasurable.comp_measurable ?_ hq
    rw [map_back hp hq hqp]
    exact hf
  refine h1.congr ?_
  filter_upwards [ae_map_rightInverse hp hq hqp] with y hy
  simp [hy]

theorem integral_map' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hp : Measurable p) (hq : Measurable q)
    (hqp : ∀ᵐ x ∂ν, q (p x) = x) {f : α → E} (hf : AEStronglyMeasurable (f ∘ p) ν) :
    ∫ y, f y ∂(ν.map p) = ∫ x, f (p x) ∂ν :=
  integral_map hp.aemeasurable (aestronglyMeasurable_map_of_ae_leftInverse hp hq hqp hf)

theorem integrable_map' {E : Type*} [NormedAddCommGroup E] (hp : Measurable p) (hq : Measurable q)
    (hqp : ∀ᵐ x ∂ν, q (p x) = x) {f : α → E} (hf : AEStronglyMeasurable (f ∘ p) ν) :
    Integrable f (ν.map p) ↔ Integrable (f ∘ p) ν :=
  integrable_map_measure (aestronglyMeasurable_map_of_ae_leftInverse hp hq hqp hf) hp.aemeasurable

end tr

section tv
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem phase_mul (z : ℂ) : (starRingEnd ℂ z) / (‖z‖ : ℂ) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · have h0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
    rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff h0]
    ring

theorem phase_norm (z : ℂ) : ‖(starRingEnd ℂ z) / (‖z‖ : ℂ)‖ ≤ 1 := by
  rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  exact div_self_le_one _

theorem integrable_bd {μ : Measure α} [IsFiniteMeasure μ] {d : α → ℂ} (hd : Measurable d) (h1 : ∀ x, ‖d x‖ ≤ 1) :
    Integrable d μ :=
  Integrable.of_bound hd.aestronglyMeasurable 1 (Filter.Eventually.of_forall h1)

theorem totalVariation_le_of_integral_eq {ν₁ : Measure α} {ν₂ : Measure β} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] {d₁ : α → ℂ} {d₂ : β → ℂ}
    (hd₂ : Measurable d₂) (h₂ : ∀ x, ‖d₂ x‖ ≤ 1) {F : α → ℂ} {G : β → ℂ}
    (hF : ∀ x, F x * d₁ x = (‖d₁ x‖ : ℂ)) (hG : ∀ x, ‖G x‖ ≤ 1)
    (H : ∫ x, F x * d₁ x ∂ν₁ = ∫ x, G x * d₂ x ∂ν₂) : ∫ x, ‖d₁ x‖ ∂ν₁ ≤ ∫ x, ‖d₂ x‖ ∂ν₂ := by
  have e1 : ∫ x, F x * d₁ x ∂ν₁ = ((∫ x, ‖d₁ x‖ ∂ν₁ : ℝ) : ℂ) := by
    simp_rw [hF]
    exact integral_ofReal
  have hn : 0 ≤ ∫ x, ‖d₁ x‖ ∂ν₁ := integral_nonneg fun _ => norm_nonneg _
  calc ∫ x, ‖d₁ x‖ ∂ν₁ = ‖((∫ x, ‖d₁ x‖ ∂ν₁ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
    _ = ‖∫ x, G x * d₂ x ∂ν₂‖ := by rw [← e1, H]
    _ ≤ ∫ x, ‖d₂ x‖ ∂ν₂ := by
        refine norm_integral_le_of_norm_le (integrable_bd hd₂ h₂).norm (Filter.Eventually.of_forall fun x => ?_)
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hG x))

theorem totalVariation_eq_of_integral_eq {ν₁ ν₂ : Measure α} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] {d₁ d₂ : α → ℂ}
    (hd₁ : Measurable d₁) (hd₂ : Measurable d₂) (h₁ : ∀ x, ‖d₁ x‖ ≤ 1) (h₂ : ∀ x, ‖d₂ x‖ ≤ 1)
    (H : ∀ F : α → ℂ, Measurable F → (∃ M, ∀ x, ‖F x‖ ≤ M) → ∫ x, F x * d₁ x ∂ν₁ = ∫ x, F x * d₂ x ∂ν₂) :
    ∫⁻ x, ‖d₁ x‖ₑ ∂ν₁ = ∫⁻ x, ‖d₂ x‖ₑ ∂ν₂ := by
  have mF : ∀ d : α → ℂ, Measurable d → Measurable fun x => (starRingEnd ℂ (d x)) / (‖d x‖ : ℂ) := fun d hd =>
    (Complex.continuous_conj.measurable.comp hd).div (Complex.measurable_ofReal.comp hd.norm)
  have a := totalVariation_le_of_integral_eq hd₂ h₂ (fun x => phase_mul (d₁ x)) (fun x => phase_norm (d₁ x))
    (H _ (mF d₁ hd₁) ⟨1, fun x => phase_norm (d₁ x)⟩)
  have b := totalVariation_le_of_integral_eq hd₁ h₁ (fun x => phase_mul (d₂ x)) (fun x => phase_norm (d₂ x))
    (H _ (mF d₂ hd₂) ⟨1, fun x => phase_norm (d₂ x)⟩).symm
  rw [← ofReal_integral_norm_eq_lintegral_enorm (integrable_bd hd₁ h₁),
    ← ofReal_integral_norm_eq_lintegral_enorm (integrable_bd hd₂ h₂), le_antisymm a b]

end tv

end ArtinGaloisProofs.SpectralMeasureTransport
