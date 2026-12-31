import Mathlib

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Polynomial Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityKernelPolynomials

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
variable (η ρ : Measure G) [η.IsHaarMeasure] [η.IsMulRightInvariant] [IsFiniteMeasure ρ]

theorem integrable_prod_of_compact_support (Ψ : G × G → ℂ) (hΨ : Continuous Ψ) (T S : Set G) (hT : IsCompact T) (hSc : IsCompact S) (hS : ∀ᵐ o ∂ρ, o ∈ S)
    (h0 : ∀ x o, o ∈ S → x ∉ T → Ψ (x, o) = 0) : Integrable Ψ (η.prod ρ) := by
  obtain ⟨M, hM⟩ := (hT.prod hSc).exists_bound_of_continuousOn hΨ.continuousOn
  have hI : Integrable (Set.indicator (T ×ˢ Set.univ) (fun _ : G × G => M)) (η.prod ρ) := by
    rw [integrable_indicator_iff (hT.measurableSet.prod MeasurableSet.univ)]
    refine integrableOn_const ?_
    rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hT.measure_lt_top.ne (measure_ne_top _ _)
  refine hI.mono' hΨ.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hS] with p hp
  by_cases hx : p.1 ∈ T
  · rw [Set.indicator_of_mem (show p ∈ T ×ˢ Set.univ from ⟨hx, trivial⟩)]; exact hM p ⟨hx, hp⟩
  · rw [show Ψ p = 0 from h0 p.1 p.2 hp hx, Set.indicator_of_notMem (fun h : p ∈ T ×ˢ Set.univ => hx h.1), norm_zero]

def cv (e K : G → ℂ) (x : G) : ℂ := ∫ o, e o * K (x * o⁻¹) ∂ρ

variable (S : Set G) (hSc : IsCompact S) (hS : ∀ᵐ o ∂ρ, o ∈ S) (e : G → ℂ) (he : Continuous e) (K : G → ℂ) (hK : Continuous K) (hKc : HasCompactSupport K)

include hSc hS he hK hKc in
theorem continuous_kernelConvolution : Continuous (cv ρ e K) := by
  obtain ⟨Me, hMe⟩ := hSc.exists_bound_of_continuousOn he.continuousOn
  obtain ⟨MK, hMK⟩ := hKc.exists_bound_of_continuous hK
  refine continuous_of_dominated (bound := fun _ => Me * MK) (fun x => (he.mul (hK.comp (continuous_const.mul continuous_inv))).aestronglyMeasurable)
    (fun x => ?_) (integrable_const _) (ae_of_all _ fun o => continuous_const.mul (hK.comp (continuous_id.mul continuous_const)))
  filter_upwards [hS] with o ho
  rw [norm_mul]
  exact mul_le_mul (hMe o ho) (hMK _) (norm_nonneg _) ((norm_nonneg _).trans (hMe o ho))

include hSc hS hKc in
theorem hasCompactSupport_kernelConvolution : HasCompactSupport (cv ρ e K) := by
  refine HasCompactSupport.intro (hKc.isCompact.mul hSc) fun x hx => integral_eq_zero_of_ae ?_
  filter_upwards [hS] with o ho
  have : K (x * o⁻¹) = 0 := by
    by_contra hne
    exact hx ⟨x * o⁻¹, subset_tsupport _ hne, o, ho, by simp⟩
  simp [this]

include hSc hS he hK hKc in
theorem int1 (u : G → ℂ) (hu : Continuous u) : Integrable (fun p : G × G => K p.1 * (e p.2 * u (p.1 * p.2))) (η.prod ρ) :=
  integrable_prod_of_compact_support η ρ _ ((hK.comp continuous_fst).mul ((he.comp continuous_snd).mul (hu.comp (continuous_fst.mul continuous_snd)))) (tsupport K) S hKc.isCompact hSc hS
    fun x o _ hx => by simp [image_eq_zero_of_notMem_tsupport hx]

include hSc hS he hK hKc in
theorem int2 (u : G → ℂ) (hu : Continuous u) : Integrable (fun p : G × G => K (p.1 * p.2⁻¹) * (e p.2 * u p.1)) (η.prod ρ) :=
  integrable_prod_of_compact_support η ρ _ ((hK.comp (continuous_fst.mul continuous_snd.inv)).mul ((he.comp continuous_snd).mul (hu.comp continuous_fst))) (tsupport K * S) S (hKc.isCompact.mul hSc) hSc hS
    fun x o ho hx => by
      have : K (x * o⁻¹) = 0 := by
        by_contra hne
        exact hx ⟨x * o⁻¹, subset_tsupport _ hne, o, ho, by simp⟩
      simp [this]

include hSc hS he hK hKc in
theorem integrable_kernel_mul_integral_translate (u : G → ℂ) (hu : Continuous u) : Integrable (fun x => K x * ∫ o, e o * u (x * o) ∂ρ) η := by
  have := (int1 η ρ S hSc hS e he K hK hKc u hu).integral_prod_left
  refine this.congr (ae_of_all _ fun x => ?_)
  exact integral_const_mul (K x) (fun o => e o * u (x * o))

include hSc hS he hK hKc in
theorem integral_kernel_mul_integral_eq_kernelConvolution (u : G → ℂ) (hu : Continuous u) : ∫ x, K x * ∫ o, e o * u (x * o) ∂ρ ∂η = ∫ x, cv ρ e K x * u x ∂η := by
  have s1 : ∫ x, K x * ∫ o, e o * u (x * o) ∂ρ ∂η = ∫ x, ∫ o, K x * (e o * u (x * o)) ∂ρ ∂η :=
    integral_congr_ae (ae_of_all _ fun x => (integral_const_mul _ _).symm)
  have s2 := integral_integral_swap (f := fun x o => K x * (e o * u (x * o))) (int1 η ρ S hSc hS e he K hK hKc u hu)
  have s3 : ∀ o, ∫ x, K x * (e o * u (x * o)) ∂η = ∫ x, K (x * o⁻¹) * (e o * u x) ∂η := fun o => by
    have := integral_mul_right_eq_self (μ := η) (fun x => K (x * o⁻¹) * (e o * u x)) o
    rw [← this]
    simp
  have s4 := integral_integral_swap (f := fun x o => K (x * o⁻¹) * (e o * u x)) (int2 η ρ S hSc hS e he K hK hKc u hu)
  rw [s1, s2]
  simp only [s3]
  rw [← s4]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show ∫ o, K (x * o⁻¹) * (e o * u x) ∂ρ = (∫ o, e o * K (x * o⁻¹) ∂ρ) * u x
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun o => ?_)
  show K (x * o⁻¹) * (e o * u x) = e o * K (x * o⁻¹) * u x
  ring

end GeneralLinearForms.Proofs₂.AdmissibilityKernelPolynomials
