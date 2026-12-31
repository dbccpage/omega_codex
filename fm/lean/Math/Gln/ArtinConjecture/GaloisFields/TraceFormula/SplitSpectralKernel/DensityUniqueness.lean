import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSpectralKernel.QuotientNeighbourhood
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPairEmbedding

section grp
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem eq_open {X : Type} [TopologicalSpace X] {f g : X → ℂ} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) :
    IsOpen {z | f z = g z} := by
  have : {z | f z = g z} = {z | (f - g) z = 0} := by ext z; simp [sub_eq_zero]
  rw [this]; exact (hf.sub hg).isOpen_fiber 0

theorem lc_left {f : G → ℂ} (hf : IsLocallyConstant f) (hs : HasCompactSupport f) :
    ∃ V ∈ 𝓝 (1 : G), ∀ n ∈ V, ∀ y, f (n * y) = f y := by
  have hS : IsOpen {z : G × G | f (z.1 * z.2) = f z.2} :=
    eq_open (f := fun z : G × G => f (z.1 * z.2)) (g := fun z => f z.2)
      (hf.comp_continuous (by fun_prop)) (hf.comp_continuous continuous_snd)
  have hev := hs.isCompact.eventually_forall_of_forall_eventually (x₀ := (1 : G))
    (P := fun n y => f (n * y) = f y) fun y _ => hS.mem_nhds (by simp)
  obtain ⟨V, hV, hVP⟩ := Filter.eventually_iff_exists_mem.1 hev
  refine ⟨V ∩ V⁻¹, Filter.inter_mem hV (inv_mem_nhds_one G hV), fun n hn y => ?_⟩
  by_cases hy : y ∈ tsupport f
  · exact hVP n hn.1 y hy
  · by_contra hne
    have h0 : f y = 0 := image_eq_zero_of_notMem_tsupport hy
    have hny : n * y ∈ tsupport f := subset_tsupport f (by rw [Function.mem_support]; rwa [h0] at hne)
    have := hVP n⁻¹ (by simpa using hn.2) (n * y) hny
    rw [inv_mul_cancel_left] at this
    exact hne this.symm

theorem lc_right {f : G → ℂ} (hf : IsLocallyConstant f) (hs : HasCompactSupport f) :
    ∃ V ∈ 𝓝 (1 : G), ∀ n ∈ V, ∀ y, f (y * n) = f y := by
  have hS : IsOpen {z : G × G | f (z.2 * z.1) = f z.2} :=
    eq_open (f := fun z : G × G => f (z.2 * z.1)) (g := fun z => f z.2)
      (hf.comp_continuous (by fun_prop)) (hf.comp_continuous continuous_snd)
  have hev := hs.isCompact.eventually_forall_of_forall_eventually (x₀ := (1 : G))
    (P := fun n y => f (y * n) = f y) fun y _ => hS.mem_nhds (by simp)
  obtain ⟨V, hV, hVP⟩ := Filter.eventually_iff_exists_mem.1 hev
  refine ⟨V ∩ V⁻¹, Filter.inter_mem hV (inv_mem_nhds_one G hV), fun n hn y => ?_⟩
  by_cases hy : y ∈ tsupport f
  · exact hVP n hn.1 y hy
  · by_contra hne
    have h0 : f y = 0 := image_eq_zero_of_notMem_tsupport hy
    have hny : y * n ∈ tsupport f := subset_tsupport f (by rw [Function.mem_support]; rwa [h0] at hne)
    have := hVP n⁻¹ (by simpa using hn.2) (y * n) hny
    rw [mul_inv_cancel_right] at this
    exact hne this.symm

theorem lc_of_right {f : G → ℂ} {V : Set G} (hV : V ∈ 𝓝 (1 : G)) (hf : ∀ n ∈ V, ∀ y, f (y * n) = f y) :
    IsLocallyConstant f := by
  obtain ⟨U, hUV, hU, hU1⟩ := mem_nhds_iff.1 hV
  refine (IsLocallyConstant.iff_exists_open f).2 fun g => ?_
  refine ⟨(fun g' => g⁻¹ * g') ⁻¹' U, hU.preimage (continuous_const.mul continuous_id), by simpa using hU1, ?_⟩
  intro g' hg'
  have := hf (g⁻¹ * g') (hUV hg') g
  rwa [mul_inv_cancel_left] at this

theorem lc_of_left {f : G → ℂ} {V : Set G} (hV : V ∈ 𝓝 (1 : G)) (hf : ∀ n ∈ V, ∀ y, f (n * y) = f y) :
    IsLocallyConstant f := by
  obtain ⟨U, hUV, hU, hU1⟩ := mem_nhds_iff.1 hV
  refine (IsLocallyConstant.iff_exists_open f).2 fun g => ?_
  refine ⟨(fun g' => g' * g⁻¹) ⁻¹' U, hU.preimage (continuous_id.mul continuous_const), by simpa using hU1, ?_⟩
  intro g' hg'
  have := hf (g' * g⁻¹) (hUV hg') g
  rwa [inv_mul_cancel_right] at this
end grp

section ae
variable {Ω : Type} [MeasurableSpace Ω]

theorem ae_eq_of_integral_boundedMeasurable_mul_eq (ν : Measure Ω) [IsFiniteMeasure ν] (f g : Ω → ℂ) (hf : Integrable f ν) (hg : Integrable g ν)
    (h : ∀ F : Ω → ℂ, ArtinGalois.AdelicMeasuresSpectralDensities.IsBoundedMeasurable₃ F → ∫ x, F x * f x ∂ν = ∫ x, F x * g x ∂ν) : f =ᵐ[ν] g := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq f g hf hg fun s hs _ => ?_
  have hF : ArtinGalois.AdelicMeasuresSpectralDensities.IsBoundedMeasurable₃ (s.indicator (fun _ => (1 : ℂ))) :=
    ⟨measurable_const.indicator hs, 1, fun x => by
      by_cases hx : x ∈ s <;> simp [Set.indicator, hx]⟩
  have := h _ hF
  have e : ∀ φ : Ω → ℂ, (fun x => s.indicator (fun _ => (1 : ℂ)) x * φ x) = s.indicator φ := fun φ => by
    funext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [e, e, integral_indicator hs, integral_indicator hs] at this
  exact this
end ae
end ArtinGaloisProofs.SplitPairEmbedding
