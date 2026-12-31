import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralFubini.AbsoluteConvergence
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.OrbitColumnExchange
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

theorem split {α β : Type} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasureOnCompacts μ] {K : Set α} (hK : IsCompact K) (hm : MeasurableSet K) {T : α → β}
    (hT : IsLocallyConstant T) {φ : α → ℂ} (hφ : Continuous φ) (hb : ∀ a, ‖φ a‖ ≤ 1) :
    ∃ (S : Finset β) (c : β → ℂ), (∀ f ∈ S, ∃ a, T a = f) ∧
      ∀ P : β → ℂ, ∫ a in K, φ a * P (T a) ∂μ = ∑ f ∈ S, c f * P f := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hfin := (hT.comp_continuous (continuous_subtype_val (p := fun a => a ∈ K))).range_finite
  have hmem : ∀ a ∈ K, T a ∈ hfin.toFinset := fun a ha => hfin.mem_toFinset.2 ⟨⟨a, ha⟩, rfl⟩
  refine ⟨hfin.toFinset, fun f => ∫ a in K, (T ⁻¹' {f}).indicator φ a ∂μ, fun f hf => ?_, fun P => ?_⟩
  · obtain ⟨a, e⟩ := hfin.mem_toFinset.1 hf
    exact ⟨a.1, e⟩
  have hint : IntegrableOn φ K μ := Measure.integrableOn_of_bounded (M := 1) hK.measure_lt_top.ne
    hφ.measurable.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  simp only [← integral_mul_const]
  have hi : ∀ f, Integrable (fun a => (T ⁻¹' {f}).indicator φ a * P f) (μ.restrict K) := fun f =>
    (hint.indicator ((hT.isOpen_fiber f).measurableSet)).mul_const (P f)
  rw [← integral_finsetSum _ fun f _ => hi f]
  refine setIntegral_congr_fun hm fun a ha => ?_
  show φ a * P (T a) = ∑ f ∈ hfin.toFinset, (T ⁻¹' {f}).indicator φ a * P f
  rw [Finset.sum_eq_single (T a)]
  · simp
  · intro f _ hf
    rw [Set.indicator_of_notMem (by simpa using Ne.symm hf), zero_mul]
  · exact fun h => absurd (hmem a ha) h

end ArtinGaloisProofs.OrbitColumnExchange
