import Mathlib
set_option autoImplicit false
open MeasureTheory Topology Filter
noncomputable section
namespace ArtinGaloisProofs.RightAveraging

theorem unif_lc {X : Type*} [TopologicalSpace X] [Group X] [IsTopologicalGroup X] (h : X → ℂ)
    (h1 : IsLocallyConstant h) (h2 : HasCompactSupport h) : ∃ V ∈ 𝓝 (1 : X), ∀ y, ∀ x ∈ V, h (y * x) = h y := by
  classical
  have hW : ∀ y : X, ∃ W : Set X, IsOpen W ∧ (1 : X) ∈ W ∧ ∀ a ∈ W, ∀ b ∈ W, h (y * (a * b)) = h y := by
    intro y
    have hU : {z : X | h (y * z) = h y} ∈ 𝓝 (1 : X) := by
      have ho : IsOpen {z : X | h (y * z) = h y} :=
        (h1.comp_continuous (continuous_const_mul y)).isOpen_fiber (h y)
      exact ho.mem_nhds (by simp)
    obtain ⟨W, hWo, hW1, hWW⟩ := exists_open_nhds_one_mul_subset hU
    exact ⟨W, hWo, hW1, fun a ha b hb => hWW (Set.mul_mem_mul ha hb)⟩
  choose W hWo hW1 hWh using hW
  obtain ⟨t, ht⟩ := h2.isCompact.elim_finite_subcover (fun y => (fun z => y⁻¹ * z) ⁻¹' W y)
    (fun y => (hWo y).preimage (continuous_const_mul _))
    (fun y _ => Set.mem_iUnion.2 ⟨y, by simpa using hW1 y⟩)
  let V₀ : Set X := ⋂ y ∈ t, W y
  have hV₀ : V₀ ∈ 𝓝 (1 : X) := (Filter.biInter_finset_mem t).2 fun y _ => (hWo y).mem_nhds (hW1 y)
  have key : ∀ y ∈ tsupport h, ∀ x ∈ V₀, h (y * x) = h y := by
    intro y hy x hx
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 (ht hy)
    have hxz : x ∈ W z := Set.mem_iInter₂.1 hx z hz
    have e1 : h (z * ((z⁻¹ * y) * x)) = h z := hWh z _ hyz _ hxz
    have e2 : h (z * ((z⁻¹ * y) * 1)) = h z := hWh z _ hyz _ (hW1 z)
    simp only [mul_one, ← mul_assoc, mul_inv_cancel, one_mul] at e1 e2
    rw [e1, e2]
  refine ⟨V₀ ∩ V₀⁻¹, Filter.inter_mem hV₀ (inv_mem_nhds_one X hV₀), fun y x hx => ?_⟩
  by_cases hy : y ∈ tsupport h
  · exact key y hy x hx.1
  by_cases hyx : y * x ∈ tsupport h
  · have := key (y * x) hyx x⁻¹ (Set.mem_inv.1 hx.2)
    simp only [mul_inv_cancel_right] at this
    exact this.symm
  · rw [image_eq_zero_of_notMem_tsupport hy, image_eq_zero_of_notMem_tsupport hyx]

theorem fin_cover {G X : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] (Φ : G → X) {N : Set G}
    (hN1 : N ∈ 𝓝 (1 : G)) (hN : ∀ p, ∀ x ∈ N, Φ (p * x) = Φ p) {S : Set G} (hS : IsCompact S) :
    ∃ t : Finset G, ∀ p ∈ S, ∃ q ∈ t, Φ p = Φ q := by
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun q => (fun z => q⁻¹ * z) ⁻¹' interior N)
    (fun q => isOpen_interior.preimage (continuous_const_mul _))
    (fun p _ => Set.mem_iUnion.2 ⟨p, by simpa using mem_interior_iff_mem_nhds.2 hN1⟩)
  refine ⟨t, fun p hp => ?_⟩
  obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (ht hp)
  refine ⟨q, hq, ?_⟩
  have := hN q _ (interior_subset hpq)
  simpa using this

theorem fib_open {G X : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] (Φ : G → X) {N : Set G}
    (hN1 : N ∈ 𝓝 (1 : G)) (hN : ∀ p, ∀ x ∈ N, Φ (p * x) = Φ p) (φ : X) : IsOpen (Φ ⁻¹' {φ}) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have h0 : (fun z => p⁻¹ * z) ⁻¹' N ∈ 𝓝 p := by
    apply (continuous_const_mul _).continuousAt.preimage_mem_nhds
    simpa using hN1
  refine Filter.mem_of_superset h0 fun z hz => ?_
  have := hN p _ hz
  simp only [mul_inv_cancel_left] at this
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp ⊢
  rw [this, hp]

theorem int_split {G X : Type*} [MeasurableSpace G] (μ : Measure G) (Φ : G → X) (I : Finset X)
    (hm : ∀ φ ∈ I, MeasurableSet (Φ ⁻¹' {φ})) (hcov : ∀ᵐ p ∂μ, Φ p ∈ I) (F : G → ℂ) (hF : Integrable F μ) :
    ∫ p, F p ∂μ = ∑ φ ∈ I, ∫ p in Φ ⁻¹' {φ}, F p ∂μ := by
  classical
  have e : ∀ φ ∈ I, ∫ p in Φ ⁻¹' {φ}, F p ∂μ = ∫ p, (Φ ⁻¹' {φ}).indicator F p ∂μ :=
    fun φ hφ => (integral_indicator (hm φ hφ)).symm
  rw [Finset.sum_congr rfl e, ← integral_finsetSum _ fun φ hφ => hF.indicator (hm φ hφ)]
  refine integral_congr_ae ?_
  filter_upwards [hcov] with p hp
  rw [Finset.sum_eq_single_of_mem (Φ p) hp]
  · rw [Set.indicator_of_mem (by simp)]
  · intro φ _ hne
    exact Set.indicator_of_notMem (by simpa [eq_comm] using hne) _

end ArtinGaloisProofs.RightAveraging
