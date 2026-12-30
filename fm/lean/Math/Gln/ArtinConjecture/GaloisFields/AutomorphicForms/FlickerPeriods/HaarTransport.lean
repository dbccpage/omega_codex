import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Topology
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.PeriodTransport

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]

theorem smul_preimage (Φ : G →* H) (Γ : Subgroup G) (Γ' : Subgroup H) (hΓ : ∀ g ∈ Γ, Φ g ∈ Γ')
    (D : Set H) (γ : Γ) :
    γ • (Φ ⁻¹' D) = Φ ⁻¹' ((⟨Φ γ.1, hΓ _ γ.2⟩ : Γ') • D) := by
  ext x
  simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, Subgroup.smul_def, smul_eq_mul,
    map_mul, map_inv]

theorem transport (Φ : G →* H) (hΦ : IsClosedEmbedding Φ) (Γ : Subgroup G) (Γ' : Subgroup H)
    (hΓ : Φ '' (Γ : Set G) = Γ') (μ : Measure H) (D : Set H) (hc : IsFiniteMeasureOnCompacts μ)
    (hS : μ (Set.range Φ)ᶜ = 0) (hinv : ∀ h ∈ Set.range Φ, μ.map (h * ·) = μ)
    (hD : IsFundamentalDomain Γ' D μ) (f : H → ℂ) (hf : ∫ x in D, f x ∂μ ≠ 0) :
    ∃ (μ₁ : Measure G) (D₁ : Set G), μ₁.IsHaarMeasure ∧ IsFundamentalDomain Γ D₁ μ₁ ∧
      ∫ g in D₁, f (Φ g) ∂μ₁ ≠ 0 := by
  have hme : MeasurableEmbedding Φ := hΦ.measurableEmbedding
  have hmap : (μ.comap Φ).map Φ = μ := by
    rw [hme.map_comap]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hS)
  set μ₁ := μ.comap Φ with hμ₁
  have hqmp : Measure.QuasiMeasurePreserving Φ μ₁ μ := ⟨hme.measurable, by rw [hmap]⟩
  have hΓ' : ∀ g ∈ Γ, Φ g ∈ Γ' := fun g hg => by
    rw [← SetLike.mem_coe, ← hΓ]; exact ⟨g, hg, rfl⟩
  have hinv₁ : μ₁.IsMulLeftInvariant := ⟨fun g => by
    calc μ₁.map (g * ·) = ((μ₁.map (g * ·)).map Φ).comap Φ := (hme.comap_map _).symm
      _ = ((μ₁.map Φ).map (Φ g * ·)).comap Φ := by
          rw [Measure.map_map hme.measurable (continuous_const_mul g).measurable,
            Measure.map_map (continuous_const_mul _).measurable hme.measurable]
          congr 2
          funext x
          simp [map_mul]
      _ = μ₁ := by rw [hmap, hinv _ ⟨g, rfl⟩]⟩
  have hfin : IsFiniteMeasureOnCompacts μ₁ := ⟨fun K hK => by
    rw [hμ₁, hme.comap_apply]
    exact (hK.image hΦ.continuous).measure_lt_top⟩
  have hne : μ₁ ≠ 0 := by
    intro h0
    apply hf
    rw [← hmap, h0, Measure.map_zero, Measure.restrict_zero, integral_zero_measure]
  have hpos : μ₁.IsOpenPosMeasure := ⟨fun U hU hU0 h0 => by
    obtain ⟨u, hu⟩ := hU0
    have hnull : ∀ g : G, μ₁ ((g * ·) ⁻¹' U) = 0 := fun g => by
      rw [← Measure.map_apply (continuous_const_mul g).measurable hU.measurableSet, map_mul_left_eq_self]
      exact h0
    obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun g : G => (g * ·) ⁻¹' U)
      (fun g => hU.preimage (continuous_const_mul g))
    have hcov : (⋃ g ∈ T, (g * ·) ⁻¹' U) = Set.univ := by
      rw [hTU, Set.eq_univ_iff_forall]
      intro x
      exact Set.mem_iUnion.2 ⟨u * x⁻¹, by simp [hu]⟩
    apply hne
    rw [← Measure.measure_univ_eq_zero, ← hcov]
    exact (measure_biUnion_null_iff hT).2 fun g _ => hnull g⟩
  have hHaar : μ₁.IsHaarMeasure := { }
  refine ⟨μ₁, Φ ⁻¹' D, hHaar, ?_, ?_⟩
  · refine ⟨hD.nullMeasurableSet.preimage hqmp, ?_, ?_⟩
    · filter_upwards [hqmp.ae hD.ae_covers] with g hg
      obtain ⟨γ, hγ⟩ := hg
      have h1 : (γ : H) ∈ (Φ '' (Γ : Set G)) := by rw [hΓ]; exact γ.2
      obtain ⟨γ₁, hγ₁, hΦγ⟩ := h1
      refine ⟨⟨γ₁, hγ₁⟩, ?_⟩
      show Φ (γ₁ * g) ∈ D
      rw [map_mul, hΦγ]
      exact hγ
    · intro γ δ hγδ
      have hne' : (⟨Φ γ.1, hΓ' _ γ.2⟩ : Γ') ≠ ⟨Φ δ.1, hΓ' _ δ.2⟩ := by
        intro h
        apply hγδ
        exact Subtype.ext (hme.injective (congrArg Subtype.val h))
      have := hD.aedisjoint hne'
      show μ₁ (γ • (Φ ⁻¹' D) ∩ δ • (Φ ⁻¹' D)) = 0
      rw [smul_preimage Φ Γ Γ' hΓ' D γ, smul_preimage Φ Γ Γ' hΓ' D δ, ← Set.preimage_inter]
      exact hqmp.preimage_null this
  · rw [← hme.setIntegral_map, hmap]
    exact hf

end ArtinGaloisProofs.PeriodTransport
