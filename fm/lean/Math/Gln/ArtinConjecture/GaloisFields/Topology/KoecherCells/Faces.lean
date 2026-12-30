import Gln.ArtinConjecture.GaloisFields.Topology.KoecherCells.Statements

set_option autoImplicit false

noncomputable section

namespace ArtinGaloisProofs.ConeHullFaces
open Classical ArtinGalois.TFan ArtinGalois.TFanR

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma exists_dom (C : Set E) (hC : IsClosed C) (hsm : ∀ z ∈ C, ∀ t : ℝ, 0 < t → t • z ∈ C)
    (ℓ μ : E →L[ℝ] ℝ) (hpos : ∀ z ∈ C, z ≠ 0 → 0 < ℓ z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ C, -(M * ℓ z) ≤ μ z := by
  have hK : IsCompact (Metric.sphere (0 : E) 1 ∩ C) := (isCompact_sphere 0 1).inter_right hC
  have hne : ∀ z ∈ Metric.sphere (0 : E) 1 ∩ C, z ≠ 0 := by
    intro z hz h0
    simpa [h0] using hz.1
  have hc : ContinuousOn (fun z => -(μ z) / ℓ z) (Metric.sphere (0 : E) 1 ∩ C) :=
    (μ.continuous.neg.continuousOn).div ℓ.continuous.continuousOn
      (fun z hz => (hpos z hz.2 (hne z hz)).ne')
  obtain ⟨M, hM⟩ := hK.bddAbove_image hc
  refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
  by_cases h0 : z = 0
  · simp [h0]
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hmem : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : E) 1 ∩ C := by
    refine ⟨?_, hsm z hz _ (inv_pos.2 hn)⟩
    simp [norm_smul, hn.ne']
  have h1 := hM ⟨_, hmem, rfl⟩
  simp only [map_smul, smul_eq_mul] at h1
  have hl := hpos z hz h0
  rw [← mul_neg, mul_div_mul_left _ _ (inv_ne_zero hn.ne')] at h1
  have h2 : -(μ z) / ℓ z ≤ max M 0 := h1.trans (le_max_left _ _)
  rw [div_le_iff₀ hl] at h2
  linarith

omit [FiniteDimensional ℝ E] in
lemma smul_mem_closure_cone {Ω : Set E} (h : ∀ z ∈ Ω, ∀ t : ℝ, 0 < t → t • z ∈ Ω) :
    ∀ z ∈ closure Ω, ∀ t : ℝ, 0 < t → t • z ∈ closure Ω := fun _ hz t ht =>
  map_mem_closure (continuous_const_smul t) hz (fun _ hx => h _ hx t ht)

omit [FiniteDimensional ℝ E] in
lemma exists_margin (S : Set E) (ℓ : E →L[ℝ] ℝ) (m : ℝ) (hfin : {s | s ∈ S ∧ ℓ s ≤ m + 1}.Finite) :
    ∃ η : ℝ, 0 < η ∧ ∀ s ∈ S, m < ℓ s → m + η ≤ ℓ s := by
  by_cases hne : ({s | s ∈ S ∧ ℓ s ≤ m + 1} ∩ {s | m < ℓ s}).Nonempty
  · obtain ⟨a, ha, hmin⟩ := Set.exists_min_image _ (fun s => ℓ s) (hfin.inter_of_left _) hne
    refine ⟨ℓ a - m, sub_pos.2 ha.2, fun s hs hlt => ?_⟩
    by_cases h1 : ℓ s ≤ m + 1
    · have : ℓ a ≤ ℓ s := hmin s ⟨⟨hs, h1⟩, hlt⟩
      linarith
    · have := ha.1.2
      linarith
  · refine ⟨1, one_pos, fun s hs hlt => ?_⟩
    by_contra hcon
    exact hne ⟨s, ⟨hs, (not_le.1 hcon).le⟩, hlt⟩

end ArtinGaloisProofs.ConeHullFaces

namespace ArtinGalois.TFanR
open Classical ArtinGalois.TFan ArtinGaloisProofs.ConeHullFaces

theorem koecherFacesAreCells_holds : ArtinGalois.TFanR.KoecherFacesAreCells := by
  unfold ArtinGalois.TFanR.KoecherFacesAreCells
  intro hArg E _ _ _ Ω S hyp F hF μ c hge ⟨v0, hv0, hμv0⟩
  obtain ⟨hFne, ℓ, hℓ, hFeq⟩ := hF
  have hmemF : ∀ s, s ∈ F ↔ s ∈ S ∧ ∀ t ∈ S, ℓ s ≤ ℓ t := fun s => Set.ext_iff.1 hFeq s
  obtain ⟨hv0S, hyp501⟩ := (hmemF v0).1 hv0
  have hFm : ∀ s ∈ F, ℓ s = ℓ v0 := fun s hs =>
    le_antisymm (((hmemF s).1 hs).2 _ hv0S) (hyp501 s ((hmemF s).1 hs).1)
  have hoff : ∀ s ∈ S, s ∉ F → ℓ v0 < ℓ s := by
    intro s hs hsF
    by_contra hcon
    exact hsF ((hmemF s).2 ⟨hs, fun t ht => (not_lt.1 hcon).trans (hyp501 t ht)⟩)
  obtain ⟨η, hη, hgap⟩ := exists_margin S ℓ (ℓ v0) ((hArg E Ω S hyp ℓ hℓ).1 _)
  have hsmul : ∀ z ∈ Ω, ∀ t : ℝ, 0 < t → t • z ∈ Ω := hyp.cone.2.2.2.2.1
  obtain ⟨M, hM0, hM⟩ := exists_dom (closure Ω) isClosed_closure (smul_mem_closure_cone hsmul) ℓ μ hℓ
  set m := ℓ v0 with hm
  have hm0 : 0 ≤ m := by
    by_cases h0 : v0 = 0
    · simp [hm, h0]
    · exact (hℓ _ (subset_closure (hyp.sub hv0S)) h0).le
  set D := M * (m + η) + |c| + η * M + η with hD
  have hDpos : 0 < D := by positivity
  set ε := η / (2 * D) with hε
  have hεpos : 0 < ε := by positivity
  have hεD : ε * D = η / 2 := by
    rw [hε]
    field_simp
  have hεM : ε * M < 1 := by
    have h1 : η * (ε * M) + ε * η ≤ η / 2 := by
      rw [← hεD, hD]
      have : 0 ≤ ε * (M * (m + η) + |c|) := by positivity
      nlinarith
    nlinarith [mul_pos hεpos hη]
  let ℓ' : E →L[ℝ] ℝ := ℓ + ε • μ
  have hev : ∀ z, ℓ' z = ℓ z + ε * μ z := fun z => by simp [ℓ']
  have hlow : ∀ z ∈ closure Ω, (1 - ε * M) * ℓ z ≤ ℓ' z := by
    intro z hz
    have := mul_le_mul_of_nonneg_left (hM z hz) hεpos.le
    rw [hev]
    linarith
  have hv0val : ℓ' v0 = m + ε * c := by rw [hev, hμv0]
  have hfar : ∀ s ∈ S, s ∉ F → m + ε * c < ℓ' s := by
    intro s hs hsF
    have h1 : (1 - ε * M) * (m + η) ≤ (1 - ε * M) * ℓ s :=
      mul_le_mul_of_nonneg_left (hgap s hs (hoff s hs hsF)) (by linarith)
    have h2 := hlow s (subset_closure (hyp.sub hs))
    have h3 : ε * (M * (m + η)) + ε * c ≤ η / 2 := by
      rw [← hεD, hD]
      have h4 : ε * c ≤ ε * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) hεpos.le
      have h5 : 0 ≤ ε * (η * M + η) := by positivity
      linarith
    linarith
  refine ⟨⟨v0, Finset.mem_filter.2 ⟨hv0, hμv0⟩⟩, ℓ', fun z hz h0 => ?_, ?_⟩
  · exact lt_of_lt_of_le (mul_pos (by linarith) (hℓ z hz h0)) (hlow z hz)
  ext s
  simp only [Finset.coe_filter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hsF, hμs⟩
    refine ⟨((hmemF s).1 hsF).1, fun t ht => ?_⟩
    have hs' : ℓ' s = m + ε * c := by rw [hev, hμs, hFm s hsF]
    rw [hs']
    by_cases htF : t ∈ F
    · rw [hev, hFm t htF]
      have := mul_le_mul_of_nonneg_left (hge t htF) hεpos.le
      linarith
    · exact (hfar t ht htF).le
  · rintro ⟨hs, hmin⟩
    have h1 : ℓ' s ≤ m + ε * c := hv0val ▸ hmin v0 hv0S
    have hsF : s ∈ F := by
      by_contra hsF
      exact absurd (hfar s hs hsF) (not_lt.2 h1)
    refine ⟨hsF, le_antisymm ?_ (hge s hsF)⟩
    rw [hev, hFm s hsF] at h1
    exact le_of_mul_le_mul_left (by linarith) hεpos

end ArtinGalois.TFanR
