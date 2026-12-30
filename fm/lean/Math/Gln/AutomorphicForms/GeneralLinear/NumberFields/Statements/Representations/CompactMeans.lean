import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Statement

open MeasureTheory Topology

namespace GeneralLinearForms.MainStatements₂.Places

theorem integral_eq {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ ν : Measure G)
    [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] {f : G → ℂ} (hf : Continuous f) : ∫ x, f x ∂μ = ∫ x, f x ∂ν := by
  have key (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] {g : G → ℝ} (hg : Continuous g) :
      ∫ x, g x ∂μ = (∫ x, g x ∂Measure.haar) / (Measure.haar (G := G)).real Set.univ := by
    have h := fun {g : G → ℝ} (hg : Continuous g) =>
      Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μ Measure.haar hg (HasCompactSupport.of_compactSpace g)
    simp only [integral_smul_nnreal_measure, smul_eq_mul, NNReal.smul_def] at h
    have h1 := h (g := fun _ => 1) continuous_const
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    have h0 : (Measure.haar (G := G)).real Set.univ ≠ 0 := fun e => by simp [e] at h1
    rw [h hg, eq_div_iff h0, mul_right_comm, ← h1, one_mul]
  have i (μ : Measure G) [IsProbabilityMeasure μ] : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  rw [← integral_re_add_im (i μ), ← integral_re_add_im (i ν), key μ (by fun_prop), key μ (by fun_prop), key ν (by fun_prop), key ν (by fun_prop)]

variable {p : ℕ} [Fact p.Prime] {J : Subgroup (Weil p)} {F : Weil p → ℂ}

theorem mean_eq (hJ : IsCompact (J : Set (Weil p))) (hF : Continuous F) [m : MeasurableSpace J] [BorelSpace J] (ν : Measure J) [l : ν.IsMulLeftInvariant]
    [r : IsProbabilityMeasure ν] : mean J F = ∫ τ : J, F τ ∂ν := by
  obtain rfl : m = borel J := BorelSpace.measurable_eq
  have := isCompact_iff_compactSpace.1 hJ
  let := borel J
  obtain ⟨_, _⟩ := Classical.epsilon_spec (p := fun ν : Measure J => ν.IsMulLeftInvariant ∧ IsProbabilityMeasure ν) ⟨ν, l, r⟩
  exact integral_eq (G := J) _ _ (hF.comp continuous_subtype_val)

theorem mean_eq_average {I : Subgroup (Weil p)} (hI : IsCompact (I : Set (Weil p))) (hJ : IsCompact (J : Set (Weil p))) (o : IsOpen (J : Set (Weil p))) (le : J ≤ I)
    (hF : Continuous F) [MeasurableSpace I] [BorelSpace I] (μ : Measure I) [μ.IsHaarMeasure] : mean J F = ⨍ τ in {τ : I | τ.1 ∈ J}, F τ ∂μ := by
  have := isCompact_iff_compactSpace.1 hI
  borelize ↥J
  have rg : Set.range (Subgroup.inclusion le) = {τ : I | τ.1 ∈ J} := Set.range_inclusion le
  have em : IsOpenEmbedding (Subgroup.inclusion le) := .inclusion le (o.preimage continuous_subtype_val)
  have me := em.measurableEmbedding
  have : (μ.comap (Subgroup.inclusion le)).IsMulLeftInvariant := Measure.IsMulLeftInvariant.comap μ me
  have u : μ.comap (Subgroup.inclusion le) Set.univ = μ {τ : I | τ.1 ∈ J} := by rw [me.comap_apply, Set.image_univ, rg]
  have : IsProbabilityMeasure ((μ {τ : I | τ.1 ∈ J})⁻¹ • μ.comap (Subgroup.inclusion le)) := ⟨by
    rw [Measure.smul_apply, u]
    exact ENNReal.inv_mul_cancel ((o.preimage continuous_subtype_val).measure_ne_zero μ ⟨1, J.one_mem⟩) (measure_ne_top _ _)⟩
  rw [mean_eq hJ hF ((μ {τ : I | τ.1 ∈ J})⁻¹ • μ.comap (Subgroup.inclusion le)), setAverage_eq', integral_smul_measure, integral_smul_measure, ← rg, ← me.map_comap,
    me.integral_map]
  rfl

end GeneralLinearForms.MainStatements₂.Places
