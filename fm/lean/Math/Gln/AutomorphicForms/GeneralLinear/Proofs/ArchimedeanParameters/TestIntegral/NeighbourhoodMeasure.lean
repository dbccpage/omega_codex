import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.Support

open Matrix MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterTestIntegral
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions
variable {𝕜 : Type} [RCLike 𝕜] {N r : ℕ}

instance gl_sc : SecondCountableTopology (GL (Fin r) 𝕜) := by
  have h1 : SecondCountableTopology (Matrix (Fin r) (Fin r) 𝕜) :=
    inferInstanceAs (SecondCountableTopology (Fin r → Fin r → 𝕜))
  have h2 : SecondCountableTopology (Matrix (Fin r) (Fin r) 𝕜)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

theorem nhds_one {V : Set (GL (Fin r) 𝕜)} (hV : V ∈ 𝓝 1) : ∃ δ : ℝ, 0 < δ ∧ ∀ x : GL (Fin r) 𝕜,
    (∀ a b, ‖(x.val - 1) a b‖ ≤ δ) → (∀ a b, ‖(x.inv - 1) a b‖ ≤ δ) → x ∈ V := by
  let j : GL (Fin r) 𝕜 → (Fin r → Fin r → 𝕜) × (Fin r → Fin r → 𝕜) := fun x => (x.val, x.inv)
  have hj : Topology.IsInducing j := by
    have h1 := (Units.isInducing_embedProduct (M := Matrix (Fin r) (Fin r) 𝕜))
    have h2 := ((Homeomorph.refl (Matrix (Fin r) (Fin r) 𝕜)).prodCongr
      (MulOpposite.opHomeomorph (M := Matrix (Fin r) (Fin r) 𝕜)).symm).isInducing
    exact h2.comp h1
  rw [hj.nhds_eq_comap, Filter.mem_comap] at hV
  obtain ⟨W, hW, hWV⟩ := hV
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hW
  refine ⟨δ / 2, half_pos hδ, fun x h1 h2 => hWV (hb ?_)⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor
  · refine (dist_pi_lt_iff hδ).2 fun a => (dist_pi_lt_iff hδ).2 fun b => ?_
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (h1 a b) (half_lt_self hδ)
  · refine (dist_pi_lt_iff hδ).2 fun a => (dist_pi_lt_iff hδ).2 fun b => ?_
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (h2 a b) (half_lt_self hδ)

theorem nu_pos [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure (GL (Fin r) 𝕜)} (hν : NuK ν)
    (hK : IsCompact {o : GL (Fin r) 𝕜 | IsUnitaryGL o})
    (hi : ∀ o : GL (Fin r) 𝕜, IsUnitaryGL o → IsUnitaryGL o⁻¹) {V : Set (GL (Fin r) 𝕜)} (hV : V ∈ 𝓝 1) : 0 < ν V := by
  obtain ⟨hp, hae, hinv⟩ := hν
  obtain ⟨V₀, hV₀, ho, h1⟩ := mem_nhds_iff.1 hV
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 fun h0 => ?_) (measure_mono hV₀)
  have hz : ν {o : GL (Fin r) 𝕜 | IsUnitaryGL o} = 0 := by
    refine hK.measure_zero_of_nhdsWithin fun κ hκ => ?_
    have hc : Continuous fun x : GL (Fin r) 𝕜 => κ⁻¹ * x := continuous_const.mul continuous_id
    refine ⟨(fun x => κ⁻¹ * x) ⁻¹' V₀, mem_nhdsWithin_of_mem_nhds ((ho.preimage hc).mem_nhds (by simpa using h1)), ?_⟩
    rw [← Measure.map_apply hc.measurable ho.measurableSet, (hinv κ⁻¹ (hi κ hκ)).1, h0]
  have h2 : ν {o : GL (Fin r) 𝕜 | IsUnitaryGL o}ᶜ = 0 := hae
  have h3 : ν Set.univ = 1 := measure_univ
  rw [← Set.union_compl_self {o : GL (Fin r) 𝕜 | IsUnitaryGL o}] at h3
  have := measure_union_le (μ := ν) {o : GL (Fin r) 𝕜 | IsUnitaryGL o} {o : GL (Fin r) 𝕜 | IsUnitaryGL o}ᶜ
  rw [h3, hz, h2] at this
  simp at this

end GeneralLinearForms.Proofs₂.ParameterTestIntegral
