import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.IwasawaIntegrationMatrices

open MeasureTheory Measure TopologicalSpace

noncomputable section
namespace GeneralLinearForms.GodementJacquet.CompactSubgroupHaarMeasure
open GeneralLinearForms.GodementJacquet

theorem right_inv {J : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [CompactSpace J] [T2Space J]
    [MeasurableSpace J] [BorelSpace J] (μ : Measure J) [IsHaarMeasure μ] [IsProbabilityMeasure μ] (g : J) :
    μ.map (· * g) = μ := by
  have hm : Measurable (· * g : J → J) := measurable_mul_const g
  have h := isMulInvariant_eq_smul_of_compactSpace (μ.map (· * g)) μ
  have hu : (μ.map (· * g)) Set.univ = 1 := by rw [map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [h, Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_eq_one] at hu
  rw [h, hu, one_smul]

theorem main : St_nu := by
  intro K _ _ n J hJ
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  let μ : Measure J := haarMeasure ⊤
  have : IsProbabilityMeasure μ :=
    ⟨by simpa using haarMeasure_self (K₀ := (⊤ : PositiveCompacts J))⟩
  have hv : Measurable (Subtype.val : J → GL (Fin n) K) := measurable_subtype_coe
  have hJm : MeasurableSet (J : Set (GL (Fin n) K)) := hJ.isClosed.measurableSet
  refine ⟨μ.map Subtype.val, ⟨inferInstance, ?_, fun κ hκ => ⟨?_, ?_⟩, fun U hU ⟨κ, hκ, hκU⟩ => ?_⟩⟩
  · exact (ae_map_iff hv.aemeasurable hJm).2 (Filter.Eventually.of_forall fun x => x.2)
  · have e : (κ * ·) ∘ (Subtype.val : J → GL (Fin n) K) = Subtype.val ∘ ((⟨κ, hκ⟩ : J) * ·) := rfl
    rw [map_map (measurable_const_mul κ) hv, e, ← map_map hv (measurable_const_mul _), map_mul_left_eq_self]
  · have e : (· * κ) ∘ (Subtype.val : J → GL (Fin n) K) = Subtype.val ∘ (· * (⟨κ, hκ⟩ : J)) := rfl
    rw [map_map (measurable_mul_const κ) hv, e, ← map_map hv (measurable_mul_const _), right_inv]
  · rw [map_apply hv hU.measurableSet]
    exact (hU.preimage continuous_subtype_val).measure_pos μ ⟨⟨κ, hκ⟩, hκU⟩

end GeneralLinearForms.GodementJacquet.CompactSubgroupHaarMeasure
