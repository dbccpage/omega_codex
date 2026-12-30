import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Part03

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

private theorem nice_puncturedLine_of_finite (S : Set ℂ) (hS : S.Finite) : Nice (Lf S) := by
  intro x U hU
  obtain ⟨t0, ht0U, hto, hxt⟩ := mem_nhds_iff.1 hU
  obtain ⟨t, ht', rfl⟩ := isOpen_induced_iff.1 hto
  have ht : t ∈ nhds x.1 := ht'.mem_nhds hxt
  have htU : Subtype.val ⁻¹' t ⊆ U := ht0U
  have hc : Sᶜ ∈ nhds x.1 := hS.isClosed.isOpen_compl.mem_nhds x.2
  obtain ⟨r, hr, hrb⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ht hc)
  refine ⟨Subtype.val ⁻¹' Metric.ball x.1 r, fun z hz => htU (hrb hz).1,
    Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self hr, ?_⟩
  have himg : (Subtype.val : Lf S → ℂ) '' (Subtype.val ⁻¹' Metric.ball x.1 r) =
      Metric.ball x.1 r := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype]
    exact Set.inter_eq_left.2 (fun z hz => (hrb hz).2)
  have hb : IsSimplyConnected (Metric.ball x.1 r) := by
    have := Metric.contractibleSpace_ball (x := x.1) hr
    show SimplyConnectedSpace _
    infer_instance
  rw [← himg, Topology.IsEmbedding.subtypeVal.isSimplyConnected_image] at hb
  exact hb

private theorem pathConnectedSpace_Lf_of_finite (hC : ConfigurationFact) (S : Set ℂ) (hS : S.Finite) : PathConnectedSpace (Lf S) := by
  have : Finite S := hS.to_subtype
  let a : PlaneConfiguration S := ⟨Subtype.val, Subtype.val_injective⟩
  have := (hC S).2.2 a
  have hr : Set.range a.1 = S := Subtype.range_coe
  let f : PuncturedLine a → Lf S := fun z => ⟨z.1, fun h => z.2 ((Set.ext_iff.1 hr _).2 h)⟩
  refine Function.Surjective.pathConnectedSpace (f := f) ?_
    (continuous_subtype_val.subtype_mk _)
  intro z
  exact ⟨⟨z.1, fun h => z.2 ((Set.ext_iff.1 hr _).1 h)⟩, rfl⟩

theorem galoisTopologyFact1Implication_holds : galoisActionStatement2 := fun hC S hS => ⟨nice_puncturedLine_of_finite S hS, pathConnectedSpace_Lf_of_finite hC S hS⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
