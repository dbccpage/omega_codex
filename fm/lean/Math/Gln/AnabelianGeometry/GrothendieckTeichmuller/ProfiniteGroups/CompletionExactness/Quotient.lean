import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1

theorem mapsDifferByCentraliser_holds : MapsDifferByCentraliser := by
  intro H Q _ _ f g R h hR hfg r hr
  have h1 : f (h * r * h⁻¹) = g (h * r * h⁻¹) := hfg _ (hR r hr)
  simp only [map_mul, map_inv, hfg r hr] at h1
  show (g h)⁻¹ * f h * g r = g r * ((g h)⁻¹ * f h)
  have h2 : f h * g r = g h * g r * (g h)⁻¹ * f h := by
    rw [← h1]; group
  calc (g h)⁻¹ * f h * g r = (g h)⁻¹ * (f h * g r) := by group
    _ = (g h)⁻¹ * (g h * g r * (g h)⁻¹ * f h) := by rw [h2]
    _ = g r * ((g h)⁻¹ * f h) := by group

theorem p1_quo : ProfiniteQuotientStatement := by
  intro P _ _ hP N _ hN
  obtain ⟨_, _, _⟩ := hP
  have : IsClosed (N : Set P) := hN
  have : NonarchimedeanGroup (P ⧸ N) :=
    { is_nonarchimedean := by
        intro U hU
        have hU' : ((↑) : P → P ⧸ N) ⁻¹' U ∈ nhds (1 : P) :=
          (QuotientGroup.continuous_mk (N := N)).continuousAt.preimage_mem_nhds
            (by simpa using hU)
        obtain ⟨W, hWU, hWo, hW1⟩ := mem_nhds_iff.mp hU'
        obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWo hW1
        refine ⟨⟨M.toSubgroup.map (QuotientGroup.mk' N), ?_⟩, ?_⟩
        · have := QuotientGroup.isOpenMap_coe (N := N) _ M.isOpen'
          exact this
        · rintro _ ⟨m, hm, rfl⟩
          exact hWU (hM hm) }
  infer_instance

end P1
end PadicSections.GrothendieckTeichmullerTheory
