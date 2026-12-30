import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1

theorem p1_red (he : ProfiniteExtensionStatement) (hc : ProfiniteClosureFacts) (ho : FiniteIndexOpenSubgroups) (hi : CompletionInjectivityTest) : LeftExactnessTest := by
  intro K G _ _ f hmk
  show Function.Injective (Hat.lift (Hat.of.comp f))
  refine (hi K (Hat G) (Hat.of.comp f)).2 ?_
  intro H hHn hHf
  obtain ⟨M, hMf, hMH⟩ := hmk H hHn hHf
  have hM0f : M.normalCore.FiniteIndex := inferInstance
  obtain ⟨hop, hcom, -, hnor⟩ := (ho G).1 M.normalCore hM0f
  have hN : (cl (Hat.of '' (M.normalCore : Set G))).Normal := hnor inferInstance
  let N : OpenNormalSubgroup (Hat G) :=
    { toSubgroup := cl (Hat.of '' (M.normalCore : Set G))
      isOpen' := hop
      isNormal' := hN }
  refine ⟨N, ?_⟩
  intro k hk
  apply hMH
  have hk' : f k ∈ (cl (Hat.of '' (M.normalCore : Set G))).comap Hat.of := hk
  rw [hcom] at hk'
  exact M.normalCore_le hk'

end P1
end PadicSections.GrothendieckTeichmullerTheory
