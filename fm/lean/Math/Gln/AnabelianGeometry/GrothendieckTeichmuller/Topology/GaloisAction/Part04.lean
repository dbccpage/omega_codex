import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part07

namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem pC2 : C2 := by
  intro X Y Z _ _ _ p h hp q hq
  have e : (q : {w : Z × Y // h w.1 = p w.2} → Z) = fun w => w.1.1 := funext hq
  refine ⟨?_, fun hh => ?_⟩
  · refine ⟨?_, fun z => ?_⟩
    · rw [e]; exact isCoveringMap_pullback_fst p h hp.1
    · rw [e]; exact finite_fibre_pullback_fst p h hp.2 z
  · have e2 : ((h.comp q : C({w : Z × Y // h w.1 = p w.2}, X)) :
        {w : Z × Y // h w.1 = p w.2} → X) = fun w => h w.1.1 := by
      funext w; simp [hq]
    refine ⟨?_, fun x => ?_⟩
    · rw [e2]; exact isCoveringMap_fibreProduct_to_base p h hp.1 hh.1
    · rw [e2]; exact finite_fibre_fibreProduct_to_base p h hp.2 hh.2 x

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
