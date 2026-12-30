import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem galoisFifthImplication_holds : galoisTopologyStatement7 := by
  intro hR1 X X' _ _ τ t O O' h hC hτ ht x y g hg
  refine ⟨?_, ?_⟩
  · have := P.map h hg
    simpa [ht] using this
  · intro Y Y' _ _ p p' ψ hc r s _ _ hm
    obtain ⟨a, ha, rfl⟩ := hm
    have e1 := hR1 X' Y' O' p' hC.r hc.r
    have hψ : Continuous ψ := by
      rw [e1.continuous_iff]
      refine continuous_pi fun f => ?_
      obtain ⟨f0, hf0, hf⟩ := hc.tw.2 f.1 f.2
      have : (fun y : Y => ((fun (x : Y') (f : IntegralFunctions O' p') => f.1 x) ∘ ψ) y f) = fun y => τ (f0 y) := by
        funext y; exact hf y
      rw [this]
      exact hτ.comp f0.continuous
    let Ψ : C(Y, Y') := ⟨ψ, hψ⟩
    refine ⟨profinitePathMap Ψ a, P.map Ψ ha, ?_⟩
    have hcomp : p'.comp Ψ = h.comp p := by
      ext y; simp [Ψ, hc.projComm, ht]
    rw [← profinitePathMap_comp, ← profinitePathMap_comp, hcomp]

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
