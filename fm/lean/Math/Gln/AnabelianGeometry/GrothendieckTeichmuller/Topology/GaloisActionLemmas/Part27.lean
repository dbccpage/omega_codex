import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem algebraPointsImplication3_holds : galoisTopologyStatement3 := by
  intro hR1 X Y X' Y' U V U' V' _ _ _ _ _ _ _ _ τ t u O O' Q Q' p p' ψ q q' φ h k hQ' hp hq hmor hk
  have he : Emb (IntegralFunctions Q' q' : Set C(V', ℂ)) := hR1 Y' V' Q' q' hQ' hq.r
  rw [he.isInducing.continuous_iff]
  apply continuous_pi
  intro f'
  show Continuous fun w => f'.1 (φ (k (ψ.symm w)))
  obtain ⟨f, hf, hff⟩ := hq.tw.2 f'.1 f'.2
  have hfk : f.comp k ∈ IntegralFunctions O p := by
    obtain ⟨n, c, hc, hc2⟩ := hf
    refine ⟨n, fun i => (c i).comp h, fun i => hmor _ (hc i), fun w => ?_⟩
    have e := hc2 (k w)
    rw [hk w] at e
    simpa using e
  obtain ⟨g', -, hgg⟩ := hp.tw.1 _ hfk
  have heq : (fun w => f'.1 (φ (k (ψ.symm w)))) = fun w => g' w := by
    funext w
    rw [hff]
    have e := hgg (ψ.symm w)
    rw [Equiv.apply_symm_apply] at e
    rw [e]
    rfl
  rw [heq]
  exact g'.continuous

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
