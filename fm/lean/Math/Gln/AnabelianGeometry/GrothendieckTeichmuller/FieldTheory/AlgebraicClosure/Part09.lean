import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem invarianceBaseLemma_holds : invarianceBaseLemma := by
  intro hINV hAV hAC1 hAC2 hAC3 j J L S x π _hJ hL hπ hy a ha
  obtain ⟨hAS, hx, hact⟩ := hπ
  have hpar : Par tt := hAV.1
  obtain ⟨c, hc⟩ := hAC1 j J L tt S x ⟨L tt, hy⟩ hAS.1 _hJ hL hpar hx rfl
  have h1 : Act (fun w => J (a.1 w)) (fun w => L (a.1 w)) x ⟨L tt, hy⟩ c :=
    (hINV J L S x ⟨L tt, hy⟩ c hc).1 a.1
  have h2 : Act (fun w => J (a.1 w)) L x ⟨L tt, hy⟩ c :=
    (hINV _ _ S x ⟨L tt, hy⟩ c h1).2 L (fun w hw => (ha w hw).symm)
  have h3 : Act J L x ⟨L tt, hy⟩ (c * π a) := hAC3 _ _ _ S x x _ (π a) c (hact a) h2
  have h4 : c * π a = c := hAC2 J L tt S x ⟨L tt, hy⟩ _ _ hAS hpar hx h3 hc
  exact mul_eq_left.mp h4

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
