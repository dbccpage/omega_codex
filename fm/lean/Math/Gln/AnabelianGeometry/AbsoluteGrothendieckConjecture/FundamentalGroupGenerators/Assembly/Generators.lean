import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.IntermediateStatements

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorsAssembly
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial

theorem as_gen (hA : GeneratedByInertiaElements ℂ) (hSt : St_Cut) (hD : Desc_Cut) (hF : Fin_Cut) (hR : Rec_Cut) (hL : Lim_Cut) :
    PuncturedCurveGeneratorBound := by
  intro k _ _ _ M _ A hfd _ htw Ω _ _ _ F _ _ _ _ _ _ π S hk hS hπ hsur hker
  obtain ⟨P, hP⟩ := hS
  obtain ⟨A', h1, h2, hg, hinf⟩ := hR k M P
  refine hL F _ fun Q _ _ φ hφ hφs => ?_
  have hlc : IsLocallyConstant (φ.comp π) := hφ.comp_continuous hπ
  have hs : Function.Surjective (φ.comp π) := hφs.comp hsur
  have hin : ∀ (V : Place k M) (O : ValuationSubring Ω) (δ : Ω ≃ₐ[M] Ω), V ∉ S → CurveSurfaceGroup.Ine V O δ →
      (φ.comp π) δ = 1 := by
    intro V O δ hV hδ
    have : π δ = 1 := hker δ fun N _ _ hN => hN V O δ hV hδ
    simp [this]
  rw [← hg]
  obtain ⟨L, i1, i2, i3, i4, i5, i6, i7, i8, i9, ψ, hψ, hψ1⟩ :=
    @hD k _ _ _ M _ A' h1 _ h2 Ω _ _ _ Q _ _ (φ.comp π) S hlc hs hin
  exact @hF k _ _ _ M _ A' h1 _ h2 L i1 i2 i3 i4 i5 i6 i7 i8 i9 Q _ ψ S (hSt hA k hk) ⟨P, hP⟩
    (fun V hV => by rw [hinf V hV]; exact hP) hψ hψ1

theorem analyticGenerators_of_generatedByInertiaElements (hA : GeneratedByInertiaElements ℂ) : AnalyticStatement := by
  classical
  intro L _ _ _ _ _ _ m a _ hun
  obtain ⟨D, g, hD, hg, hcl⟩ := hA L (Finset.univ.image a)
  refine ⟨fun i => g (a i), fun i => hg _ (hD (Finset.mem_image_of_mem a (Finset.mem_univ i))), ?_⟩
  rw [eq_top_iff, ← hcl, Subgroup.closure_le]
  rintro _ ⟨d, hd, rfl⟩
  by_cases h : ∃ i : Fin m, a i = d
  · obtain ⟨i, rfl⟩ := h
    exact Subgroup.subset_closure ⟨i, rfl⟩
  · obtain ⟨V, h1, h2⟩ := hg d hd
    rw [hun d V (g d) (fun i hi => h ⟨i, hi⟩) h1 h2]
    exact one_mem _

end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorsAssembly
