import Gln.ArtinConjecture.GaloisFields.Families.PointLifting.ClassicalPointLift
set_option autoImplicit false
noncomputable section

theorem ArtinGaloisProofs.LargeCoefficientRing.n_Lift_holds : ArtinGaloisProofs.LargeCoefficientRing.N_Lift := by
  unfold ArtinGaloisProofs.LargeCoefficientRing.N_Lift ArtinGaloisProofs.LargeCoefficientRing.Lift
  intro _ fi _ _ _ _ B Δ _ D₀ 𝓦 hW henl i' i h n _ _ _ k₀ k hk Y hYL hY Q hQ
  refine ⟨Q.comap (ArtinGaloisProofs.AnchorLifting.eT hW i' hk), ArtinGaloisProofs.AnchorLifting.isComponentThrough_comap hW fi henl h n Y hYL hY hk Q hQ, ?_⟩
  intro F hFd hFn _ χ₀ x₀ φ₀ hanc hval
  obtain ⟨hA, hAp, hQ0⟩ := hanc
  obtain ⟨χ', x', φ', hA', hAp', hQ', hv, hH⟩ :=
    ArtinGaloisProofs.AnchorLifting.exists_anchor_lift hW fi i' hk Q F hFd hFn χ₀ x₀ φ₀ hA hAp hQ0 hval
  exact ⟨χ', x', φ', ⟨hA', hAp', hQ'⟩, hv, fun w' _ hw j => hH w' hw j⟩
