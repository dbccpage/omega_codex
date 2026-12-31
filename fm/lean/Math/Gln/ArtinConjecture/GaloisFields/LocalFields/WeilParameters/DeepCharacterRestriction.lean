import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.DepthTransfer
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.UniformDepthTransfer.resCharDeepC3_holds : ArtinGalois.UniformDepthTransfer.ResCharDeepC3 := by
  unfold ArtinGalois.UniformDepthTransfer.ResCharDeepC3
  intro _ hE2 hD a ε r hL x z j n hp ho M
  obtain ⟨C, hC⟩ := hD a ε r hL x z j n hp ho
  refine ⟨M + C + 1, ?_⟩
  intro e he σ hσ U hU χs X hX b
  obtain ⟨y, jy, χ, ϖ, hdeg, hϖ, hϖ', hInd, hcl⟩ := hE2 a ε r hL x n e σ hp ho hσ
  obtain ⟨h1, h2⟩ := hC y jy χ ϖ e (r x n σ) hdeg hϖ hϖ' hInd hcl U hU χs X hX b
  obtain ⟨w, hw0, hw1⟩ := h1 (by omega)
  refine ⟨⟨w, hw0, hw1⟩, fun ψ hψ => ?_⟩
  have := h2 ψ hψ
  omega
