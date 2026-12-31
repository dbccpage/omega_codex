import Gln.ArtinConjecture.GaloisFields.Assembly.ZetaCocycle.Conclusion
theorem ArtinGalois.Z.pull_holds : ArtinGalois.Z.Pull := by
  intro K _ _ N X
  obtain ⟨h1, h2⟩ := ArtinGalois.ZA.pullS K N X
  refine ⟨h1, fun P φ a a' v' v hP hφ => ?_⟩
  obtain ⟨g, h⟩ := h2 P φ a a' v' v hP hφ
  exact ⟨g, fun x hx x' hx' => ⟨(h x hx x' hx').1, fun w => ((h x hx x' hx').2 w).tsum_eq⟩⟩
