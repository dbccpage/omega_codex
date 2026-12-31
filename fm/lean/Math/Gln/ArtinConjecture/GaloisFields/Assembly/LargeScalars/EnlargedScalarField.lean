import Gln.ArtinConjecture.GaloisFields.Assembly.LargeScalars.IntermediateFields
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.LargeScalarFieldGivenDescent.existsLargeScalarFieldOfDescent_holds : ArtinGalois.LargeScalarFieldGivenDescent.ExistsLargeScalarFieldOfDescent := by
  unfold ArtinGalois.LargeScalarFieldGivenDescent.ExistsLargeScalarFieldOfDescent
  intro hF hD B d1 d2 d3 d4 d5 d6 d7 d8 d9 _
  obtain ⟨Eψ, fψ, hψ⟩ := ArtinGaloisProofs.LargeCoefficientField.psi_fin (p := B.p) d7.frakKCompositumM d8.ψ d8.hψ.1
  obtain ⟨E', fE', hE'⟩ := ArtinGaloisProofs.LocalCharacterNearOne.roots_fin Eψ
    (m := 2 * B.p.factorial * (DworkFamily.St.Gal d9.K).index) (by
      have := ArtinGaloisProofs.LargeCoefficientField.fd_K d9
      have e1 : (DworkFamily.St.Gal d9.K).index = Module.finrank ℚ d9.K :=
        (IntermediateField.finrank_eq_fixingSubgroup_index (E' := DworkFamily.St.Qb) d9.K).symm
      rw [e1]
      exact Nat.mul_pos (Nat.mul_pos two_pos (Nat.factorial_pos _)) Module.finrank_pos)
  refine ⟨E', fE', ?_⟩
  intro Δ h1 h2 h3 h4 h5 h6 h7 h8 h9 c hc
  rcases Δ with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, bs, tc⟩
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
  subst h1
  obtain rfl := eq_of_heq h2
  obtain rfl := eq_of_heq h3
  obtain rfl := eq_of_heq h4
  obtain rfl := eq_of_heq h5
  obtain rfl := eq_of_heq h6
  obtain rfl := eq_of_heq h7
  obtain rfl := eq_of_heq h8
  obtain rfl := eq_of_heq h9
  intro Gr hGrF K0 _ _ hSol
  exact ArtinGaloisProofs.LocalCharacterNearOne.main_at hF hD Gr hGrF K0 hSol Eψ hψ E' hE' hc
