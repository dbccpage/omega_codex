import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShapiroLemma.Evaluation
set_option autoImplicit false
noncomputable section
open CategoryTheory groupCohomology
open ArtinGalois.Fam ArtinGaloisProofs.ShapiroLemma

theorem ArtinGalois.Fam.naturalShapiro_holds : ArtinGalois.Fam.NaturalShapiro := by
  unfold ArtinGalois.Fam.NaturalShapiro
  intro B D U r g hcov hdis
  refine ⟨fun R M _ _ _ ρ => ArtinGaloisProofs.ShapiroLemma.aT g hcov hdis R M ρ, fun R M _ _ _ ρ => ArtinGaloisProofs.ShapiroLemma.bT g R M ρ, ?_, ?_⟩
  · intro R M _ _ _ ρ
    exact ⟨⟨Homotopy.ofEq (stabilizerSection_comp_restriction_eq_id g hcov hdis R M ρ)⟩,
      ⟨HomotopyCategory.homotopyOfEq _ _ (by rw [ArtinGaloisProofs.ShapiroLemma.quotient_map_bT_comp_aT_eq_id, CategoryTheory.Functor.map_id])⟩⟩
  · intro A R MA MR _ _ _ _ _ _ ρA ρR φ β _ heq
    refine ⟨?_, ?_⟩
    · intro q x x' hx σ y
      obtain ⟨j, γ, u, hu, rfl⟩ := hcov y
      rw [show iK D γ * g j * u = iK D γ * g j * ((⟨u, hu⟩ : U) : FiniteAdelicGL₁₁ D) from rfl, a_eval, a_eval, heq]
      simp only [toH, stabRep]
      congr 1
      exact (congrArg (ρR (stabMap D U (g j) (sec (arithmeticStabiliser D U (g j)) (γ⁻¹ * Fin.partialProd σ 0)))) (hx j _)).trans
        (heq _ _).symm
    · intro q y y' hy i σ
      rw [ArtinGaloisProofs.ShapiroLemma.b_eval, ArtinGaloisProofs.ShapiroLemma.b_eval]
      exact hy _ _
