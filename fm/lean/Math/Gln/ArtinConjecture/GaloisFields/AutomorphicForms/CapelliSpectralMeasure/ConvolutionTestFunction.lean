import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.Subspace
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

theorem ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.convolutionIsTestFunction_holds : ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.ConvolutionIsTestFunction := by
  intro k _ _ r Z hr Sg α β₁ β₂ c hα hβ₁ hβ₂
  have cα := ArtinGaloisProofs.CapelliSmoothing.continuous_of_Smo hα.1
  have sα : HasCompactSupport α := hα.2.2.1
  have cinv : ∀ β : RamanujanSelberg.G k r → ℂ, ArtinGalois.AdelicMeasuresSpectralDensities.IsAdelicTestFunction₂ Sg β →
      Continuous (fun g => star (β g⁻¹)) ∧ HasCompactSupport (fun g => star (β g⁻¹)) := by
    intro β hβ
    refine ⟨continuous_star.comp (ArtinGaloisProofs.CapelliSmoothing.continuous_of_Smo hβ.2.1), ?_⟩
    have hs : HasCompactSupport (fun g => β g⁻¹) := hβ.2.2.1.comp_homeomorph (Homeomorph.inv (RamanujanSelberg.G k r))
    exact hs.comp_left (star_zero _)
  obtain ⟨c1, s1⟩ := cinv β₁ hβ₁
  obtain ⟨c2, s2⟩ := cinv β₂ hβ₂
  have cγ : Continuous fun g => star (β₁ g⁻¹) + c * star (β₂ g⁻¹) := c1.add (continuous_const.mul c2)
  have sγ : HasCompactSupport fun g => star (β₁ g⁻¹) + c * star (β₂ g⁻¹) := s1.add s2.mul_left
  have cα' : Continuous fun g => α g⁻¹ := ArtinGaloisProofs.CapelliSmoothing.continuous_of_Smo hα.2.1
  have sα' : HasCompactSupport fun g => α g⁻¹ := sα.comp_homeomorph (Homeomorph.inv (RamanujanSelberg.G k r))
  have smγ' : ArtinGalois.AdelicMeasuresSpectralDensities.IsSmoothAtInfinity₃ fun g => star (β₁ g) + c * star (β₂ g) :=
    ArtinGaloisProofs.CapelliSmoothing.smooth_add_const_mul₃ _ _ (ArtinGaloisProofs.CapelliSmoothing.smo_star_of_smo β₁ hβ₁.1) (ArtinGaloisProofs.CapelliSmoothing.smo_star_of_smo β₂ hβ₂.1) c
  have hinv : (fun g => ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.conv Z (fun g => star (β₁ g⁻¹) + c * star (β₂ g⁻¹)) α g⁻¹) =
      ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.conv Z (fun g => α g⁻¹) (fun g => star (β₁ g) + c * star (β₂ g)) := by
    funext h
    rw [ArtinGaloisProofs.CapelliSmoothing.conv_inv]
    simp only [inv_inv]
  obtain ⟨Lα, hLα, lα, -⟩ := hα.2.2.2.1
  obtain ⟨L₁, hL₁, l₁, -⟩ := hβ₁.2.2.2.1
  obtain ⟨L₂, hL₂, l₂, -⟩ := hβ₂.2.2.2.1
  have lα' : ArtinGalois.AdelicMeasuresSpectralDensities.Lev (Lα * L₁ * L₂) α :=
    ArtinGaloisProofs.CapelliSmoothing.lev_mono hL₂ α (ArtinGaloisProofs.CapelliSmoothing.lev_mono hL₁ α lα)
  have l₁' : ArtinGalois.AdelicMeasuresSpectralDensities.Lev (Lα * L₁ * L₂) β₁ := by
    rw [show Lα * L₁ * L₂ = L₁ * (Lα * L₂) by ring]; exact ArtinGaloisProofs.CapelliSmoothing.lev_mono (by positivity) β₁ l₁
  have l₂' : ArtinGalois.AdelicMeasuresSpectralDensities.Lev (Lα * L₁ * L₂) β₂ := by
    rw [show Lα * L₁ * L₂ = L₂ * (Lα * L₁) by ring]; exact ArtinGaloisProofs.CapelliSmoothing.lev_mono (by positivity) β₂ l₂
  refine ⟨ArtinGaloisProofs.CapelliSmoothing.smo_conv_of_hasCompactSupport Z _ α cγ sγ hα.1, ?_, ?_, ⟨Lα * L₁ * L₂, by positivity, ?_, ?_⟩, ?_⟩
  · rw [hinv]; exact ArtinGaloisProofs.CapelliSmoothing.smo_conv_of_hasCompactSupport Z _ _ cα' sα' smγ'
  · refine HasCompactSupport.intro' (sγ.mul sα) (IsClosed.mul_left_of_isCompact (isClosed_tsupport _) sγ)
      fun h hh => ?_
    unfold ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.conv
    have : (fun y => (star (β₁ y⁻¹) + c * star (β₂ y⁻¹)) * α (y⁻¹ * h)) = fun _ => 0 := by
      funext y
      by_contra hne
      apply hh
      exact ⟨y, subset_tsupport _ (left_ne_zero_of_mul hne), y⁻¹ * h, subset_tsupport _ (right_ne_zero_of_mul hne),
        by simp only [mul_inv_cancel_left]⟩
    rw [this, integral_zero]
  · intro u hu hv g
    unfold ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.conv
    congr 1; funext y
    rw [← mul_assoc, lα' u hu hv]
  · rw [hinv]
    intro u hu hv g
    unfold ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.conv
    congr 1; funext y
    simp only [← mul_assoc, l₁' u hu hv, l₂' u hu hv]
  · intro v hv
    refine ⟨fun g hg => ?_, fun x hx g => ?_⟩
    · obtain ⟨y, hy⟩ : ∃ y, (star (β₁ y⁻¹) + c * star (β₂ y⁻¹)) * α (y⁻¹ * g) ≠ 0 := by
        by_contra hall
        push_neg at hall
        apply hg
        unfold ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.conv
        exact integral_eq_zero_of_ae (ae_of_all _ hall)
      have h1 := left_ne_zero_of_mul hy
      have h2 := right_ne_zero_of_mul hy
      have hy' : cpt v y⁻¹ ∈ RamanujanSelberg.KO v r := by
        by_cases hb : β₁ y⁻¹ = 0
        · have hb2 : β₂ y⁻¹ ≠ 0 := by
            intro hb2; apply h1; simp [hb, hb2]
          exact (hβ₂.2.2.2.2 v hv).1 _ hb2
        · exact (hβ₁.2.2.2.2 v hv).1 _ hb
      have hyg := (hα.2.2.2.2 v hv).1 _ h2
      rw [map_inv, inv_mem_iff] at hy'
      have e : cpt v g = cpt v y * cpt v (y⁻¹ * g) := by
        rw [← map_mul, mul_inv_cancel_left]
      rw [e]
      exact mul_mem hy' hyg
    · unfold ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.conv
      congr 1; funext y
      rw [← mul_assoc, (hα.2.2.2.2 v hv).2 x hx]
