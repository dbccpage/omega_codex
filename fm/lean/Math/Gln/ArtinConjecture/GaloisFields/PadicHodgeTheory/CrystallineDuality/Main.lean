import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineDuality.ConjugatePlace
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.ContinuityAtOne
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DeformationData.FieldConditions

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton
noncomputable section

theorem ArtinGaloisProofs.CompletedRingCrystallineJets.crysLink_holds : ArtinGaloisProofs.CompletedRingCrystallineJets.CrysLink := by
  unfold ArtinGaloisProofs.CompletedRingCrystallineJets.CrysLink
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q _hQ _auxDataAdmissible ρ hρ P hP hp A _ _ _ f hf
  rw [← hAt.F]
  have : FiniteDimensional ℚ S.F := hAt.F ▸ ArtinGaloisProofs.B3setup.fd_F d9
  obtain ⟨dq, -, hdq⟩ := S.mod.ok.im
  have hom : ∀ a ∈ Gal S.F, ∀ b ∈ Gal S.F,
      (fun g => ρ fun _ => g) (a * b) = (fun g => ρ fun _ => g) a * th (chi S.δ a) ((fun g => ρ fun _ => g) b) := by
    intro a ha b hb
    have e := hρ.lim.hom _ (Filter.Eventually.of_forall fun _ => ha) _ (Filter.Eventually.of_forall fun _ => hb)
    rw [ArtinGaloisProofs.CrystallineDefinitionComparison.ultralimitChi_const] at e
    exact e
  obtain ⟨P₀, hP₀, g₀, hg₀, rfl⟩ := S.pl.cov P hP hp
  by_cases hgδ : g₀ S.δ = S.δ
  · exact ArtinGaloisProofs.CrystallineDefinitionComparison.crys_std S hρ.std hAt.crys f hf hP₀ (ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.mpr ⟨hg₀, hgδ⟩)
  · obtain ⟨c, hc, hcδ, -, -⟩ := ArtinGaloisProofs.SchurConjugationElimination.exists_cc S.mod.ok
    have hg₀' : g₀ S.δ = -S.δ := (ArtinGaloisProofs.LiftingIterationStep.sq_rat hdq g₀).resolve_left hgδ
    have hcδ' : c S.δ ≠ S.δ := fun h => hgδ (by rw [hg₀', ← hcδ, h])
    have hτ0 : c⁻¹ * g₀ ∈ Gal S.F₀ :=
      (Gal _).mul_mem ((Gal _).inv_mem (ArtinGaloisProofs.CrystallineDefinitionComparison.gal_anti S.le hc)) hg₀
    have hτ : c⁻¹ * g₀ ∈ Gal (kF S.δ S.F₀) := by
      refine ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.mpr ⟨hτ0, ?_⟩
      rw [AlgEquiv.mul_apply, hg₀', ← hcδ, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    have e : g₀ • P₀ = c • ((c⁻¹ * g₀) • P₀) := by rw [smul_smul, mul_inv_cancel_left]
    rw [e]
    exact ArtinGaloisProofs.CrystallineDefinitionComparison.crys_bar hom f
      (ArtinGaloisProofs.CrystallineDefinitionComparison.crys_std S hρ.std hAt.crys f hf hP₀ hτ) (ArtinGaloisProofs.LiftingIterationStep.fixes_generator_of_mem_loc_smul S hP₀ hτ0) hc hcδ'
