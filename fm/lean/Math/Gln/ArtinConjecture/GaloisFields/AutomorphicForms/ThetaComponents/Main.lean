import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaComponents.Reduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaComponents.DecompositionUniqueness
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness

theorem ArtinGaloisProofs.SpectralFamilyMembership.conjSelfDual_of_period (hPer : ArtinGalois.AutomorphicHeckeAnalysis.Cd.ThetaComponentTranslatePeriod) (hPC : ArtinGalois.AutomorphicHeckeAnalysis.Cd.FlickerConjugateSelfDualOfPeriod) : ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness.ComponentsConjugateSelfDualOfInputs := by
  intro hSC hCS hCI hU hT hBd hCc hIn hTr hSat hFC k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ1, e1⟩ := ArtinGaloisProofs.SpectralFamilyMembership.decomposition_uniqueness_holds hIn hTr hSat hFC k k' L K hS T gc hB g n O hn
  obtain ⟨κ2, e2⟩ := hPer hIn hTr hSat hFC k k' L K hS T gc hB g n O hn
  refine ⟨max κ1 κ2, fun κ hκ Tw hN S t ht i J φ a hE j hj => ?_⟩
  have c1 := e1 κ (le_trans (le_max_left _ _) hκ) Tw hN S t ht i J φ a hE j
  obtain ⟨y, hy⟩ := e2 κ (le_trans (le_max_right _ _) hκ) Tw hN S t ht i J φ a hE j
  have hsph : ArtinGalois.Aut.Sph (φ j) := by
    refine Filter.eventually_cofinite.2 ((Tw.S.finite_toSet).subset fun v hv => ?_)
    by_contra h
    exact hv ⟨_, hE.2.2.1 j v h⟩
  have heig : ∀ᶠ v in Filter.cofinite, ∃ b, RamanujanSelberg.Sat v (φ j) b := by
    refine Filter.eventually_cofinite.2 ((Tw.S.finite_toSet).subset fun v hv => ?_)
    by_contra h
    exact hv ⟨_, hE.2.2.1 j v h⟩
  exact hPC hTr hSat k g.c g.hc (form (2 * n + 1) (Nat.succ_pos _) (φ j) hj) hsph heig c1 ⟨y, hy⟩

theorem ArtinGalois.AutomorphicHeckeAnalysis.Cd.j_holds : ArtinGalois.AutomorphicHeckeAnalysis.Cd.J := by
  intro hPer hPC
  exact ⟨ArtinGaloisProofs.SpectralFamilyMembership.theta_components_reduction_holds, ArtinGaloisProofs.SpectralFamilyMembership.conjSelfDual_of_period hPer hPC⟩
