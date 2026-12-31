import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalPeriods.Invariance
import Gln.ArtinConjecture.GaloisFields.Statements.Periods.LocalReplacement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeriodInvariance.Main
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.FixedPointIsomorphism
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.PeriodInvarianceAtPlace
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.Lo ArtinGaloisProofs.LocalPeriodInvariance

theorem period_invariance_of_inertWhittakerModelsAgree (hP2 : Per2Y) (hG : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvariancePremises.GlobalPeriodNonvanishing) (hR : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceNonzeroVectors.RepLoc2) (hT : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvariancePremises.TrLoc)
    (hL : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvariancePremises.InertWhittakerModelsAgree) : ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.PerInvV := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.PerInvV
  intro _ _ _ _ _ _ _ hy
  have hPH := ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.xPerH_holds (ArtinGalois.AutomorphicHeckeAnalysis.Wl.xFix_holds hy.2.2.2.1) hy.2.1
  have hP2' := hP2 hy
  have hG' := hG hy
  obtain ⟨_, _, _, hConj, _, hSysCen, _, _, _, _, _, hIn, hSubgroupTreeOfCharts, _⟩ := hy
  have hPH' := hPH hIn hSubgroupTreeOfCharts hSysCen hConj
  intro k _ _ k' L K _ _ hS T gc hB g n O hn
  refine ⟨0, fun κ _ Tw hN S hSY v hv h i τ π hM φ σ hMF hLoc => ?_⟩
  have hvE : v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S := (Finset.mem_sdiff.mp hv).1
  obtain ⟨d, hd, hφ⟩ := hG' k k' L K hS T gc hB g n O hn κ Tw hN S hSY
  obtain ⟨φ0, Wi, Wf, hIn0, hGE0, hFac0, hIM0, hper0⟩ := hφ i τ π hM
  obtain ⟨c, hc⟩ := hP2' k k' L K hS T gc hB g n O hn κ Tw hN S hSY d hd
  have hPHS := hPH' k k' L K hS T gc hB g n O hn κ Tw hN S hSY d hd i τ
  intro W hW a
  have hφ0 : φ0 ≠ 0 := by
    rintro rfl
    exact hper0 (by simp [globalPeriod])
  have hWall : ∀ (φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ' : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ' →
      ArtinGalois.Aut.Loc (g.Qi v h).w φ' σ' → W ∈ σ'.Wh (g.Qi v h).Dx.ψ := fun φ' σ' hm hl => by
    rw [hL k g n τ v h φ φ' σ σ' hMF hLoc hm hl]; exact hW
  have hWall2 : ∀ (φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ' : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ' →
      ArtinGalois.Aut.Loc (g.Qi v h).w φ' σ' → (g.Qi v h).tr (Matrix.GeneralLinearGroup.map (g.Qi v h).e.f a) W ∈ σ'.Wh (g.Qi v h).Dx.ψ :=
    fun φ' σ' hm hl => whittakerModel_right_translate_mem (g.Qi v h) σ' _ _ W (hWall φ' σ' hm hl)
  obtain ⟨φ1, hIn1, hGE1, hFac1⟩ := hR k g n (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ φ0 Wi Wf v h φ σ W hvE hIn0 hGE0 hFac0 hIM0 hφ0 hMF hLoc hW
  obtain ⟨y, hyG, hIn2, hFac2⟩ := hT k g n (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ φ1 Wi (Function.update Wf (g.Qi v h).w W) v h a hIn1 hGE1 hFac1
  rw [Function.update_self, Function.update_idem] at hFac2
  have hTr0 : TrK τ φ0 := ⟨φ0, 1, hIn0, hGE0.1, by funext x; simp⟩
  have hTr1 : TrK τ φ1 := ⟨φ1, 1, hIn1, hGE1.1, by funext x; simp⟩
  have hTr2 : TrK τ (rt φ1 y) := ⟨φ1, y, hIn1, hGE1.1, rfl⟩
  have e0 := hc i τ π φ0 Wi Wf hM hIn0 hTr0 hFac0 hIM0.1
  have e1 := hc i τ π φ1 Wi (Function.update Wf (g.Qi v h).w W) hM hIn1 hTr1 hFac1
    (inModel_update g τ (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) v h hvE Wf W hWall hIM0.1)
  have e2 := hc i τ π (rt φ1 y) Wi (Function.update Wf (g.Qi v h).w ((g.Qi v h).tr (Matrix.GeneralLinearGroup.map (g.Qi v h).e.f a) W)) hM hIn2
    hTr2 hFac2 (inModel_update g τ (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) v h hvE Wf _ hWall2 hIM0.1)
  have hph := hPHS φ1 hIn1 hGE1 y hyG 1
  have hrt1 : rt φ1 1 = φ1 := by funext x; simp [rt]
  rw [mul_one, hrt1] at hph
  have hprod : ∀ X : (g.Qi v h).x.G (2 * n + 1) → ℂ, ∏ x ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locPer g x (Function.update Wf (g.Qi v h).w X) =
      (g.Qi v h).per X * ∏ x ∈ (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S).erase v, locPer g x Wf := by
    intro X
    rw [← Finset.mul_prod_erase (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) _ hvE, localPeriod_update_self g v h Wf X]
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    exact localPeriod_update_of_ne g v h Wf X x (Finset.ne_of_mem_erase hx)
  rw [hprod] at e1 e2
  rw [← Finset.mul_prod_erase (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) _ hvE] at e0
  rw [e0] at hper0
  have hK : c Wi * PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0 ≠ 0 := left_ne_zero_of_mul hper0
  have hP : ∏ x ∈ (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S).erase v, locPer g x Wf ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hper0)
  rw [hph, e1] at e2
  have := mul_left_cancel₀ hK e2
  exact (mul_right_cancel₀ hP this).symm
end ArtinGaloisProofs.PeriodInvarianceAtPlace
