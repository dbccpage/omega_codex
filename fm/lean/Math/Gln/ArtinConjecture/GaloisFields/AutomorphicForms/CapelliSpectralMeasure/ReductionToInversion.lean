import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.InversionSmoothness
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part17
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements ArtinGaloisProofs.CapelliSmoothing

theorem ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.tDL_of : ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.TestDerivativesSmoothAfterInv → ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.TDL := by
  intro hinv k _ _ r Z hr Sg α s hα
  have hs : ∀ q ∈ s, q.2.length ≤ (s.map fun q => q.2.length).sum := fun q hq =>
    List.le_sum_of_mem (List.mem_map_of_mem hq)
  have hev : (fun g => (s.map fun q => q.1 * der q.2 α g).sum) = ev s α := rfl
  obtain ⟨L, hL, lα, lα'⟩ := hα.2.2.2.1
  refine ⟨?_, hinv k r Z hr Sg α s hα, ?_, ⟨L, hL, ?_, ?_⟩, ?_⟩
  · rw [hev]
    intro l
    rw [der_ev l.length _ α s hs (Cr_of_Smo hα.1) l le_rfl]
    exact ⟨ev_cont _ α (fun q _ => (hα.1 _).1), fun a g => (ev_lie a _ α g (fun q _ => (hα.1 q.2).2 a g)).1⟩
  · refine HasCompactSupport.intro' hα.2.2.1 (isClosed_tsupport α) fun x hx => ?_
    have hz : ∀ q ∈ s, q.1 * der q.2 α x = 0 := fun q _ => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_der α q.2 h)), mul_zero]
    show (s.map fun q => q.1 * der q.2 α x).sum = 0
    rw [List.map_congr_left hz]; simp
  · rw [hev]; exact lev_ev L α lα s
  · intro u hu hv g
    have hv' : ∀ y, α (u⁻¹ * y) = α y := fun y => by
      have := lα' u hu hv y⁻¹
      simpa [_root_.mul_inv_rev, inv_inv] using this
    show (s.map fun q => q.1 * der q.2 α (g * u)⁻¹).sum = (s.map fun q => q.1 * der q.2 α g⁻¹).sum
    congr 1
    apply List.map_congr_left
    intro q _
    rw [_root_.mul_inv_rev, der_left_invariant α u⁻¹ hv' q.2 g⁻¹]
  · intro v hv
    refine ⟨fun g hg => ?_, fun x hx g => ?_⟩
    · obtain ⟨q, hq, hq0⟩ : ∃ q ∈ s, der q.2 α g ≠ 0 := by
        by_contra hall
        push_neg at hall
        apply hg
        show (s.map fun q => q.1 * der q.2 α g).sum = 0
        rw [List.map_congr_left (fun q hq => by rw [hall q hq, mul_zero])]; simp
      exact der_unit α v (hα.2.2.2.2 v hv).1 q.2 g hq0
    · show (s.map fun q => q.1 * der q.2 α (g * RamanujanSelberg.finitePlaceEmbedding v x)).sum = (s.map fun q => q.1 * der q.2 α g).sum
      congr 1
      apply List.map_congr_left
      intro q _
      rw [derivativeWord_right_invariant α (RamanujanSelberg.finitePlaceEmbedding v x) (ArtinGaloisProofs.EigenfunctionModule₂.jFin_fst v x) ((hα.2.2.2.2 v hv).2 x hx) q.2 g]

theorem ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.centreClaim_of_testDerivativesSmoothAfterInv : ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.TestDerivativesSmoothAfterInv → ArtinGalois.ConditionalImplications.SpectralComparisonOfApproxIdentity := fun h hBr hAG =>
  ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.thirdSpectralMeasureComparison_of_inputs ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.inHLin_holds (ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.tDL_of h) ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.convolutionIsTestFunction_holds hBr hAG
