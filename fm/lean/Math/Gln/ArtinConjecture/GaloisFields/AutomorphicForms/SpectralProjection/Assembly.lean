import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralProjection.HeckeWordRelation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralProjection.OpenStabiliser
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.NormalizedMassChain
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralProjection.HeckeEigenfunctions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralProjection.SatakeSeparation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralProjection.ThetaSpherical
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralProjection.ThetaKFinite
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralProjection
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces
  ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.Sp

theorem spectral_projection_holds : ArtinGalois.AutomorphicHeckeAnalysis.Mz.XProjY := by
  intro hC hCu hFin hM hT hH
  have hH' := hH
  obtain ⟨-, -, -, -, -, -, -, -, hMS, -, hNP, hIn, hSubgroupTreeOfCharts, hSat, -, -, -, hFC, -⟩ := hH'
  intro k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ1, h1⟩ := core hC hCu hFin hM hMS hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn
  obtain ⟨κ2, h2⟩ := theta_kFinite hC hH k k' L K hS T gc hB g n O hn
  obtain ⟨κ3, h3⟩ := hCu hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn
  refine ⟨max κ1 (max κ2 κ3), fun κ hκ Tw hN S hW i => ?_⟩
  have hκ1 : κ1 ≤ κ := le_trans (le_max_left _ _) hκ
  have hκ2 : κ2 ≤ κ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hκ
  have hκ3 : κ3 ≤ κ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hκ
  obtain ⟨t, ht1, ht2, ht3⟩ := S.hk
  have hTk : TOk S t := ⟨ht1, ht2, fun i => (ht3 i).1⟩
  have hR : HeckeWordRelation S t := fun i μ hμ => (ht3 i).2 μ hμ
  obtain ⟨J, φ, a, gj, hdec, hgj, hsum, hWc⟩ := h1 κ hκ1 Tw hN S t hTk hR i
  let _ : Fintype (Mem Tw i) := Fintype.ofFinite _
  choose f hfm hf0 hfs hfsat using fun τ : Mem Tw i => mem_form hN τ
  have hInd : IndepP fun τ => ArtinGalois.Aut.SatakeSpan (f τ) := by
    intro v hv hs τ
    refine indep_of (fun τ τ' h => memDiff_of hSubgroupTreeOfCharts hNP τ τ' h) v (fun τ => ⟨f τ, hfm τ, hv τ⟩) (fun x => ?_) τ
    rw [finsum_eq_sum_of_fintype]
    have := congrFun hs x
    simpa [Finset.sum_apply] using this
  have hcomp : ∀ τ, comp t φ gj τ ∈ ArtinGalois.Aut.SatakeSpan (f τ) := by
    intro τ
    have e : comp t φ gj τ = ∑ j ∈ Finset.univ.filter (fun j => gj j = τ), fun y => φ j (y * t) := by
      funext y
      simp only [comp, fib, Finset.sum_apply]
    rw [e]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' : gj j = τ := (Finset.mem_filter.1 hj).2
    refine rightTranslate_mem_formSpace hT (hfs τ) ?_ t
    refine mem_formSpace_of_member_satake τ (hf0 τ) (hfs τ) (hfsat τ) (hdec.2.1 j) fun w hw => ?_
    have e2 : τ.1 ⟨w, hw⟩ = a j w := by
      rw [← hj', hgj j]
    rw [e2]
    exact hdec.2.2.1 j w hw
  have hsum' : ∀ x, g.θ (S.Φ i 0) x = ∑ τ, comp t φ gj τ x := fun x => by
    rw [hsum x, finsum_eq_sum_of_fintype]
  have hθF : ∀ y, g.θ (S.Φ i 0) y = ∑ j, φ j (y * t) := fun y => by
    have e : g.θ (S.Φ i 0) (y * t * t⁻¹) = ∑ j, φ j (y * t) := hdec.1 (y * t)
    rw [mul_inv_cancel_right] at e
    exact e
  have hop : ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, ∀ w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)),
      ∃ U : Subgroup (GL (Fin (2 * n + 1)) (w.adicCompletion k)),
        IsOpen (U : Set (GL (Fin (2 * n + 1)) (w.adicCompletion k))) ∧
          ∀ x ∈ U, ∀ y, g.θ (S.Φ i 0) (y * RamanujanSelberg.finitePlaceEmbedding w x) = g.θ (S.Φ i 0) y := by
    intro v hv w hw
    by_cases hwS : w ∈ Tw.S
    · exact open_in (g.θ (S.Φ i 0)) t w (ht1 w hwS) ((h3 κ hκ3 Tw hN S t hTk i).2.2.1 w hwS)
    · exact open_out (g.θ (S.Φ i 0)) t w φ (fun j => (hdec.2.2.1 j w hwS).2.1) hθF
  have hKO := theta_rightInvariant_maximalCompact hH k k' L K hS T gc hB g n O hn κ Tw hN S hW i
  refine ⟨fun τ => comp t φ gj τ, fun τ => ⟨⟨f τ, hfm τ, hcomp τ⟩,
    component_invariant_of_open_stabiliser hT f (fun τ => comp t φ gj τ) hfs hcomp hInd _ hsum' (h2 κ hκ2 Tw hN S i) hKO hop τ⟩, hsum, hWc⟩

end ArtinGaloisProofs.HeckeSpectralProjection
