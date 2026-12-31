import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.NormalizedMassChain
import Gln.ArtinConjecture.GaloisFields.TraceFormula.GeometricSide.CommonMeasure
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
noncomputable section
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places ArtinGaloisProofs.GeometricSideMeanSymmetry

namespace ArtinGaloisProofs.a12_geo3
section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k}

theorem sysX_of_sysY (S : Sys T Tw n gc g κ O) (h : ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S) : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystem S := by
  obtain ⟨hV, E, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨hV, E, h1, h2, h3, h4, h5, h6, fun i μ hμ => (h7 i μ hμ).imp fun D hD => hD.1⟩

theorem sysW_of_sysX (S : Sys T Tw n gc g κ O) (h : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystem S) : ArtinGalois.AutomorphicHeckeAnalysis.L9.SysW S := by
  obtain ⟨hV, E, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨hV, E, h1, h2, h3, h4, h5, h6, fun i μ hμ => ?_⟩
  obtain ⟨D, f, a, b, c, -, e⟩ := h7 i μ hμ
  exact ⟨D, f, a, b, c, e⟩
end
end ArtinGaloisProofs.a12_geo3

open ArtinGaloisProofs.a12_geo3 in
theorem ArtinGalois.AutomorphicHeckeAnalysis.L12.geometric_side_systems_holds : ArtinGalois.AutomorphicHeckeAnalysis.L12.GeometricSideOfMomentBounds₂ := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.GeometricSideOfMomentBounds₂ ArtinGalois.AutomorphicHeckeAnalysis.L12.NormalizedGeometricSide
  intro hpl h3 hb41 hCoef hGl hSys hSpec hOrb hLam hL4 hL7 hJetProductMassStatement h6 h6H hTFE
  intro k _ _ k' L K _ _ hS' T gc hB R
  obtain ⟨g⟩ := hGl k hB
  obtain ⟨η, hη, C, h4⟩ := hL4 k k' L K hS' T gc hB g R
  obtain ⟨n7, h7⟩ := hL7 k k' L K hS' T gc hB g R
  obtain ⟨n6, h6'⟩ := h6 k k' L K hS' T gc hB R
  obtain ⟨n6H, σ₁, h6H'⟩ := h6H k k' L K hS' T gc hB R
  obtain ⟨N3, hA3⟩ := a3_W0 h3 T ⟨R, 0, 0⟩
  obtain ⟨-, hst⟩ := hb41 k k' L K hS' T gc hB
  obtain ⟨Kb, hKb0, hball⟩ := pt_ball hpl hb41 T gc hB R
  refine ⟨η, hη, C, max (max (max n7 n6) (max n6H N3)) (R + 1), fun n hn => ?_⟩
  have hn7 : n7 ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hn
  have hn6 : n6 ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hn
  have hn6H : n6H ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hn
  have hN3 : N3 ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hn
  have hRn1 : R + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hRn : R ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  obtain ⟨Os, κs, hSysn⟩ := hSys k k' L K hS' T gc hB g n hn1
  obtain ⟨O₆, h6n⟩ := h6' n hn6
  obtain ⟨Oc, Cc, hcoef⟩ := hCoef k k' L K hS' T gc hB n
  obtain ⟨OL, ML, hlamn⟩ := hLam k k' L K hS' T gc hB g n Os hn1
  obtain ⟨O4, M4, h4n⟩ := h4 n Os hRn
  obtain ⟨M7, h7n⟩ := h7 n hn7 Os
  obtain ⟨κSp, hSpn⟩ := hSpec k k' L K hS' T gc hB g n Os hn1
  obtain ⟨κOr, hOrn⟩ := hOrb k k' L K hS' T gc hB g n Os hn1
  obtain ⟨κMa, hMan⟩ := hJetProductMassStatement k k' L K hS' T gc hB g n Os hn1
  refine ⟨max (max OL 0 + max Oc 0) O4, max (max (max ML M4) M7) (max σ₁ 0), fun M₀ hM₀ => ?_⟩
  have hML : ML ≤ M₀ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hM₀
  have hM4 : M4 ≤ M₀ := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hM₀
  have hM7 : M7 ≤ M₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM₀
  have hσ : σ₁ ≤ M₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM₀
  have hM0 : 0 ≤ M₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM₀
  obtain ⟨κL, hlamM⟩ := hlamn M₀ hML
  obtain ⟨κ4, h4M⟩ := h4n M₀ hM4
  obtain ⟨κ7, h7M⟩ := h7n M₀ hM7
  refine ⟨max (max (max κs κL) (max κ4 κ7)) (max κSp (max κOr κMa)), fun Tw hN hgap => ?_⟩
  set κ := max (max (max κs κL) (max κ4 κ7)) (max κSp (max κOr κMa)) with hκ
  have k1 : κs ≤ κ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have k2 : κL ≤ κ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have k3 : κ4 ≤ κ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have k4 : κ7 ≤ κ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have k5 : κSp ≤ κ := le_trans (le_max_left _ _) (le_max_right _ _)
  have k6 : κOr ≤ κ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have k7 : κMa ≤ κ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  obtain ⟨S, hSY⟩ := hSysn κ Tw hN k1 hgap
  have hSX := sysX_of_sysY S hSY
  have hSW := sysW_of_sysX S hSX
  obtain ⟨m, hm⟩ := hSpn κ k5 Tw hN S
  have horb := fun i μ (hμ : IsSupportedOffS T Tw n gc μ) => hOrn κ k6 Tw hN S i μ hSW hμ
  choose s hs using hcoef Tw hN
  have hNN : N3 ≤ Tw.N := by omega
  have hA := hA3 Tw n gc hB hN hNN
  have hAx : (base T).toPlaces.HasBoundedNormMultiplicity := hpl k
  obtain ⟨hTruncatedSeriesSplitting, hEI⟩ := split_of T gc g n Tw hN S ⟨R, 0, 0⟩ hAx hA m hm horb s Oc Cc hs OL M₀ hM0
    (fun M h1 h2 => hlamM κ k2 Tw hN S M h1 h2)
  refine ⟨_, hTruncatedSeriesSplitting _ (le_max_left _ _), hMan κ k7 Tw hN S _ hSY hm, fun M h1 h2 => ?_⟩
  have hMp : 0 ≤ M := by linarith
  have hσM : σ₁ ≤ M := by linarith
  have hRN : R < Tw.N := by omega
  obtain ⟨CL, hCL⟩ := hlamM κ k2 Tw hN S M h1 h2
  obtain ⟨Ω, hΩ⟩ := omega_of T Tw n gc R M hMp hRN
    (fun π hπ x₀ => (hTFE k k' L K hS' T gc hB Tw n π hN hπ).2 x₀) O₆ (h6n Tw hN) (fun π => (hst π).2.1) σ₁ hσM (h6H' n hn6H Tw hN)
    g S hRn (fun i μ hμ r hr => let ⟨Λ, ha, hb, _⟩ := hCL i μ hμ r hr; ⟨Λ, ha, hb⟩) (h7M κ k4 Tw hN S M hSX h1 h2) _ hEI
    (fun i m π z hπ hz Sf cf F Lb hLb hF => mean_sum_smul hAx hA hLb Sf cf F hF (2 * m * Kb) _
      (hball Tw n π z (fun a => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hπ) hz))
    η C O4 (h4M κ k3 Tw hN S M hSW h1 h2) hN
  exact ⟨Ω, fun r hr => hΩ r hr _ (le_max_right _ _)⟩
