import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.Cuspidality
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.UniformThetaBounds
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaSpectralExpansion
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sp
  ArtinGalois.AutomorphicHeckeAnalysis.Sq

theorem theta_cont {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ)
    (hcont : ∀ s : g.RationalSymmetricSpaceModCenter N, Continuous fun y => Φ (g.act s.out.1.1 y))
    (hmaj : ∀ C : Set (RamanujanSelberg.G k N), IsCompact C → ∃ u : g.RationalSymmetricSpaceModCenter N → ℝ, Summable u ∧
      ∀ s y, y ∈ C → ‖Φ (g.act s.out.1.1 y)‖ ≤ u s) : Continuous (g.θ Φ) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  obtain ⟨C, hC, hCn⟩ := exists_compact_mem_nhds y₀
  obtain ⟨u, hu, hb⟩ := hmaj C hC
  have h : ContinuousOn (fun y => ∑' s : g.RationalSymmetricSpaceModCenter N, Φ (g.act s.out.1.1 y)) C :=
    continuousOn_tsum (fun s => (hcont s).continuousOn) hu fun s y hy => hb s y hy
  exact h.continuousAt hCn

theorem thetaCuspidalityAnalytic_of (hU : ThU) (hB : Bd) (hC : ThetaCuspidality) (hI : ThetaHasInfinitesimalCharacter) : ThetaCuspidalityAnalytic := by
  intro hIn hSubgroupTreeOfCharts hSat hFC k _ _ k' L K _ _ hS T gc hB' g n O hn
  obtain ⟨κ1, h1⟩ := hU hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB' g n O hn
  obtain ⟨κ2, h2⟩ := hB hU hC hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB' g n O hn
  obtain ⟨κ3, h3⟩ := hC hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB' g n O hn
  obtain ⟨κ4, h4⟩ := hI hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB' g n O hn
  refine ⟨max (max κ1 κ2) (max κ3 κ4), fun κ hκ Tw hN S t ht i => ?_⟩
  have hoff : IsSupportedOffS T Tw n gc 0 := fun p hp => absurd hp (Finset.notMem_empty p)
  have e1 : κ1 ≤ κ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hκ
  have e2 : κ2 ≤ κ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hκ
  have e3 : κ3 ≤ κ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hκ
  have e4 : κ4 ≤ κ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hκ
  obtain ⟨hcont, hmaj⟩ := h1 κ e1 Tw hN S i 0 hoff
  refine ⟨(theta_cont g _ hcont fun C hC => hmaj [] C hC).comp (continuous_id.mul continuous_const),
    h2 κ e2 Tw hN S t ht i, h3 κ e3 Tw hN S t ht i, h4 κ e4 Tw hN S t ht i⟩

theorem j_of' (hU : ThU) (hB : Bd) (hC : ThetaCuspidality) (hI : ThetaHasInfinitesimalCharacter) : ArtinGalois.AutomorphicHeckeAnalysis.Sp.J := j_of (thetaCuspidalityAnalytic_of hU hB hC hI)

end ArtinGaloisProofs.ThetaSpectralExpansion
