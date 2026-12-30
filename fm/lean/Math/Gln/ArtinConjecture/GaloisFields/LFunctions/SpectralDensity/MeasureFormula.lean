import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.AutomorphicConfigurationMeasure
import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.Statement
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set NumberField
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

set_option maxHeartbeats 800000 in
theorem pbP (R r : ℕ) : ArtinGaloisProofs.a12_s4.PbP R r := by
  intro A hr p e c3 a42
  unfold ArtinGaloisProofs.a12_s4.SpectralDensitySuccRank Fr
  intro k _ _ k' L K _ _ hS T gc hk η hη C
  obtain ⟨C'p, np, hp⟩ := (p k k' L K hS T gc hk).2 η hη C 0
  obtain ⟨ne, he⟩ := e k k' L K hS T gc hk η hη C
  obtain ⟨nc, hc⟩ := c3 k k' L K hS T gc hk η hη C
  refine ⟨max (max np ne) (max nc R), fun n hn O => ?_⟩
  have hn1 : n ≥ np := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n ≥ ne := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : n ≥ nc := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : n ≥ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨Mp, hMp⟩ := hp n hn1 O
  obtain ⟨Me, hMe⟩ := he n hn2 O
  obtain ⟨Mc, hMc⟩ := hc n hn3 O
  refine ⟨max (max Mp Me) (max Mc 1), fun M₀ hM₀ => ?_⟩
  have hm1 : M₀ ≥ Mp := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM₀
  have hm2 : M₀ ≥ Me := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM₀
  have hm3 : M₀ ≥ Mc := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM₀
  have hm4 : M₀ ≥ 1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM₀
  obtain ⟨gp, hgp⟩ := hMp M₀ hm1
  obtain ⟨ge, hge⟩ := hMe M₀ hm2
  obtain ⟨gcc, hgcc⟩ := hMc M₀ hm3
  refine ⟨max (max gp ge) gcc, fun Tw hN hgap hfam G hsp hL M Ω hM0 hM1 hL74 => ?_⟩
  have hg1 : gp ≤ Tw.Gap := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hgap
  have hg2 : ge ≤ Tw.Gap := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hgap
  have hg3 : gcc ≤ Tw.Gap := le_trans (le_max_right _ _) hgap
  have low := hgp Tw hN hg1 hfam G hsp hL
  have e3 := hge Tw hN hg2 hfam G hsp hL M Ω hM0 hM1 hL74
  obtain ⟨A1, A2, hA⟩ := hgcc Tw hN hg3 hfam G hsp hL M hM1
  have hg : ∀ π : Form k, 1 ≤ (base T).rank π → (base T).rank π ≤ r + 1 → ∃ g, IsCompletedContinuation T Tw n gc π (2 * M₀) g ∧
      ∃ A A' : ℝ, ∀ u : ℂ, -1 ≤ u.re → u.re ≤ M → ‖g u‖ ≤ A * (1 + ‖u‖) ^ A' := by
    intro π h1 h2
    rcases Nat.lt_or_ge ((base T).rank π) (r + 1) with hlt | hge'
    · have hr' : (base T).rank π ∈ Finset.Icc 1 r := Finset.mem_Icc.2 ⟨h1, by omega⟩
      obtain ⟨Ω', hΩ'⟩ := hL M hM0 hM1
      have hpb := (low _ hr').2.2 M Ω' hM0 hM1 (hΩ' _ (Finset.mem_Icc.2 ⟨h1, by omega⟩))
      let c' : Cf (base T) ((base T).rank π) := ⟨⟨1, by omega⟩, ⟨fun _ => π, by simp⟩⟩
      obtain ⟨g', hg', -⟩ := hpb c'
      exact ⟨g' ⟨0, by simp [c']⟩, (hg' _).1, (hg' _).2⟩
    · have hrk : π.out.1.n = r + 1 := by
        have : (base T).rank π = r + 1 := by omega
        exact this
      obtain ⟨g, hg1', hg2'⟩ := hA π hrk
      refine ⟨g, hg1', A1 * (base T).cond π ^ A2, A2, fun u h1 h2 => ?_⟩
      have hb := hg2' u h1 h2
      have hc0 : 0 ≤ (base T).cond π := le_trans zero_le_one (by
        have := (A.a4 k k' L K hS T hk)
        obtain ⟨A₀, hA₀⟩ := this
        obtain ⟨C4, -, h4all⟩ := hA₀ A₀ le_rfl
        exact ((h4all 0 Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩).rank π).2)
      rw [Real.mul_rpow hc0 (by positivity)] at hb
      linarith
  intro c
  exact automorphic_configuration_measure_density A T gc hk R r hr Tw n (by rw [hN]; omega) M₀ M (by linarith) hM1 Ω hg c (e3 c)

end ArtinGaloisProofs.a12_s4
