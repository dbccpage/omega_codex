import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.ConfigurationIdentity
import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.Statement
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set NumberField
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

set_option maxHeartbeats 800000 in
theorem pcP (R r : ℕ) : ArtinGaloisProofs.a12_s4.PcP R r := by
  intro A hr p e c3 a42 pb pB
  unfold ArtinGaloisProofs.a12_s4.SpectralPropertySuccRank Fr
  intro k _ _ k' L K _ _ hS T gc hk η hη C
  obtain ⟨C'₀, np, hp⟩ := (p k k' L K hS T gc hk).2 η hη C 0
  obtain ⟨C'B, nB, hB⟩ := pB k k' L K hS T gc hk 0 C'₀
  obtain ⟨nb, hb⟩ := pb k k' L K hS T gc hk η hη C
  obtain ⟨n6, h6⟩ := A.l6 k k' L K hS T gc hk R
  refine ⟨max (max np nB) (max nb (max n6 R)), fun n hn O => ?_⟩
  have hn1 : n ≥ np := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n ≥ nB := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : n ≥ nb := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : n ≥ n6 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn5 : n ≥ R := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  obtain ⟨O6, hO6⟩ := h6 n hn4
  obtain ⟨Mp, hMp⟩ := hp n hn1 O
  obtain ⟨Mb, hMb⟩ := hb n hn3 O
  obtain ⟨gB, hgB⟩ := hB n hn2
  refine ⟨max (max Mp Mb) 1, fun M₀ hM₀ => ?_⟩
  have hm1 : M₀ ≥ Mp := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM₀
  have hm2 : M₀ ≥ Mb := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM₀
  have hm3 : M₀ ≥ 1 := le_trans (le_max_right _ _) hM₀
  obtain ⟨gp, hgp⟩ := hMp M₀ hm1
  obtain ⟨gb, hgb⟩ := hMb M₀ hm2
  refine ⟨max (max gp gb) gB, fun Tw hN hgap hfam G hsp hL => ?_⟩
  have hg1 : gp ≤ Tw.Gap := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hgap
  have hg2 : gb ≤ Tw.Gap := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hgap
  have hg3 : gB ≤ Tw.Gap := le_trans (le_max_right _ _) hgap
  have hNR : R < Tw.N := by omega
  have low := hgp Tw hN hg1 hfam G hsp hL
  have hPcB : ConductorMomentBound T gc Tw n R (r + 1) 0 C'B :=
    hgB Tw hN hg3 hfam (fun r' hr' => (low r' hr').2.1) (r + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
  have hMM : M₀ < 3 * M₀ / 2 := by linarith
  have hM2 : 3 * M₀ / 2 < 2 * M₀ := by linarith
  have hM1 : 1 ≤ 3 * M₀ / 2 := by linarith
  obtain ⟨Ω, hΩ⟩ := hL (3 * M₀ / 2) hMM hM2
  have hL74 := hΩ (r + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hPb := hgb Tw hN hg2 hfam G hsp hL (3 * M₀ / 2) Ω hMM hM2 hL74
  intro σ hσmem dn i l f hf
  have hσ : σ = th R / 20 ∨ σ = th R / 10 := by simpa using hσmem
  obtain ⟨hintA, hsum⟩ := hL74.1 i l f hf
  have hf' : f ∈ (W0 T Tw n gc).LenK i (max l 1) := lengthFiltration_le_of_le _ i (le_max_left _ _) hf
  obtain ⟨KB, hKB⟩ := hPcB σ hσmem
  convert hsum using 1
  funext c
  obtain ⟨g, hg1', hg2'⟩ := hPb c
  have hfin : ∫⁻ t, ENNReal.ofReal (Cc c.2.1 t ^ (0 : ℝ) * ‖(∏ a, om T Tw n gc i (c.2.1 a) (line σ t a)) *
      ∏ a, ∏ b, if a < b then (W0 T Tw n gc).pf 0 (c.2.1 a, line σ t a) (c.2.1 b, line σ t b) else 1‖) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans ?_ (hKB i))
    exact ENNReal.le_tsum (f := fun c : Cf (base T) (r + 1) => ∫⁻ t, ENNReal.ofReal (Cc c.2.1 t ^ (0 : ℝ) *
      ‖(∏ a, om T Tw n gc i (c.2.1 a) (line σ t a)) *
        ∏ a, ∏ b, if a < b then (W0 T Tw n gc).pf 0 (c.2.1 a, line σ t a) (c.2.1 b, line σ t b) else 1‖)) c
  have key := line_shift_single_configuration T gc A hk R r hr Tw n hN hNR M₀ (3 * M₀ / 2) hM1 hM2 Ω c i l f hf' O6 (hO6 Tw hN (3 * M₀ / 2)) g
    (fun a => (hg1' a).1) (fun a => (hg1' a).2) hg2' (hintA c) σ hσ hfin
  simp only [dn]
  rw [key, mul_inv, mul_assoc]

end ArtinGaloisProofs.a12_s4
