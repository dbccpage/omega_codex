import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.DoubleSeriesExistence
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.Defs
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem chordModules_of_identity_of_shift_of_splitting (hL0 : L0) (hL1 : L1) (hL2 : L2) (h1 : ChordIdealIdentity) (h2 : ChordPointShift) (h3 : ChordProductSplitting) : O1 := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S'
  refine ⟨nonempty_doubleSeries hL0 hL1 hL2 S S', fun T W => ?_⟩
  obtain ⟨w, hw1, hrk, β, hβ, hu, hn, hα⟩ := h3 l f r r' k ρ R Ω κ P b a ε E S S' T W
  refine ⟨ChordLineQuotient T W * ChordShiftUnit T W, w, hw1, hrk, ⟨β, hβ, hu, hn, hα⟩, ?_⟩
  rw [show ChordLineQuotient T W * ChordShiftUnit T W * T.g W 0 = ChordLineQuotient T W * (ChordShiftUnit T W * T.g W 0) by ring,
    span_pair_mul_eq_map_mulLeft, h2 l f r r' k ρ R Ω κ P b a ε E S S' T W, ← span_pair_mul_eq_map_mulLeft, mul_one,
    h1 l f r r' k ρ R Ω κ P b a ε E S S' T W]

end PadicSections.G.LocalCurveModels
