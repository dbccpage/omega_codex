import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem chartsReadGeneratorsInto_of (hM3 : M3) (hRa : ChartHasReading) (h6 : EveryReadingPreservesModule) : ChartsReadGeneratorsInto := by
  intro l _ Ω κ F _ _ _ _ b k τ a ε a' M k₁ hA hS hCo hk hs
  obtain ⟨T, hTf, hT⟩ := h6 l Ω κ F b k τ a ε a' M k₁ hA hS hCo hk hs
  refine ⟨T ∪ {w | ¬ M.Gd w}, hTf.union (hM3 l Ω κ F b M).1, ?_⟩
  intro t h hav hsame
  obtain ⟨k₂, hk12, h2⟩ := hT t h (fun w hw => hav w (Or.inl hw)) hsame
  obtain ⟨k₃, hk13, h3⟩ := hRa l Ω κ F b k τ M k₁ t h hA hk (fun w hw => hav w (Or.inr hw)) hsame
  have := k₂.2
  have := k₃.2
  refine ⟨⟨k₂.1 ⊔ k₃.1, inferInstance⟩, le_trans hk12 le_sup_left, ?_⟩
  intro k' ρ f R _ P E hk'
  obtain ⟨r, S, ⟨X⟩⟩ := h3 k' ρ f R P (le_trans le_sup_right hk')
  exact ⟨r, S, X, h2 k' ρ f R P E (le_trans le_sup_left hk') r S X⟩
end PadicSections.G.LocalCurveModels
