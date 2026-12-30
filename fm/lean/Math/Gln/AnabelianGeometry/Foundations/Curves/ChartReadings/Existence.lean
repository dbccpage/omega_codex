import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem chartHasReading_of (hD1 : D1) (hC1 : C1) : ChartHasReading := by
  intro l _ Ω κ F _ _ _ _ b k τ M k₁ t h hA hk hbad hs
  have hpole : ∀ w : GaussModel.SpecialFibrePlace {M with t := t, ff := h}, GaussModel.red {M with t := t, ff := h} w.1 (GaussModel.t {M with t := t, ff := h}) ∉ w.2.1 →
      GaussModel.Gd {M with t := t, ff := h} w := by
    intro w hw
    rw [(hs w).2]
    by_contra hg
    exact hw (hbad w hg)
  obtain ⟨k₀, hk₀⟩ := hD1 l Ω κ F b {M with t := t, ff := h} k τ hA hpole
  have := k₀.2
  have := k₁.2
  refine ⟨⟨k₁.1 ⊔ k₀.1, inferInstance⟩, le_sup_left, ?_⟩
  intro k' ρ f R _ P hk'
  obtain ⟨r, D, hD⟩ := hk₀ k' (le_trans le_sup_right hk')
  obtain ⟨K, nK, C, md, ⟨V⟩⟩ := hC1 l f r k' ρ R P D
  exact ⟨r, ⟨D, K, nK, C, md, V⟩, hD K C V.md.1⟩
end PadicSections.G.LocalCurveModels
