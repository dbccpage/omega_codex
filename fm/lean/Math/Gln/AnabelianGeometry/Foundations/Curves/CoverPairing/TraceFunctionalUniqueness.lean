import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Models.GenusStatements

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem kodairaSpencerUniqueness_of_hypothesis (hKsE : KsE) : KodairaSpencerUniqueness := by
  intro p k Ω _ _ _ hp hU C hC Δ L F₁ hSL hFm D ks hD hks hne
  obtain ⟨h1, h2⟩ := hKsE p k Ω hp hU C hC Δ L F₁ hSL hFm
  obtain ⟨ks₀, hks₀, hlin, hk0⟩ := h1 D hD
  have hD' : IsKodairaSpencerMapAlongForm Δ L F₁ (fun a => (0:Ω) * D a + D a) ks := by
    have : (fun a => (0:Ω) * D a + D a) = D := by funext a; simp
    rw [this]; exact hks
  have heq : ∀ q ∈ B.LSp (2 • Δ.K₀), ks q = ks₀ q := by
    intro q hq
    have := h2 0 (zero_mem _) D D ks₀ ks₀ ks hD hD hks₀ hks₀ hD' q hq
    simpa using this
  have h0 : (0 : C.F) ∈ B.LSp (2 • Δ.K₀) := zero_mem _
  have hz : ks₀ 0 = 0 := by
    have := hlin 0 h0 0 h0 1
    simpa using this
  refine ⟨⟨?_, ?_, ?_⟩, hne⟩
  · intro q hq q' hq'
    rw [heq _ (add_mem hq hq'), heq q hq, heq q' hq']
    have := hlin q hq q' hq' 1
    simpa using this
  · intro c q hq
    rw [heq _ (Submodule.smul_mem _ c hq), heq q hq]
    have := hlin q hq 0 h0 c
    simpa [hz] using this
  · intro q hq hq'
    rw [heq q hq]; exact hk0 q hq hq'


end PadicSections.G.Mv
