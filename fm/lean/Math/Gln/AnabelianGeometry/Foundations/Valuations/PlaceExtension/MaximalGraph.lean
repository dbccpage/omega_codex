import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.FunctionalGraph

noncomputable section

namespace PadicSections.G.FunctionalGraphSubring

variable {Ω L : Type} [Field Ω] [Field L]

theorem zorn_fn (G₀ : Subring (Ω × L)) (h₀ : Fn G₀) :
    ∃ G : Subring (Ω × L), G₀ ≤ G ∧ Fn G ∧ ∀ G' : Subring (Ω × L), G ≤ G' → Fn G' → G' ≤ G := by
  obtain ⟨G, hG0, hmax⟩ := zorn_le_nonempty₀ {G : Subring (Ω × L) | Fn G} (fun c hc hch y hy => by
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    intro b hb
    obtain ⟨G, hGc, hbG⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).mp hb
    exact hc hGc b hbG) G₀ h₀
  exact ⟨G, hG0, hmax.1, fun G' hle hG' => hmax.2 hG' hle⟩

end PadicSections.G.FunctionalGraphSubring
