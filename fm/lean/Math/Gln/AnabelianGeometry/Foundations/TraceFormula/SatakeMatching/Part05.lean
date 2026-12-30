import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
namespace PadicSections.G.FunctionFieldLanglands
theorem j4t_holds : J4t := by
  intro h1 h2 l _ ka K _ _ _ C _ S j sq ok hl hs k A hA
  obtain ⟨S', R, f, -, c, e⟩ := h2 l ka K C S j sq ok hl hs k A hA
  obtain ⟨φ, v, -, -, -, he, -⟩ := hA
  obtain ⟨R', c', -, -, e'⟩ := h1 l ka K C S j sq ok hl hs (k + 1) A S' R ⟨by omega, φ, he⟩ f c e
  exact ⟨S, R', ok.2.2.2.2.1, fun _ => rfl, c', e'⟩
end PadicSections.G.FunctionFieldLanglands
