import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.WhittakerModel

namespace GeneralLinearForms.Proofs₂.ArchimedeanWhittakerModel
open GeneralLinearForms.ArchimedeanModels

theorem main : GeneralLinearForms.ArchimedeanParameters.St_cls → ExistsArchimedeanWhittakerModel → ModelInfinitesimalCharacters → PrincipalSeriesModelExists := by
  intro h1 h2 h3 k _ _ _ _ 𝕜 _ _ _ μ ι _ A c f M 𝒰 hμ hc hU hne
  obtain ⟨L, hL, hM⟩ := h2 k 𝕜 μ ι A f M 𝒰 c hμ hc hU hne
  refine ⟨L, ⟨hL, fun v hv i => ⟨h1 k 𝕜 μ ι A c f M 𝒰 L hμ hc hU hM hL v hv i, fun hs => ?_⟩⟩, hM⟩
  exact h3 k 𝕜 μ ι A f M 𝒰 c L hμ hc hU hM hL v hv hs i

end GeneralLinearForms.Proofs₂.ArchimedeanWhittakerModel
