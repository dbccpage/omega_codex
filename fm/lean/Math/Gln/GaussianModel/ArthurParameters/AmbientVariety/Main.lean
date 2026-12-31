import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.Main
import Gln.GaussianModel.ArthurParameters.AmbientVariety.HasseInvariants.Main
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Lattice.ProjectiveQuotient
import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormValues.FormsOnShtukas

namespace ArthurParameters

open RamanujanBound Ambient

instance hasForms : HasForms where
  out m := (Legs.exists_equations m).mono fun N h F k _ _ _ loc T Γ small f ne le => by
    obtain ⟨E, short⟩ := h ⟨F, k, N, T, f⟩ rfl ne le
    let 𝔖 : Setup := ⟨_, E⟩
    exact (Setup.nonempty_choice (𝔖 := 𝔖) (Γ := Γ) ne.choose.pos short fun Δ _ =>
      Setup.Base.eventually_embeds (𝔖 := 𝔖) ⟨Δ, (Ambient.Locus.nonempty 𝔖.kind Δ 𝔖.low_lt.1 𝔖.low_lt.2).some⟩).map (·.forms)

end ArthurParameters
