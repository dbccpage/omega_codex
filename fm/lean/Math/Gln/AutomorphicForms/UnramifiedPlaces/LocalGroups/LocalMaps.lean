import Gln.AutomorphicForms.UnramifiedPlaces.LocalGroups.LocalLanglandsGroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Steps

theorem UnramifiedPlaces.sig_of (W : UnramifiedPlaces.WeightTwoAll) : GeneralLinearForms.B.St_sig := fun _ _ _ _ _ N h _ =>
  let ⟨ι, j, κ, S, c, _, k⟩ := W.localMaps h N; ⟨ι, j, κ, S, c, k⟩
