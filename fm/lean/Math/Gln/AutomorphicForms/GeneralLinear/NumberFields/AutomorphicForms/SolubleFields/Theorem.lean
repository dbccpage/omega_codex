import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.PrimeDegreeDescent
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.SolubleExtensions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

theorem GeneralLinearForms.Soluble.finalOf [GeneralLinearForms.Footing] : GeneralLinearForms.Soluble.EndSoluble := s_end Cyclic.main (OneLevel.s_down core Cyclic.main) Footing.fields

theorem GeneralLinearForms.Soluble.final : GeneralLinearForms.Soluble.EndSoluble := @GeneralLinearForms.Soluble.finalOf GeneralLinearForms.Footing.free
