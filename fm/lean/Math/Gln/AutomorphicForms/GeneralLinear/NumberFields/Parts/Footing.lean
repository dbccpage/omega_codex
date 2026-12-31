import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.SolubleTowers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.PartialFromTransfers

namespace GeneralLinearForms

class Footing : Prop where
  aut : NoTransfers.AutomorphyOverRat
  core : Descent.Core

namespace Footing
theorem free : Footing := ⟨NoTransfers.automorphyOverRat_of_twisted TwistedTrace.twisted, NoTransfers.end_core⟩
theorem second (t : AdelicTransferComparison.Transfers) : Footing := ⟨UnramifiedPlaces.automorphy_second t, MainTheorems₃.core t (MainTheorems₃.potential t)⟩

theorem fields [Footing] : Fields.EndGood := Fields.endGood GoodFieldModel.endLocal core
open RankTwo in
theorem low [Footing] (K : Type) [Field K] [NumberField K] : St_low K := low_of aut fun _ _ _ _ _ _ hE hA _ _ _ _ an => ⟨s_factors hE hA, s_cond an, s_growth an⟩
open RankTwo in
theorem two [Footing] (K : Type) [Field K] [NumberField K] : St_two K := two_of aut (low K) (s_curve K) (s_artin K)
end Footing

end GeneralLinearForms
