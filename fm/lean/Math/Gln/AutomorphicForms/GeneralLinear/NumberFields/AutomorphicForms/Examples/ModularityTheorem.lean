import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.EllipticTheorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.EvenArtinRepresentation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.TrivialCentralCharacter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.CuspFormToNewform
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.TraceAtGoodPlaces

namespace GeneralLinearForms.Examples₂

theorem quarterAndConditionalExamples_holds : QuarterAndConditionalExamples := modularityExamplesConclusion_of_steps dictionary s_tau elliptic_of s_even (s_back s_onto)
theorem modular (t : AdelicTransferComparison.Transfers) : Modularity := (quarterAndConditionalExamples_holds.2 (MainTheorems₃.all t).1).1 (MainTheorems₃.all t).2

end GeneralLinearForms.Examples₂
