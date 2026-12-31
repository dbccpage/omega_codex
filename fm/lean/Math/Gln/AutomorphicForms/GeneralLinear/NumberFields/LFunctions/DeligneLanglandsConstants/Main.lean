import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.Characterisation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.LocalComponents
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)

theorem endConstantsOf [Footing] : EndConstants := by
  obtain ⟨R, L⟩ := s_laws
  refine s_end R L fun K _ _ _ k => s_inputs K LocalBijection.resultOf k (Pairs.factors K ?_) R L
  obtain ⟨g, -⟩ := Footing.fields.1.2.2.2.2 K k
  have a := LocalConstantHomomorphism.all k L
  exact ⟨g.products.1, Link.G.t1 g.ramanujan.1, g.ramanujan.1, a, ((L.2.choose_spec K).1 k).1.constants.2.2.1, GodementJacquetLocalFactors.epsilon K a.2.1⟩

theorem endConstants : EndConstants := @endConstantsOf Footing.free

end GeneralLinearForms.Deligne
