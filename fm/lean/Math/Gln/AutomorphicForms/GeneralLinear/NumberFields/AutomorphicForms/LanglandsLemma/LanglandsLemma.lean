import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart01
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsLemma.Main

namespace GeneralLinearForms.Steinberg

theorem s_langlands (k : Type) [Field k] [NumberField k] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties k] : St_langlands k :=
  fun n a ⟨Ψ, r, S, h0, hr, hq, hs⟩ =>
    GeneralLinearForms.Langlands.langlands_isobaric_lemma k n a Ψ ⟨h0, ⟨r, hr⟩, hq, S.eventually_cofinite_notMem.mono hs⟩

end GeneralLinearForms.Steinberg
