import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.Automorphy
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.InducedTestForms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.QuadraticInduction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.KestenCriterion

open NumberField Filter RamanujanSelberg

namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements

theorem testFormsTheorem_of_twisted (tw : St_twisted) : TestFormsTheorem := fun m hm => (infinite_prim (m := m) (by omega)).mono <| by
  rintro ℓ ⟨p, l4, pr⟩
  refine ⟨p, l4, fun α hα => ?_, fun α hα => ?_⟩
  · have c := isIrreducibleCover_of_testOn tw (s_jacquetLanglandsAt s_dual) hm p l4 pr hα
    refine ⟨c, (s_cover GaussianRationalField).norm _ ((s_cover GaussianRationalField).res _ c) (.of_forall fun w e => ?_)⟩
    have := congrArg Multiset.card e
    simp [res, sysOf] at this
    omega
  · obtain ⟨d, inj, hd, H⟩ := fieldsG tw (s_jacquetLanglandsAt s_dual) hm p l4 pr hα
    obtain ⟨φ, a, b, -⟩ := hα
    have := Main.Top.s_Ra_adelesLocallyCompact GaussianRationalField
    refine s_indTest (automorphyOverRat_of_twisted tw) (s_pairs (automorphyOverRat_of_twisted tw)) s_rank s_indLaw s_cover _ m d ⟨m, ((JacquetLanglandsSteinberg.s_cls GaussianRationalField).ram m α φ a b).mono fun v hv => ⟨by simp [sysOf], fun z hz => ?_⟩⟩
      (by omega) inj hd H
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    exact hv i

theorem rational (tw : St_twisted) : AutomorphyOverRat ∧ TestFormsTheorem ∧ St_rank ∧ Pairs ∧ Descent.Potential :=
  ⟨automorphyOverRat_of_twisted tw, testFormsTheorem_of_twisted tw, s_rank, s_pairs (automorphyOverRat_of_twisted tw), potential (automorphyOverRat_of_twisted tw)⟩

end GeneralLinearForms.NoTransfers
