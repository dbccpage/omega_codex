import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.FiniteFibres
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.UnitaryWeakLifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

namespace GeneralLinearForms.Proofs₂.IsobaricTermLists
open GeneralLinearForms GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound

theorem main : RankinSelbergIntegrals.St_ok0 → ArchimedeanParameters.WeakLiftUnitary → IsobaricUniqueness.St_uniq → St_a0 → IsobaricSumAsSumOfTerms → CuspidalLiftHasNoShift := by
  intro hok hlun huniq ha0 ha0u k K _ _ _ _ _ T T' e m hO hc hm hev
  obtain ⟨f, hf⟩ := hc
  obtain ⟨Y, hY⟩ := (ha0 K T' (res K e)).1 ⟨m, hm, hev⟩
  have hE : Eigen f := by
    filter_upwards [T.finite_toSet.compl_mem_cofinite] with v hv
    exact ⟨e v, hf v (by simpa using hv)⟩
  have hU : Y.Unitary := by
    refine hlun k K f Y hE ?_
    filter_upwards [T'.finite_toSet.compl_mem_cofinite] with w hw
    have hw' : w ∉ T' := by simpa using hw
    exact ⟨e (w.under (𝓞 k)), hf _ (fun h => hw' ((hO w).2 h)), hY w hw'⟩
  obtain ⟨m', hm', hev', h0⟩ := ha0u K T' (res K e) Y hY
  have hmm : m = m' := by
    refine huniq satakeSystemTheory hok K T' m m' hm hm' ?_
    filter_upwards [T'.finite_toSet.compl_mem_cofinite] with w hw
    have hw' : w ∉ T' := by simpa using hw
    rw [hev w hw', hev' w hw']
  rw [hmm]
  exact h0 hU

end GeneralLinearForms.Proofs₂.IsobaricTermLists
