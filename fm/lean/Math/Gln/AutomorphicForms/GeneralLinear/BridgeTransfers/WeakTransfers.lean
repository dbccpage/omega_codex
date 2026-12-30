import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Statement
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.SatakeParameterComparison
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.HaarMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Averages.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.CuspForms
import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.Equivalence

open NumberField IsDedekindDomain Filter RamanujanSelberg
namespace GeneralLinearForms.AdelicTransferComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RamanujanBridge.Top

theorem cusps : Cusps :=
  have mu := GeneralLinearForms.Proofs₂.AdeleHaarMeasure.main adele_basic_properties adelic_box adelic_strong_approximation₂
  have av := GeneralLinearForms.Proofs₂.AdelicAverages.main adele_basic_properties adelic_box adelic_strong_approximation₂ mu
  have cu := GeneralLinearForms.Proofs₂.AdelicCuspForms.main adelic_strong_approximation₂ mu av
  ⟨av, cu, fun _ _ _ _ _ => GeneralLinearForms.Main.SatakeParameterComparison.isCuspForm s_Ra_adelesLocallyCompact adelic_box adelic_strong_approximation₂ av cu⟩

theorem toWeak (h : Transfers) : (∀ (K : Type) [Field K] [NumberField K] (S : Finset (Pl K)), ProductsExactOff S) ∧ AllWeakTransfers := by
  have h := (equiv cusps).1 h
  refine ⟨fun K _ _ S f g a b ha hb => ((h K).1 f g).imp fun _ hY v hv => hY v _ _ (ha v hv) (hb v hv), fun k K _ _ _ _ _ => ⟨fun f S b hb => ?_, fun f _ => ?_⟩⟩
  · refine (((h k).2 K).1 f).imp fun Y hY => ?_
    filter_upwards [hY, (S.finite_toSet.image fun w : Pl K => w.under (𝓞 k)).compl_mem_cofinite] with v p hv
    exact p b fun w hw => hb w fun q => hv ⟨w, q, hw⟩
  · exact (((h k).2 K).2 f).imp fun _ => Eventually.of_forall

theorem toBoth (h : Transfers) : LiftsAndProducts ∧ AllWeakTransfers :=
  have ⟨p, w⟩ := toWeak h
  ⟨fun K _ _ => ⟨fun L _ _ _ _ _ => ⟨(w K L).2, fun M _ _ _ _ _ => ⟨(w L M).2, fun N _ _ _ _ _ => (w M N).2⟩⟩, fun _ S _ => p K S⟩, w⟩

end GeneralLinearForms.AdelicTransferComparison
