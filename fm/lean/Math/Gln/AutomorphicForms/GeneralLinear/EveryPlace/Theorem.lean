import Gln.AutomorphicForms.GeneralLinear.EveryPlace.UnramifiedToEveryPlaceProof
import Gln.GaussianModel.Ramanujan.MainTheorems

namespace GeneralLinearForms

theorem main :
    GeneralLinearForms.Main.NoPremise ∧
    GeneralLinearForms.Main.OnProducts ∧
    GeneralLinearForms.Main.OnSoluble ∧
    GeneralLinearForms.Main.OnTransfers ∧
    GeneralLinearForms.Main.EveryPlaceTotallyRealConditional :=
  GeneralLinearForms.Main.bridge RamanujanBound.Main.ramanujan

theorem induction_of_towers : GeneralLinearForms.SatakeSystemBackground.TowerTransfers → GeneralLinearForms.SatakeSystemBackground.PrimeInduction :=
  fun h k K _ _ _ _ _ _ N S S' r p h0 d d' s s' => (h.step k K N S S' r p ⟨h0, d, s⟩ ⟨h0, d', s'⟩).2

theorem baseChange_of_towers : GeneralLinearForms.SatakeSystemBackground.TowerTransfers → GeneralLinearForms.SatakeSystemBackground.PrimeBaseChange :=
  fun h k K _ _ _ _ _ _ N S S' r p h0 d d' s s' => (h.step k K N S S' r p ⟨h0, d, s⟩ ⟨h0, d', s'⟩).1

end GeneralLinearForms
