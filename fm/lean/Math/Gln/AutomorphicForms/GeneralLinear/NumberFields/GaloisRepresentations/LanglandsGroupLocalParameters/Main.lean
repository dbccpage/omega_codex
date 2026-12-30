import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.DatumLaws
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.WeilGroupDegree
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.ChebotarevModel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.PartialFromTransfers

open NumberField RamanujanSelberg

namespace GeneralLinearForms.Langlands
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Descent GeneralLinearForms.MainTheorems₃

theorem tied (t : AdelicTransferComparison.Transfers) : Tied := by
  have pot := MainTheorems₃.potential t
  have o := analytic t
  have e := (conclusionsOfTransfersAndPotential₂ t pot).2.2.2
  obtain ⟨M, ⟨P⟩, un⟩ := s_real' s_usual s_mean (AdelicTransferComparison.toBoth t).2 (base t pot) fun K _ _ _ _ _ _ _ _ _ hE hA hι Λ => ((e K).2.1.1 hE hA hι Λ).1
  obtain ⟨G⟩ := frame t pot
  have h := liftingCondition M
  have fu : Functorial M.fam := functorial_of wreathRulesAndCycleRepresentatives_holds s_dec s_par s_cls s_sat Twisted.s_fac Twisted.s_inf G M
  have n := s_nat s_weil M P h
  obtain ⟨A, g, a⟩ := s_arch s_shifts (fun K _ _ => (o.riemann K).2.1) M P h n
  have fi : FunctorialInf A := s_exInf_of wreathRulesAndCycleRepresentatives_holds s_dec s_cls s_sat M P A h n g
  obtain ⟨c, hb, he⟩ := s_emb M P n
  exact ⟨datum s_deg' P c he, fun K _ _ => laws h un n (hb K) g (a K) (artinType fu fi (fun E _ _ _ => (o.transfers K E).2) (e K).2.1.2.2.1 (e K).2.1.2.2.2),
    datum_compatibility h n hb g a (Local.endRec M) (archimedeanParameterUniqueness_holds s_weil s_shifts fun K _ _ => (h.rules K).1)⟩

theorem langlandsGroup : AdelicTransferComparison.Transfers → LocalLanglandsTheory.LanglandsGroup := fun t => (tied t).imp fun _ => And.left

end GeneralLinearForms.Langlands
