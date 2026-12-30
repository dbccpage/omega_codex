import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.PartialFromTransfers

open NumberField Filter RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.LocalLanglandsComparisonSteps
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Descent GeneralLinearForms.MainTheorems₃

namespace Family
theorem isRecAt (M : Model) (A : ArchFamily) (h : AsaiModelHypotheses M) (K : Type) [Field K] [NumberField K]
    (i : ∀ (E : Type) [Field E] [NumberField E] [Algebra K E], LocalInduction M.fam A K E) : GoodFieldModel.IsRecAt K M.fam := by
  refine ⟨h.isRec.char K, h.isRec.factor K, fun γ δ a b => ?_, fun E _ _ _ => ?_⟩
  · obtain ⟨φ, hφ⟩ := (M.aut K γ).1 a
    obtain ⟨ψ, hψ⟩ := (M.aut K δ).1 b
    have m := (h.rules K).2.2.1.mul _ _ _ _ hφ hψ
    refine ⟨(M.aut K _).2 ⟨_, m⟩, fun p t g hg => ?_⟩
    obtain ⟨J, hJ⟩ := ((h.rules K).2.2.2 p).1.hom t
    rw [h.well K _ _ m, h.well K _ _ hφ, h.well K _ _ hψ]
    exact (hJ _ ⟨g, hg⟩).trans (congrArg₂ (· * ·) (hJ _ ⟨g, hg⟩) (hJ _ ⟨g, hg⟩)).symm
  · have o := (h.rules E).2.2.1.one
    obtain ⟨wi, e, -⟩ := i E _ ((M.aut E _).2 ⟨_, o⟩)
    refine ⟨wi, fun p t g hg => (e p t g hg).trans ?_⟩
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t' ht' => ?_
    obtain ⟨J, hJ⟩ := ((h.rules E).2.2.2 p).1.hom t'
    beta_reduce
    rw [h.well E _ _ o, Nat.cast_one]
    exact hJ _ ⟨g, (Finset.mem_filter.1 ht').2.2⟩
end Family

theorem s_family : St_family := fun t => by
  have pot := MainTheorems₃.potential t
  obtain ⟨M, ⟨P⟩⟩ := model t pot
  obtain ⟨G⟩ := frame t pot
  have h := liftingCondition M
  have fu : Functorial M.fam := functorial_of wreathRulesAndCycleRepresentatives_holds s_dec s_par s_cls s_sat Twisted.s_fac Twisted.s_inf G M
  have n := s_nat Twisted.s_weil M P h
  obtain ⟨A, g, a⟩ := s_arch s_shifts (fun K _ _ => ((analytic t).riemann K).2.1) M P h n
  have fi : FunctorialInf A := s_exInf_of wreathRulesAndCycleRepresentatives_holds s_dec s_cls s_sat M P A h n g
  exact ⟨M.fam, h.isRec, fun K _ _ => ⟨(AdelicTransferComparison.toBoth t).2 ℚ K, Family.isRecAt M A h K fun E _ _ _ => localInduction M P A h n g a fu fi K E⟩⟩

end GeneralLinearForms.LocalLanglandsComparisonSteps
