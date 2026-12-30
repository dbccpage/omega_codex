import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.WeilGroup
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Shifts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.RealPlace
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Naturality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Existence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.ExactLifts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Signs

open GeneralLinearForms.Twisted GeneralLinearForms.Local in
theorem GeneralLinearForms.Link.joinArch_of (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : JoinArch := fun hI Q F hK hC hB t => by
  obtain ⟨M, ⟨P⟩⟩ := s_real s_usual s_mean t (fun K _ _ => have a := joinAll_of H hI Q F hK hC hB K; ⟨(a.2 t).1.1, (a.1 (t ℚ K).1 (t ℚ K).2).2⟩)
    fun K _ _ L _ _ Θ Z N ι hE hA hι Λ => (((joinInf_of H hI Q F hK hC hB K).1 (t ℚ K).1 (t ℚ K).2).1 hE hA hι Λ).1
  obtain ⟨G⟩ := Twisted.frame H hI Q F hK hC hB
  exact glueArch s_weil s_shifts s_nat s_arch archimedeanParameterUniqueness_holds (s_exInf_of wreathRulesAndCycleRepresentatives_holds s_dec s_cls s_sat) (s_signs_of wreathRulesAndCycleRepresentatives_holds (tensorPower_ten_holds wreathRulesAndCycleRepresentatives_holds) s_cyc)
    (fun K _ _ => (wholeAll_of H hI Q F hK hC hB t K).1) M P (liftingCondition M) (functorial_of wreathRulesAndCycleRepresentatives_holds s_dec s_par s_cls s_sat s_fac s_inf G M)
