import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
open NumberField IsDedekindDomain AutomorphyLiftingStatement
namespace UnitaryBaseChange
namespace DefiniteUnitaryForms₃
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem cw_eq_of_adelicConjugation (C C' : AdConj E) (w : HeightOneSpectrum (𝓞 E)) (a) : DefiniteUnitaryGroup.cw C (w := w) rfl a = DefiniteUnitaryGroup.cw C' rfl a :=
  (HeightOneSpectrum.denseRange_algebraMap E w).induction_on a
    (isClosed_eq (DefiniteUnitaryGroup.continuous_localConj C rfl) (DefiniteUnitaryGroup.continuous_localConj C' rfl)) fun e => by rw [DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star, DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star]
theorem adConj_unique (C C' : AdConj E) : C = C' := by
  have h : C.c = C'.c := RingEquiv.ext fun x => by
    refine Subtype.ext (funext fun u => ?_)
    have e : conjPlace E (conjPlace E u) = u := cPl_cPl u
    obtain ⟨w, rfl⟩ : ∃ w, conjPlace E w = u := ⟨_, e⟩
    exact (DefiniteUnitaryGroup.c_apply C rfl x).trans ((cw_eq_of_adelicConjugation C C' w _).trans (DefiniteUnitaryGroup.c_apply C' rfl x).symm)
  cases C; cases C'; simp_all
end DefiniteUnitaryForms₃
end UnitaryBaseChange
