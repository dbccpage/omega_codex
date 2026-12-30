import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Division.IdentitiesFromTaylor
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.TaylorExpansion.TorsionPointDivisibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LocalNormalForm.IdentitiesAtPoint

namespace AbsoluteGrothendieck.SenModuleBundle.Div

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem exists_first_quotient_sen (D : senModuleData S L Y) : firstQuotientExists D :=
  first_quotient_of_taylor_normalForm D (AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.taylorExpansionRingHom_holds S L Y) (AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.taylorDetectsDivisibility_holds S L) (AbsoluteGrothendieck.SenModuleBundle.Loc.quotientsOfLocalNormalForm_holds S)

theorem secondQuotientExists_holds (D : senModuleData S L Y) : secondQuotientExists D :=
  secondQuotientOfTaylor_holds D (AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.taylorExpansionRingHom_holds S L Y) (AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.taylorDetectsDivisibility_holds S L) (AbsoluteGrothendieck.SenModuleBundle.Loc.quotientsOfLocalNormalForm_holds S)

end AbsoluteGrothendieck.SenModuleBundle.Div
