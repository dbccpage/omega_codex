import Gln.Functoriality.AdmissibleClasses.ExactLayer.Main
import Gln.Functoriality.AdmissibleClasses.CuspidalityCriteria.Main
import Gln.Functoriality.AdmissibleClasses.IteratedClass.ClosureProperties
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace FunctorialityAllFields.NumberFieldFrame
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N (AIx BCx)
open AdmissibleField.ConjugateSubfieldClosure
structure Three : Prop where
  span : ∀ (K : Fld) [NumberField K] P hP, LocalLanglandsCorrespondence.Span (LocalLanglandsCorrespondence.Fam K P hP)
  mix : ∀ (K K' : Fld) [NumberField K] [NumberField K'], K ≤ K' → AIx K K' ∧ BCx K K'
  tp : ∀ (K : Fld) [NumberField K], ∃ (F : Fld) (_ : NumberField F) (h : F ≤ K), SolubleTowers.HasTensorProducts h
theorem frF : AdmissibleClasses.P.W.FieldClassClosure fun _ => True where
  cm _ _ _ := trivial
  anc K _ _ := by
    have := fd_cl UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0 K
    exact ⟨UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0, conjugateCompositum UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0 K, inferInstance, nf _, inferInstance, UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K, le_cl _ K, galOver_cl (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K),
      fun _ _ _ _ => trivial⟩
  rad K M _ _ h _ _ := by
    have := fd_cl K M
    exact ⟨conjugateCompositum K M, nf _, galOver_cl h, le_cl K M, fun _ _ _ => trivial⟩
theorem t4 (T : Three) (K : Fld) [NumberField K] (π : UC K) : CMBaseChange.IsTemperedAlmostEverywhere₃ {TotallyRealFunctoriality.ofUnitaryCusp π} → TotallyRealAndCMFunctoriality.Tempered π :=
  AdmissibleClasses.Q.classPropertyAscends_holds _ K (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K) (AdmissibleClasses.Q.admissibleFieldsInClass_holds UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0 ((SolubleTowers.twF.2.2.2.2.2.1 _).1 (.inl inferInstance))).2 (T.mix _ K (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K)).1 π
theorem fr (T : Three) : AdmissibleClasses.P.W.Fr fun _ => True :=
  { frF with
    tp := fun K _ _ => T.tp K
    t4 := fun K _ _ => t4 T K
    span := fun K _ _ => T.span K
    mix := fun K K' _ _ h _ _ => T.mix K K' h }
theorem cuspidalityCriterionFrame_all_fields (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (T : Three) : AdmissibleClasses.P.Y.CuspidalityCriterionFrame fun _ => True :=
  ⟨fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun K _ _ => T.tp K, fun K _ _ => t4 T K,
    fun K K' _ _ h _ _ => T.mix K K' h, fun K _ _ => AdmissibleClasses.P.W.tensorSphericalEverywhere_of_class hG (fr T) K trivial⟩
theorem md : AdmissibleClasses.P.Mod (fun _ _ => True) fun _ => True := fun _ _ _ _ _ _ _ => trivial
end FunctorialityAllFields.NumberFieldFrame
