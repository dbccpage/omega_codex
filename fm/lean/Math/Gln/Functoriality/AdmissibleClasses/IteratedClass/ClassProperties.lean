import Gln.Functoriality.AdmissibleClasses.IteratedClass.SolubleMatching
import Gln.Functoriality.AdmissibleClasses.ExactLifts.Statement
open NumberField Filter
open scoped Classical
noncomputable section
namespace AdmissibleClasses.D
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem iteratedClass_properties_of_exact_lifts (up : Q.Up Q.IsRestrictedIterationField) (sp : Q.LocalSpanOnClass) (xv : Q.RealizationComparisonOnClass) (tp : Q.ExactTensorProductOnClass) (xc : Q.ExactCyclicLiftOnClass) (de : Q.DelG) : E.Cls Q.IsRestrictedIterationField := by
  refine ⟨up, fun k _ p => tp k p.1, fun k _ p => sp k p.1, fun k _ p => xv k p.1,
    fun k k' _ _ d s σ η C hd p => xc k k' d s σ η C hd p.1, fun k _ p σ u ⟨v, cu⟩ => ?_⟩
  have ae : CMBaseChange.IsTemperedAlmostEverywhere₃ {σ} := de k p.1 σ u ⟨v, fun c hc => by
    rw [cu.supp, Multiset.mem_singleton] at hc
    rw [hc]
    exact AutomorphicTensorProduct.cc_unit u v⟩
  exact (p.2 ⟨σ.1, σ.2, u⟩ ae).1
theorem iteratedClass_properties_of_ascent (ac : Q.ACa) (ug : Q.Up Q.IsIterationField) (tw : Q.WeakTensorProductOnClass) (ar : Q.SolubleArtinOnClass) (up : Q.Up Q.IsRestrictedIterationField) (de : Q.DelG) : E.Cls Q.IsRestrictedIterationField :=
  have h := tP2 ac ug tw ar
  iteratedClass_properties_of_exact_lifts up h.1 h.2.1 h.2.2.2.1 h.2.2.2.2 de
end AdmissibleClasses.D
