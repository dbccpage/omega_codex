import Gln.Functoriality.ClassesOfFields.ProductsInGaloisExtensions
import Gln.Functoriality.AdmissibleClasses.TensorProducts.Descent
import Gln.Functoriality.AdmissibleClasses.IteratedClass.ClosureProperties
import Gln.Functoriality.AdmissibleClasses.ExactLayer.Main
import Gln.Functoriality.AdmissibleClasses.CuspidalityCriteria.Main
open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinSoluble.H
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)

structure Cls (𝒞 : Fld → Prop) : Prop where
  cm : ∀ (k : Fld) [NumberField k], IsTotallyReal k ∨ IsCMField k → 𝒞 k
  gal : ∀ E N : Fld, SolStep E N → GalOver Q0 N → 𝒞 E
  up : ∀ (k K : Fld) [NumberField k] (n : ℕ), 𝒞 k → SolubleTowers.PrimeCyclicTowerLe n k K → 𝒞 K
  mid : ∀ (k E N : Fld) [NumberField k] [NumberField E], 𝒞 k → SolStep k N → k ≤ E → E ≤ N → 𝒞 E
  join : ∀ (k K : Fld) [NumberField k] [NumberField K], 𝒞 k → 𝒞 K → 𝒞 (k ⊔ K)
  mix : ∀ (k K : Fld) [NumberField k] [NumberField K], k ≤ K → 𝒞 k → 𝒞 K → AdmissibleClasses.Q.Tr k K

namespace Cls

theorem isTotallyReal_rat : IsTotallyReal Q0 := .ofRingEquiv (IntermediateField.botEquiv ℚ Qb).symm.toRingEquiv
theorem admissible_rat₂ : SolubleTowers.Adm Q0 := (SolubleTowers.twF.2.2.2.2.2.1 Q0).1 (.inl isTotallyReal_rat)
theorem exactTransferInputs_holds : AdmissibleField.Prerequisites₂ := AdmissibleField.prerequisites_holds ModusPonensForm.ga1

variable {𝒞 : Fld → Prop} (c : Cls 𝒞) (K : Fld) [NumberField K]
include c

theorem closure : ∃ (N : Fld) (_ : NumberField N), K ≤ N ∧ 𝒞 N ∧ ∀ k ≤ N, GalOver k N := by
  obtain ⟨N, f, le, nr⟩ := exists_normal K
  have s := (SolubleTowers.twF.2.2.2.1 Q0 Q0 N f (rationals_le N) AdmissibleClasses.Q.solQ.1).1
  rw [sup_eq_right.2 (rationals_le N)] at s
  exact ⟨N, CharactersWithLocalConditions.nf N, le, c.gal N N s ⟨rationals_le N, fun g _ => nr g⟩, fun k h => ⟨h, fun g _ => nr g⟩⟩

theorem trQ (a : 𝒞 K) : AdmissibleClasses.Q.Tr Q0 K := c.mix Q0 K (rationals_le K) (c.cm Q0 (.inl isTotallyReal_rat)) a

theorem tp (a : 𝒞 K) : ∃ (F : Fld) (_ : NumberField F) (h : F ≤ K), SolubleTowers.HasTensorProducts h := by
  obtain ⟨N, _, le, aN, g⟩ := c.closure K
  have t3 := AdmissibleClasses.Q.p2.2.2.1 Q0 (AdmissibleClasses.Q.admissibleFieldsInClass_holds Q0 admissible_rat₂).1
  refine ⟨Q0, inferInstance, rationals_le K, AdmissibleClasses.T.tensorProduct_descent (F := Q0) (k := Q0) (M := N) ⟨le_rfl, rationals_le K, le, g _ (rationals_le N),
    exactTransferInputs_holds.second_assembled_auxiliary_statement Q0 Q0 le_rfl isTotallyReal_rat ⟨le_rfl, Q0, le_rfl, AdmissibleClasses.Q.solQ.1⟩, t3, ?_, c.trQ K a, c.mix K N le a aN⟩⟩
  exact Up.exists_product_of_exact_transfers (g _ (rationals_le N)) (c.trQ N aN).1 (fun A => (AdmissibleClasses.T.baseChange_of_isobaric_sums (rationals_le N) (c.trQ N aN).2 A).imp fun _ h => h.1)
    fun X Y uX uY => ((AdmissibleClasses.P.classProperties_admissible ModusPonensForm.ga1).tensorIsobaric Q0 admissible_rat₂ X Y uX uY).imp fun B h => t3 X Y B uX uY h.2

theorem t4 (a : 𝒞 K) (π : UC K) : CMBaseChange.IsTemperedAlmostEverywhere₃ {TotallyRealFunctoriality.ofUnitaryCusp π} → TotallyRealAndCMFunctoriality.Tempered π :=
  AdmissibleClasses.Q.classPropertyAscends_holds Q0 K (rationals_le K) (AdmissibleClasses.Q.admissibleFieldsInClass_holds Q0 admissible_rat₂).2 (c.trQ K a).1 π

theorem artin (a : 𝒞 K) : AdmissibleClasses.D.SolubleImageMatching.SolubleArtinOverField K := fun n ρ fl sol => by
  obtain ⟨M, le, f, e⟩ := SolubleTowers.SolubleArtinAutomorphy.ker_fld ρ fl
  have := CharactersWithLocalConditions.nf M
  have s := SolubleTowers.SolubleArtinAutomorphy.sol_step le f e sol
  exact AdmissibleClasses.P.ExactLifts₂.mtL exactTransferInputs_holds (WeilDeligneTheory.SolStep.galOver s) (fun E _ l l' => (c.mix K E l a (c.mid K E M a s l l')).1) ρ fun g m => e.le m

theorem fr : AdmissibleClasses.P.W.Fr 𝒞 where
  cm k _ h := c.cm k (.inr h)
  anc K _ _ := by
    obtain ⟨N, _, le, aN, g⟩ := c.closure K
    exact ⟨Q0, N, inferInstance, ‹_›, isTotallyReal_rat, rationals_le K, le, g _ (rationals_le N), fun k _ h _ => c.join N k aN (c.cm k (.inr h))⟩
  rad K M _ _ h _ _ := by
    obtain ⟨N, _, le, -, g⟩ := c.closure M
    exact ⟨N, ‹_›, g K (h.trans le), le, fun E _ s => c.gal E N s (g _ (rationals_le N))⟩
  tp := c.tp
  t4 := c.t4
  span K _ a := AdmissibleClasses.D.SolubleImageMatching.span exactTransferInputs_holds.I exactTransferInputs_holds.art exactTransferInputs_holds.xH exactTransferInputs_holds.globL (c.artin K a)
  mix := c.mix

theorem class_conditions_hold : AdmissibleClasses.P.MainClauseHypotheses 𝒞 := AdmissibleClasses.P.W.exactLiftPropertiesOfFrame_holds ModusPonensForm.ga1 𝒞 c.fr

theorem cuspidalityCriterionFrame_holds : AdmissibleClasses.P.Y.CuspidalityCriterionFrame 𝒞 := ⟨c.cm, c.up, c.join, c.tp, c.t4, c.mix, AdmissibleClasses.P.W.tensorSphericalEverywhere_of_class ModusPonensForm.ga1 c.fr⟩

end Cls
end ArtinSoluble.H
