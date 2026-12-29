import Aleph.«0.4.4.0.22.ControllerCategory»
import Aleph.«0.4.4.0.66.InterpreterBoundary»
import Aleph.«0.4.4.0.65.Initiality»
import Aleph.«0.4.4.0.55.19L57G1G1Class»

/-!
# Aleph.«0.4.4.0.151.InterpreterLimits»

AuthorityEffect: None.

Relocated from `0.2.4.0.3.InterpreterLimits.lean`.

Restates `fm/lean/AnomalonCosmos/U0/InterpreterLimits.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
This module is not imported from Aleph.lean. It imports pfp Derivation modules. Those modules declare the same Derivation names as Aleph.«0.1.3.0.1.DerivationBasic». The joint environment does not support that load. The declarations in this file stay.
-/

set_option autoImplicit false

namespace OmegaCodexEschaton.InterpreterLimits
open Represented Constitution

/-- Running the supplied kernel description through a whole event list
reproduces the operational replay. A list of events is supplied by the caller. -/
theorem coded_replay (events : List Event) (w : World) :
    events.foldl (interpStep kernelDesc) w = replay events w := by
  have law : interpStep kernelDesc = step := funext fun s => funext fun e => interp_describe s e
  rw [law]
  rfl

/-- Exactly one of the 64 declared descriptions passes the given audit. -/
theorem declared_class :
    allDescs.length = 64 ∧ allDescs.filter Initiality.compliantB = [kernelDesc] :=
  ⟨allDescs_length, Initiality.unique_compliant⟩

/-- Two total extensions agree with the interpreter on every represented code.
One uses the ordinary kernel at the extra code, the other escapes every
represented behaviour. The partial evaluator supplies a refusal there. -/
theorem extensions_disagree :
    ∃ I J : Option ConstitutionDesc → World → Event → World,
      (∀ d, I (some d) = interpStep d ∧ J (some d) = interpStep d) ∧
      I none = interpStep kernelDesc ∧ (∀ d, J none ≠ interpStep d) ∧
      I none ≠ J none ∧ (∀ w e, InterpreterBoundary.evalOpt none w e = none) := by
  obtain ⟨f, missed⟩ := InterpreterBoundary.family_missed
  obtain ⟨I, hi, ci⟩ := InterpreterBoundary.arbitrary_uncoded_assignment (interpStep kernelDesc)
  obtain ⟨J, hj, cj⟩ := InterpreterBoundary.arbitrary_uncoded_assignment f
  refine ⟨I, J, fun d => ⟨ci d, cj d⟩, hi, ?_, ?_, fun _ _ => rfl⟩
  · intro d
    rw [hj]
    exact missed d (allDescs_complete d)
  · rw [hi, hj]
    exact Ne.symm (missed kernelDesc (allDescs_complete kernelDesc))

/-- The represented tower supplies its scheduler and its singleton menu. -/
theorem scheduled_tower (k : Nat) :
    (nextFamily (genWorld k)).length = 1 ∧ (genWorld k).w.data.length = k+1 :=
  ⟨tower_driver_autonomy.2.2.2.1 k, gen_growth k⟩

open ControllerCategory PrimitivePassage

/-- Two strict simulations agree on reachable inputs and still differ as maps of controllers. -/
theorem reachable_agreement :
    ∃ u v : StrictSim fullCtrl noRefCtrl, u ≠ v ∧
      ∀ h, u.toSim.f (replayP h genesisP) = v.toSim.f (replayP h genesisP) := by
  obtain ⟨u,v,h⟩ := strict_not_unique
  exact ⟨u,v,h,strict_agree_on_reachable u v⟩

open LocalFiniteAlphabet

/-- Finite alphabets and unbounded chain lengths constrain the strategy class. -/
theorem finite_class {d : Nat} (S : LocalStrategy d) (k : Nat) (hf : FiniteDeclaration k S) :
    Fires S ∧ ¬ Clears S := by
  obtain ⟨fires, misses, _⟩ := G1Class.g1_class_exclusion S k hf
  exact ⟨fires, misses⟩

end OmegaCodexEschaton.InterpreterLimits

#print axioms OmegaCodexEschaton.InterpreterLimits.coded_replay
#print axioms OmegaCodexEschaton.InterpreterLimits.declared_class
#print axioms OmegaCodexEschaton.InterpreterLimits.extensions_disagree
#print axioms OmegaCodexEschaton.InterpreterLimits.scheduled_tower
#print axioms OmegaCodexEschaton.InterpreterLimits.reachable_agreement
#print axioms OmegaCodexEschaton.InterpreterLimits.finite_class
