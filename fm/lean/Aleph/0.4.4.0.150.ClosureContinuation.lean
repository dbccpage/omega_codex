import Aleph.«0.2.4.0.20.ThreePointMapInvalidation»
import Aleph.«0.4.4.0.104.QuotientRetention»
import Aleph.«0.4.4.0.115.ResidualClosure»

/-!
# Aleph.«0.4.4.0.150.ClosureContinuation»

AuthorityEffect: None.

Relocated from `0.2.4.0.1.ClosureContinuation.lean`.

Restates `fm/lean/AnomalonCosmos/U0/ClosureContinuation.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
This module is not imported from Aleph.lean. It imports pfp Derivation modules. Those modules declare the same Derivation names as Aleph.«0.1.3.0.1.DerivationBasic». The joint environment does not support that load. The declarations in this file stay.
-/

/-! The three-point counterexample at the sealed quotient and closure interfaces. -/
set_option autoImplicit false
namespace OmegaCodexEschaton.ClosureContinuation
open DiffInterface DiffInterface.ThreePoint
open Compression PresentationRelativity ClosureSymmetry

/-- Restoring all distinctions on the original three points preserves the old maps. -/
def repaired : ClosureStep S G where
  D := C.D
  demands_active := C.demands_active
  demand_offdiag := C.demand_offdiag
  map_saturated := C.map_saturated
  obs' := kernelObs (fun x : Fin 3 => x.val)
  refines := fun _ _ _ => rfl
  discharges := by
    intro x y _ hne h
    exact hne (Fin.ext h)

theorem repair_carries_list : ∃ H : StageMaps repaired.apply, H.maps = G.maps := by
  apply (ClosureStep.preservesMaps_iff_exists_stageMaps repaired).mp
  intro f _ x y _ _ h
  exact congrArg Fin.val (congrArg f (Fin.ext h))

theorem repair_splits_old_class :
    ¬ Function.Injective (QuotientRetention.collapseMap
      (fine := obsSetoid repaired.obs') (coarse := obsSetoid C.obs')
      ⟨fun {_ _} same => congrArg newView (Fin.ext same)⟩) :=
  QuotientRetention.failed_identification_makes_collapse_noninjective _
    (x := (0 : Fin 3)) (y := (1 : Fin 3)) (by rfl) (by change ¬ ((0 : Nat) = 1); decide)

/-- On the represented list these reports are exactly the seed's view before and after g. -/
def face (n : Nat) : Nat := newView (Fin.ofNat 3 n)
def moved (n : Nat) : Nat := newView (g (Fin.ofNat 3 n))
def domain : List Nat := [0, 1, 2]

def failedPair : DirectionalResidual domain face moved :=
  ⟨0, 1, by decide, by decide, rfl, by decide⟩

theorem symmetry_break : Nonempty (InternalSymmetryBreak domain face moved) :=
  (closure_failure_iff_internal_symmetry_break domain face moved).mp
    (residual_refutes_factorization failedPair)

theorem repair_closes_current :
    classCount domain [face] < classCount domain [id] ∧
      ¬ Nonempty (DirectionalResidual domain id moved) ∧
      ¬ Nonempty (InternalSymmetryBreak domain id moved) := by
  obtain ⟨b⟩ := symmetry_break
  have carriesFace : FactorsOn domain id face := ⟨face, fun _ _ => rfl⟩
  have carriesMoved : FactorsOn domain id moved := ⟨moved, fun _ _ => rfl⟩
  exact (ResidualClosure.common_refinement_closes_current_obstruction
    b carriesFace carriesMoved).2.2

/-- Extending the carrier with the same offending old observations and old
action on the witness still violates map preservation, even with new points. -/
theorem transported_pair_blocks {Y : Type} {R : Type} (O : DiffObs Y R)
    (embed : Fin 3 → Y) (act : Y → Y) (live : Y → Prop)
    (live0 : live (embed 0)) (live1 : live (embed 1))
    (zero01 : ZeroRel O (embed 0) (embed 1))
    (apart02 : ¬ ZeroRel O (embed 0) (embed 2))
    (at0 : act (embed 0) = embed (g 0)) (at1 : act (embed 1) = embed (g 1)) :
    ¬ ∀ a b, live a → live b → ZeroRel O a b → ZeroRel O (act a) (act b) := by
  intro preserves
  have joined := preserves _ _ live0 live1 zero01
  rw [at0, at1] at joined
  exact apart02 joined

#print axioms repaired
#print axioms repair_carries_list
#print axioms repair_splits_old_class
#print axioms face
#print axioms moved
#print axioms domain
#print axioms failedPair
#print axioms symmetry_break
#print axioms repair_closes_current
#print axioms transported_pair_blocks

end OmegaCodexEschaton.ClosureContinuation
