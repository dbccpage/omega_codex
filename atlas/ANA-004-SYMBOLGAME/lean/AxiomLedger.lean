import DiscreteCochainRetractionAndInvolutions
import HostFixtures
import Rewriting
import Protocol
import Supplement
import SymbolGame
import OmegaEngine

/-!
# Axiom ledger

Prints what every theorem here rests on, as JSON. Regenerate, from this folder:

    lake env lean AxiomLedger.lean > ../code/axiom_ledger.json

It fails, and prints no ledger, if a supported theorem is missing or rests on
anything but Lean's three standard axioms.
-/

open Lean Meta Elab Command

namespace AxiomLedger

/-- The theorems the paper and `correspondence.json` rely on. -/
def supported : List Name := [
  ``SymbolGame001.LP.farkas,
  ``SymbolGame001.Graph.zero_cost_exact,
  ``SymbolGame001.Graph.phi_zero_iff_exact,
  ``SymbolGame001.Graph.phi_unique,
  ``SymbolGame001.Graph.weak_duality,
  ``SymbolGame001.Graph.balance_bridge,
  ``SymbolGame001.Graph.host_check_optimal,
  ``SymbolGame001.Graph.certificate_exists,
  ``SymbolGame001.Graph.phi_exists_unique,
  ``SymbolGame001.Host.assert_refused,
  ``SymbolGame001.Host.cut_not_worse,
  ``SymbolGame001.Host.history_kept,
  ``SymbolGame001.Host.run_sound,
  ``SymbolGame001.Host.two_moves_decide,
  ``SymbolGame001.Host.stepE_eq_step,
  ``SymbolGame001.Host.status_sound,
  ``SymbolGame001.Host.run_append,
  ``SymbolGame001.Host.refused_move_is_inert,
  ``Wire.parseRat_spelling,
  ``Wire.parseRat_injective,
  ``Wire.settle_eq]

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
def isNative (a : Name) : Bool := (a.toString.splitOn "._native.").length > 1

def names (xs : List Name) : Json := .arr ((xs.map toString).mergeSort.map Json.str).toArray

def sorted (o : List (String × Json)) : Json := .mkObj o

/-- One entry for a supported theorem. -/
def entry (n : Name) : CoreM Json := do
  let axs := (← collectAxioms n).toList
  let other := axs.filter fun a => !standard.contains a
  unless other.isEmpty do throwError "{n} rests on {other}"
  let some (.thmInfo _) := (← getEnv).find? n | throwError "{n} is not a theorem"
  return sorted [("theorem", toString n), ("standard_axioms", names axs), ("sorry", false),
    ("project_axioms", .arr #[]), ("native_evaluation", false)]

/-- Every theorem of a module, sorted by what it rests on. Names Lean generates
for its own use are left out. -/
def moduleRow (m : Name) : CoreM (String × Json) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? m | throwError "{m} is not imported"
  let mut total : Nat := 0
  let mut clean : Nat := 0
  let mut opened : List Name := []
  let mut inherited : List Name := []
  let mut native : List Name := []
  let mut project : List Name := []
  let mut declared : List Name := []
  let mut definitions : List Name := []
  for (n, c) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx && !n.isInternalDetail then
      let used := ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      match c with
      | .axiomInfo _ => if !isNative n then declared := n :: declared
      | .thmInfo _ =>
        let axs := (← collectAxioms n).toList
        total := total + 1
        if axs.contains ``sorryAx then
          if used.contains ``sorryAx then opened := n :: opened else inherited := n :: inherited
        else if axs.all standard.contains then clean := clean + 1
        if axs.any isNative then native := n :: native
        if axs.any fun a => !standard.contains a && !isNative a && a != ``sorryAx then project := n :: project
      | _ => if used.contains ``sorryAx then definitions := n :: definitions
  return (toString m, sorted [("theorems", total), ("standard_axioms_only", clean),
    ("unproved", names opened), ("resting_on_unproved", names inherited),
    ("definitions_left_open", names definitions), ("native_evaluation", names native),
    ("declared_axioms", names declared), ("resting_on_declared_axioms", names project)])

end AxiomLedger

open AxiomLedger in
run_cmd liftCoreM do
  let core ← [`DiscreteCochainRetractionAndInvolutions, `HostFixtures, `Rewriting].mapM moduleRow
  let legacy ← [`SymbolGame, `OmegaEngine, `Protocol, `Supplement].mapM moduleRow
  let rows ← supported.mapM entry
  IO.println (sorted [("schema", "sg.axiom_ledger/v1"), ("lean", versionString),
    ("supported", .arr rows.toArray), ("supported_modules", sorted core),
    ("other_modules", sorted legacy)]).pretty
