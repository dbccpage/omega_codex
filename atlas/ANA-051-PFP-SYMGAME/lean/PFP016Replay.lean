import PFP016FutureFaithfulness
import SymbolGame
import OmegaEngine

/- A request is either a merge or a proposed distinguishing word.
Malformed text refuses before the check. The action table and report
are explicit inputs. AuthorityEffect: None. -/
namespace OmegaEngine.HostReplay
open Aleph.Discovery.Pfp SymbolGame.Packets

variable {m : Nat} {L W : Type} [DecidableEq L] [DecidableEq W]
  (T : FutureTable (Fin m) Payload L) (q : Fin m → W)

def futureGate (labels : Refines q T.label) :
    Pipeline (Fin m × Fin m) (Option (List Payload)) (Option String)
      (fun p w => match w with
        | none => FutureEq T q p.1 p.2
        | some a => futureProfile T q p.1 a ≠ futureProfile T q p.2 a) where
  decode
    | none => some none
    | some s => (readWord s).map some
  check p
    | none => sameFuture T q p.1 p.2
    | some w => decide (futureProfile T q p.1 w ≠ futureProfile T q p.2 w)
  sound p w h := by
    cases w with
    | none => exact (sameFuture_iff T q labels _ _).mp h
    | some _ => exact of_decide_eq_true h

theorem word_replay (labels : Refines q T.label) (p : Fin m × Fin m) (w : List Payload) :
    ((futureGate T q labels).decode (some (wordWire w))).map
      ((futureGate T q labels).check p) = some true ↔
    futureProfile T q p.1 w ≠ futureProfile T q p.2 w := by
  simp [futureGate, word_roundtrip]

end OmegaEngine.HostReplay
#print axioms OmegaEngine.HostReplay.futureGate
#print axioms OmegaEngine.HostReplay.word_replay
