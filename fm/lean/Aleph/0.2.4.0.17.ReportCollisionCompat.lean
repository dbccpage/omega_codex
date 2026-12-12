import Aleph.«0.2.4.0.16.ReportCollision»
import Derivation.SeparationCapacity

/-!
# Aleph.«0.2.4.0.17.ReportCollisionCompat»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/ReportCollisionCompat.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
This module is not imported from Aleph.lean. It imports pfp Derivation modules. Those modules declare the same Derivation names as Aleph.«0.0.2.3.3.DerivationBasic». The joint environment does not support that load. The declarations in this file stay.
-/

set_option autoImplicit false
namespace OmegaCodexEschaton.ReportCollisionCompat

open OmegaCodexEschaton.ReportCollision
open OmegaCodex.MirrorNonIdentification (Decodes)

def once : List Refusal.REvent := [.admitTok 0]
def twice : List Refusal.REvent := [.admitTok 0, .admitTok 0]

theorem silent_cannot_count :
    ¬ ∃ decoder : Refusal.RState → Nat, ∀ h : List Refusal.REvent,
      h.length = decoder (Refusal.replayR .silent h) :=
  no_decoder_of_collision (Refusal.replayR .silent) List.length twice once
    RefusalFrontier.histories_collapse (by decide)

theorem silent_pair_has_no_decoder :
    ¬ Decodes (twoReports (Refusal.replayR .silent once) (Refusal.replayR .silent twice)) :=
  fun h => (pair_decoder _ _).mp h RefusalFrontier.histories_collapse.symm

theorem counted_pair_has_decoder :
    Decodes (twoReports (Refusal.replayR .fact once) (Refusal.replayR .fact twice)) :=
  (pair_decoder _ _).mpr (by decide)

theorem sealed_radius_one_collision :
    Generator.profile2 (RefusalFrontier.reflState 5) 2 =
        Generator.profile2 (RefusalFrontier.reflState 5) 3 ∧
    SeparationCapacity.profileD 5 2 1 = SeparationCapacity.profileD 5 3 1 :=
  ⟨Generator.depth2_obstruction_n5.1, SeparationCapacity.radius_one_agrees_with_sealed_depth2_n5.2.1⟩

/-- Quantification over the represented chain excludes off-chain decoder failures. -/
theorem depth_cannot_recover_position (d n : Nat) (hn : 2*d + 3 ≤ n) :
    ¬ ∃ decode : List (Bool × Bool × Bool) → Nat, ∀ i : Fin (n+1),
      i.val = decode (SeparationCapacity.profileD n i.val d) := by
  obtain ⟨i, j, ne, _, hi, _, hj, same⟩ := SeparationCapacity.depth_d_obstruction d n hn
  exact no_decoder_of_collision (fun k : Fin (n+1) => SeparationCapacity.profileD n k.val d)
    (fun k => k.val) ⟨i, by omega⟩ ⟨j, by omega⟩ same ne

#print axioms once
#print axioms twice
#print axioms silent_cannot_count
#print axioms silent_pair_has_no_decoder
#print axioms counted_pair_has_decoder
#print axioms sealed_radius_one_collision
#print axioms depth_cannot_recover_position

end OmegaCodexEschaton.ReportCollisionCompat
