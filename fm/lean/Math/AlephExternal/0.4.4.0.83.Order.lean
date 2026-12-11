import AlephExternal.«0.4.4.0.92.Paths»

/-!
# AlephExternal.«0.4.4.0.83.Order»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/Order.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/- Imported so that this repository carries its own Lean evidence.
   Original sha256: 896d39250d40cafc6981b9d2fec0bdedd51b2940906537bed73a823ea7520943 (bytes as found)
   Imported on    : 2026-10-22
   Module         : Imported.GenesisOngoing.Twentieth.Order
   Changes        : local import lines rewritten to the Imported namespace; line endings normalised to LF;
                    no declaration, proof or comment of the original was edited.
                    Port notes (version drift): none.
   AuthorityEffect: None. -/

/-!
# The round counts changes

Removing `arb` is one change and adds fewer assertions than it removes.
Reaching the one-term state takes a further identification. That state adds
still less, and it is reached later. The number of terms and assertions added
is not the round.
-/

namespace Seed.Twentieth

open Seed

/-- Terms and assertions added to what is given, as a difference of sizes. -/
def addedCount (s : St) : Int :=
  (s.T.card + s.A.card : Int) - (givenA.T.card + givenA.A.card : Int)

/-- What is given with `arb` removed. -/
def cleared : St := ⟨{0, 1}, ∅, 0, 1⟩

theorem remove_eq_cleared : givenA.remove (0, 1) = cleared := by decide

theorem cleared_step : Step givenA cleared :=
  remove_eq_cleared ▸ Step.remove givenA (0, 1) (by decide)

theorem reach_cleared : Reach givenA cleared 1 :=
  Reach.step (Reach.refl givenA) cleared_step

theorem added_oneTerm : addedCount oneTerm = -2 := by decide

theorem added_cleared : addedCount cleared = -1 := by decide

/-- Fewer additions, and more changes. -/
theorem additions_diverge :
    addedCount oneTerm < addedCount cleared ∧ Reach givenA cleared 1 ∧ Reach givenA oneTerm 2 := by
  refine ⟨?_, reach_cleared, givenA_to_oneTerm⟩
  rw [added_oneTerm, added_cleared]
  omega

end Seed.Twentieth
