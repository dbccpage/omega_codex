import Game.Levels.Pauli
import Game.Levels.Logic
import Game.Levels.TwoQubit
import Game.Levels.Induction
import Game.Levels.MPS
import Game.Levels.MPS2
import Game.Levels.Circuit
import Game.Levels.Stabilizer
import Game.Levels.Channel
import Game.Levels.ManyQubit
import Game.Levels.Measurement
import Game.Levels.Probability

Title "Quantum Game"

Introduction "
# Quantum Game

Prove statements of quantum information in Lean, one step at a time.

You begin with a single qubit and four facts about the Pauli operators.
Everything else you derive yourself, and each result you prove becomes a tool
for the levels that follow.

No knowledge of Lean is assumed. Start with **Pauli World**.

**Where to go.** Pauli World, Logic World and Two-Qubit World are the trunk; play them in
that order. After Two-Qubit World five worlds open, and you may take them in any order:
Induction World, Quantum Circuit World, Stabilizer Code World, Quantum Channel World and
Measurement World. Matrix Product State World I needs Induction World, and Matrix Product State World II follows it. Repetition Code World
needs Induction World and Stabilizer Code World. Probability World needs Measurement World.

**Hints.** A new move is shown in full, with the exact line behind the button *Next hint*.
A move you have made before gets a pointer at most, and routine steps get none. The last
level of a world is left to you, with hidden pointers only at the decisive steps.

**If you know the earlier material.** The game opens a world only when the worlds before
it are finished. Under *Game Rules* in the menu you can change the setting from *regular*
to *relaxed* and enter any world. A level still uses results of earlier levels; you find
them in the list on the right.

**Work in progress.** The game is still being developed. Levels may be added, changed or
reordered, and the progress saved in your browser may then no longer match.
"

Conclusion "
You have completed every world that exists so far.
"

Info "
A game for the Lean Game Server on quantum information, matrix product states
and quantum error correction. Work in progress. The trunk: Pauli World, Logic World, Two-Qubit World, Induction World. Topic worlds: Matrix Product State World I and II, Quantum Circuit World, Stabilizer Code World, Quantum Channel World, Repetition Code World, Measurement World, Probability World.

## Acknowledgments

The game runs on the Lean Game Server, developed by Alexander Bentkamp, Jon Eugster and
Marcus Zibrowius. Its form follows the Natural Number Game of Kevin Buzzard and Mohammad
Pedramfar. The proofs are checked by Lean 4, and the rules of the game were compared with
complex matrices using Mathlib. The levels were designed by Erickson Tjoa and written with
Claude Code; independent reviews were made with Codex and Antigravity.

E.T. acknowledges support from the Alexander von Humboldt Foundation through the Humboldt
Research Fellowship. This work has been supported by Klaus Tschira Foundation.
"

Languages "en"
CaptionShort "Quantum information, one tactic at a time."
CaptionLong "Derive the algebra of qubits, tensor products, matrix product states and stabilizer codes from a handful of relations."
CoverImage "images/cover.png"


-- The repetition code continues the three-qubit code of Stabilizer Code World.
Dependency MPS → MPS2
Dependency Stabilizer → ManyQubit

-- Probability World continues Measurement World.
Dependency Measurement → Probability

MakeGame
