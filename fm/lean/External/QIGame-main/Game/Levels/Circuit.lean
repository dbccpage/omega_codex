import Game.Levels.Circuit.L01_Table
import Game.Levels.Circuit.L03_Square
import Game.Levels.Circuit.L04_FlipSpreads
import Game.Levels.Circuit.L05_Superposition
import Game.Levels.Circuit.L06_BellPrep
import Game.Levels.Circuit.L07_UndoTwo
import Game.Levels.Circuit.L08_Backwards
import Game.Levels.Circuit.L09_Conjugate
import Game.Levels.Circuit.L10_Dense

World "Circuit"
Title "Quantum Circuit World"

Introduction "
A quantum circuit is a product of gates. In this world you meet the gate that makes two
qubits interact, the controlled-NOT, and work out what it does: to states, to itself, and
to the Pauli operators that pass through it. With one Hadamard in front it prepares the
Bell state, and the world ends with a small protocol in which a bit is sent through that
state and read out again.

Operators act from right to left: in $AB$ the operator $B$ acts first.
"
