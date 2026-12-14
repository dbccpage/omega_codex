import Game.Levels.MPS2.L01_OneQubit
import Game.Levels.MPS2.L02_SameEnds
import Game.Levels.MPS2.L03_DifferentEnds
import Game.Levels.MPS2.L04_OneMore
import Game.Levels.MPS2.L05_Boundary
import Game.Levels.MPS2.L06_Ring
import Game.Levels.MPS2.L07_GHZ

World "MPS2"
Title "Matrix Product State World II"

Introduction "
Matrix Product State World I computed single amplitudes of a matrix product state on a ring,
and the squared norm of the state. This world builds the state itself.

It defines the vector of a matrix product state of qubits in the register of Induction
World, and you prove that the GHZ tensor of World I on a ring gives $|00\\cdots0\\rangle + |11\\cdots1\\rangle$: the
GHZ state, up to its normalisation. The world ends with the symmetry of that state under a
flip of every qubit.
"
