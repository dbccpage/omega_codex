import Game.Levels.ManyQubit.L01_Site
import Game.Levels.ManyQubit.L02_FarCommute
import Game.Levels.ManyQubit.L03_SameSite
import Game.Levels.ManyQubit.L04_CheckAnti
import Game.Levels.ManyQubit.L05_PhaseFlip
import Game.Levels.ManyQubit.L07_Syndrome
import Game.Levels.ManyQubit.L08_GHZ
import Game.Levels.ManyQubit.L09_FlipAll
import Game.Levels.ManyQubit.L10_LogicalX

World "ManyQubit"
Title "Repetition Code World"

Introduction "
Stabilizer Code World protected one qubit against a bit flip with three qubits and two
checks. This world carries that construction to a chain of $n + 1$ qubits: the repetition
code, whose $n$ checks compare neighbouring qubits. One qubit has no check. Two qubits
detect a single bit flip without saying where it is. With three or more, a single flip is
located and can be undone; a chain of $n + 1$ qubits corrects up to $n/2$ flips, rounded
down. (These counts are said in words. The levels prove the relations they rest on.)

It needs one new object. Induction World ended with a register of $n + 1$ qubits and with
operators that act on every qubit; the code needs an operator that acts on one chosen
qubit. Levels 1 to 3 introduce it. Levels 4 to 9 build the code, and point back to
the levels of Stabilizer Code World that they carry to any length.

The qubits of the register are numbered $0, 1, \\ldots, n$ from the left, so $n$ is the number of
the last one. Statements in this world hold for every $n$.
"
