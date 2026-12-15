import Game.Levels.Stabilizer.L01_Checks
import Game.Levels.Stabilizer.L02_CodeStates
import Game.Levels.Stabilizer.L03_Subspace
import Game.Levels.Stabilizer.L04_ErrorChecks
import Game.Levels.Stabilizer.L06_CommFixed
import Game.Levels.Stabilizer.L07_Syndrome
import Game.Levels.Stabilizer.L08_Recover
import Game.Levels.Stabilizer.L09_LogicalChecks
import Game.Levels.Stabilizer.L10_LogicalX

World "Stabilizer"
Title "Stabilizer Code World"

Introduction "
An unknown quantum state cannot be copied, and measuring it can disturb it. Errors can be corrected
all the same. The idea is to store one qubit in several, and to measure only operators
that say *where* something went wrong and nothing about *what* is stored.

In this world you work through the smallest example, the three-qubit code against bit
flips. Its two checks are $Z \\otimes Z \\otimes 1$ and $1 \\otimes Z \\otimes Z$. You show that they commute, verify
that they fix the states of the code, compute the syndrome of an error and undo the
error, and at the end supply the operator that acts as $X$ on the stored qubit.

You need no new rule. A tensor product of three factors is a tensor product of two, one of
which is itself a tensor product.
"
