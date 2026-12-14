import Game.Levels.Induction.L01_Word
import Game.Levels.Induction.L02_Append
import Game.Levels.Induction.L03_Pow
import Game.Levels.Induction.L04_Sum
import Game.Levels.Induction.L05_Congr
import Game.Levels.Induction.L06_AllSites
import Game.Levels.Induction.L07_AllSquare
import Game.Levels.Induction.L08_FlipBack
import Game.Levels.Induction.L09_ProductStates
import Game.Levels.Induction.L10_GHZ

World "Induction"
Title "Induction World"

Introduction "
Chains of many sites and powers of an operator have the same structure: something is
built up one step at a time. Statements about them are proved by induction, the new tactic
of this world. Sums over an index are built in the same way; their rules are handed to you,
and two levels show how to calculate with them. The world ends with registers of any
number of qubits.

Here $A$ is a family of $D \\times D$ matrices, one matrix $A_s$ for each of $d$ values of an
index $s$.
"
