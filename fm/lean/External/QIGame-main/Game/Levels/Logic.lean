import Game.Levels.Logic.L01_At
import Game.Levels.Logic.L02_BothSides
import Game.Levels.Logic.L03_Intro
import Game.Levels.Logic.L04_Apply
import Game.Levels.Logic.L05_Forall
import Game.Levels.Logic.L06_States
import Game.Levels.Logic.L07_And
import Game.Levels.Logic.L08_Cases
import Game.Levels.Logic.L09_Define
import Game.Levels.Logic.L10_Syndrome

World "Logic"
Title "Logic World"

Introduction "
So far every goal was an equation and every step a rewrite. Physics is full of statements
of another shape: *if* two operators commute, *then* …; *for every* state …; *there is* an
inverse. In this world you learn how Lean writes such statements and the moves that prove
them: `exact`, `intro`, `apply`, `constructor`, `cases` and `use`.

The world ends with the principle behind quantum error correction: an error that
anticommutes with a stabilizer flips its eigenvalue.
"
