/-
Recomposed into Aleph (Slice C, AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Relativity/PatchInterval.lean at dbccpage/omega_codex pin 5eb6fab6adefea30ec142e2a336baf157911a226.
Mechanical changes only: this banner and import rewriting to Aleph.Sciences.* where applicable.
-/
import Aleph.Sciences.Relativity.HappyMincut
open BlackHoles.HappyMincut
#eval allIntervals380.find? (fun p => intervalEntropy p.1 p.2 != intervalMincut p.1 p.2)
#eval (allIntervals380.find? (fun p => intervalEntropy p.1 p.2 != intervalMincut p.1 p.2)).map fun p => (intervalEntropy p.1 p.2, intervalMincut p.1 p.2)