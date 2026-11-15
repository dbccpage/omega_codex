import CollisionRecovery
namespace LggrCollisionOracle
open WitnessedDifference.FiberMinimaxAcceptor
 def digit (code base k : Nat) := (code / base^k)%base
 def run : IO Unit := do
  for pc in List.range 27 do
   for qc in List.range 8 do
    for ec in List.range 8 do
     let p := fun i : Fin 3 => digit pc 3 i.val
     let q := fun i : Fin 3 => digit qc 2 i.val
     let e := fun r : Nat => digit ec 2 r
     for i in List.finRange 3 do
      for j in List.finRange 3 do
       letI : Decidable (LggrVII.IsCollision p q i j) := inferInstanceAs (Decidable (p i = p j ∧ q i ≠ q j))
       let src := decide (LggrVII.IsCollision p q i j)
       letI : Decidable (WitnessedDifference.ComponentReports.Collision p q) := inferInstanceAs (Decidable (∃ x : Fin 3, ∃ y : Fin 3, p x = p y ∧ q x ≠ q y))
       let canonical := decide (WitnessedDifference.ComponentReports.Collision p q)
       let err := LggrVIII.statePredictionError p q e i + LggrVIII.statePredictionError p q e j
       let hit := Hit q (fun z => e (p z)) (i,j)
       IO.println s!"{pc} {qc} {ec} {i.val} {j.val} {src} {canonical} {err} {hit}"
#eval run
end LggrCollisionOracle
