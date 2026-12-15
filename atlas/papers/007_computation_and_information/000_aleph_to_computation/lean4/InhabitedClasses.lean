import FromU0ToComputation.BoundaryProjectionBridge
open FromU0ToComputation.BoundaryProjectionBridge

theorem extra_class_changes_unweighted_count :
    let schedules : List Bool := [false]
    let listed : List Bool := [false, true]
    let endpoint : Bool → Unit := fun _ => ()
    listed.Nodup ∧ (∀ e ∈ schedules, e ∈ listed) ∧
    pushforward natAddMonoid schedules endpoint (fun _ => 1) () = 1 ∧
    pushforward natAddMonoid listed endpoint (pushforward natAddMonoid schedules id (fun _ => 1)) () = 1 ∧
    pushforward natAddMonoid listed endpoint (fun _ => 1) () = 2 := by
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  intro e he
  cases e <;> simp_all

#print axioms extra_class_changes_unweighted_count
