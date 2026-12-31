import ProtectedRepairCuts
import GeneralRepairAndGames

set_option autoImplicit false

/-!
# The two developments of protected repair and capability cuts, joined

AuthorityEffect: None.

`GeneralRepairAndGames.lean` states directed protected repair without Mathlib.
`ProtectedRepairCuts.lean` (namespace `DirectedProtectedRepair`) states it with Mathlib sets.
This file proves how the definitions correspond and derives the Mathlib-side theorems from the
core ones. The core theorem occurs in each derivation.

How the definitions correspond:

* equal by definition: `ProtectedClosed`, `NegativeObstruction`, `ExistingObstruction`,
  `EnabledTransition`, `CapabilityCut`, `HitsAllExistingCuts`;
* proved equivalent or equal: `ProtectedPath` (two inductive types) and hence `ProtectedRepair`,
  `ProtectedReachableSet`, `ProtectedAvoidSet` and the three multi-start obligations.

Terms. The core theorems are stated for state and capability types in the lowest universe
(`Type`), so every result here is for those. The Mathlib-side theorems are universe polymorphic;
larger universes are not reached from the core.

Not covered: `finite_capability_universe_is_finite` has no core counterpart. The core
countermodels on multi-start obligations, `protectedPath_trans` and the finite graph equivalence
are not carried over.
`everyInitialReachesEveryTarget_iff_cuts_from_core` is a core theorem carried over that
`ProtectedRepairCuts.lean` does not state.
-/

namespace CoreRepairCutsBridge

namespace G
export AnomalonV000.GeneralRepairAndGames (ProtectedPath ProtectedRepair ProtectedClosed
  NegativeObstruction ProtectedReachableSet ProtectedAvoidSet protectedPath_source_mem
  protectedPath_target_mem protectedPath_append protectedPath_prepend protectedPath_mono
  protectedRepair_initial_mem protectedPath_preserves_closed
  protectedRepair_failure_iff_obstruction protectedRepair_failure_iff_unprotected_or_obstruction
  unconditional_failure_iff_counterexample reachable_set_is_least protected_avoid_set_is_greatest
  negative_obstruction_iff_between_extrema failure_iff_nonempty_obstruction_interval
  EnabledTransition ExistingObstruction CapabilityCut HitsAllExistingCuts enabledTransition_mono
  protectedRepair_mono hitsAllExistingCuts_mono existingObstruction_closed_when_cut_missed
  enabledRepair_iff_hitsAllExistingCuts enabledRepair_iff_protected_and_hitsAll
  empty_capability_cut_blocks_all_acquisitions empty_capability_cut_blocks_full_menu
  protectedRepair_singleton_iff_path ExistsInitialTargetRepair EveryInitialHasTargetRepair
  EveryInitialReachesEveryTarget existsInitialTargetRepair_iff_cuts
  everyInitialHasTargetRepair_iff_cuts everyInitialReachesEveryTarget_iff_cuts)
end G

namespace M
export DirectedProtectedRepair (ProtectedPath ProtectedRepair ProtectedClosed NegativeObstruction
  ProtectedReachableSet ProtectedAvoidSet EnabledTransition ExistingObstruction CapabilityCut
  HitsAllExistingCuts ExistsInitialTargetRepair EveryInitialHasTargetRepair
  EveryInitialReachesEveryTarget counterP counterT counterE)
end M

variable {X A : Type}

/-! ## Definitions -/

theorem path_iff (E : X → X → Prop) (P : Set X) (x y : X) :
    M.ProtectedPath E P x y ↔ G.ProtectedPath E P x y := by
  constructor
  · intro h
    induction h with
    | refl hx => exact .refl hx
    | tail _ e hy hz ih => exact .tail ih e hy hz
  · intro h
    induction h with
    | refl hx => exact .refl hx
    | tail _ e hy hz ih => exact .tail ih e hy hz

theorem repair_iff (E : X → X → Prop) (P T : Set X) (s : X) :
    M.ProtectedRepair E P T s ↔ G.ProtectedRepair E P T s :=
  exists_congr fun _ => and_congr Iff.rfl (path_iff E P _ _)

theorem closed_iff (E : X → X → Prop) (P I : Set X) :
    M.ProtectedClosed E P I ↔ G.ProtectedClosed E P I := Iff.rfl

theorem obstruction_iff (E : X → X → Prop) (P T : Set X) (s : X) (I : Set X) :
    M.NegativeObstruction E P T s I ↔ G.NegativeObstruction E P T s I := Iff.rfl

theorem reachableSet_eq (E : X → X → Prop) (P : Set X) (s : X) :
    M.ProtectedReachableSet E P s = G.ProtectedReachableSet E P s :=
  funext fun x => propext (path_iff E P s x)

theorem avoidSet_eq (E : X → X → Prop) (P T : Set X) :
    M.ProtectedAvoidSet E P T = G.ProtectedAvoidSet E P T :=
  funext fun x => propext <| and_congr Iff.rfl <| forall_congr' fun t =>
    imp_congr Iff.rfl (not_congr (path_iff E P x t))

theorem enabledTransition_eq (E0 : X → X → Prop) (Ecap : A → X → X → Prop) (B : Set A) :
    M.EnabledTransition E0 Ecap B = G.EnabledTransition E0 Ecap B := rfl

theorem capabilityCut_eq (Ecap : A → X → X → Prop) (P I : Set X) :
    M.CapabilityCut Ecap P I = G.CapabilityCut Ecap P I := rfl

theorem hitsAllExistingCuts_iff (E0 : X → X → Prop) (Ecap : A → X → X → Prop) (B : Set A)
    (P T : Set X) (s : X) :
    M.HitsAllExistingCuts E0 Ecap B P T s ↔ G.HitsAllExistingCuts E0 Ecap B P T s := Iff.rfl

/-! ## Paths -/

theorem protectedPath_source_mem_from_core {E : X → X → Prop} {P : Set X} {x y : X}
    (h : M.ProtectedPath E P x y) : x ∈ P :=
  G.protectedPath_source_mem ((path_iff E P x y).1 h)

theorem protectedPath_target_mem_from_core {E : X → X → Prop} {P : Set X} {x y : X}
    (h : M.ProtectedPath E P x y) : y ∈ P :=
  G.protectedPath_target_mem ((path_iff E P x y).1 h)

theorem protectedPath_append_from_core {E : X → X → Prop} {P : Set X} {x y z : X}
    (h : M.ProtectedPath E P x y) (hyz : E y z) (hz : z ∈ P) : M.ProtectedPath E P x z :=
  (path_iff E P x z).2 (G.protectedPath_append ((path_iff E P x y).1 h) hyz hz)

theorem protectedPath_prepend_from_core {E : X → X → Prop} {P : Set X} {x y z : X}
    (hxy : E x y) (hx : x ∈ P) (hy : y ∈ P) (h : M.ProtectedPath E P y z) :
    M.ProtectedPath E P x z :=
  (path_iff E P x z).2 (G.protectedPath_prepend hxy hx hy ((path_iff E P y z).1 h))

theorem protectedPath_mono_from_core {E F : X → X → Prop} {P : Set X} {x y : X}
    (hEF : ∀ a b, E a b → F a b) (h : M.ProtectedPath E P x y) : M.ProtectedPath F P x y :=
  (path_iff F P x y).2 (G.protectedPath_mono hEF ((path_iff E P x y).1 h))

theorem protectedRepair_initial_mem_from_core {E : X → X → Prop} {P T : Set X} {s : X}
    (h : M.ProtectedRepair E P T s) : s ∈ P :=
  G.protectedRepair_initial_mem ((repair_iff E P T s).1 h)

theorem protectedPath_preserves_closed_from_core {E : X → X → Prop} {P I : Set X} {x y : X}
    (hcl : M.ProtectedClosed E P I) (hx : x ∈ I) (h : M.ProtectedPath E P x y) : y ∈ I :=
  G.protectedPath_preserves_closed hcl hx ((path_iff E P x y).1 h)

/-! ## Failure and obstructions -/

theorem protectedRepair_failure_iff_obstruction_from_core {E : X → X → Prop} {P T : Set X}
    {s : X} (hs : s ∈ P) :
    ¬ M.ProtectedRepair E P T s ↔ ∃ I : Set X, M.NegativeObstruction E P T s I :=
  (not_congr (repair_iff E P T s)).trans (G.protectedRepair_failure_iff_obstruction hs)

theorem protectedRepair_failure_iff_unprotected_or_obstruction_from_core
    {E : X → X → Prop} {P T : Set X} {s : X} :
    ¬ M.ProtectedRepair E P T s ↔
      s ∉ P ∨ ∃ I : Set X, M.NegativeObstruction E P T s I :=
  (not_congr (repair_iff E P T s)).trans G.protectedRepair_failure_iff_unprotected_or_obstruction

theorem counterexample_no_repair_from_core :
    ¬ M.ProtectedRepair M.counterE M.counterP M.counterT false :=
  fun h => protectedRepair_initial_mem_from_core h

theorem unconditional_failure_iff_counterexample_from_core :
    ¬ ((¬ M.ProtectedRepair M.counterE M.counterP M.counterT false) ↔
      ∃ I : Set Bool, M.NegativeObstruction M.counterE M.counterP M.counterT false I) :=
  fun h => G.unconditional_failure_iff_counterexample
    ((not_congr (repair_iff _ _ _ _)).symm.trans h)

theorem counterexample_no_obstruction_from_core :
    ¬ ∃ I : Set Bool, M.NegativeObstruction M.counterE M.counterP M.counterT false I :=
  fun h => unconditional_failure_iff_counterexample_from_core
    (iff_of_true counterexample_no_repair_from_core h)

theorem reachable_set_is_least_from_core {E : X → X → Prop} {P : Set X} {s : X}
    (hs : s ∈ P) :
    s ∈ M.ProtectedReachableSet E P s ∧
      M.ProtectedClosed E P (M.ProtectedReachableSet E P s) ∧
      ∀ I : Set X, M.ProtectedClosed E P I → s ∈ I → M.ProtectedReachableSet E P s ⊆ I := by
  rw [reachableSet_eq]
  exact G.reachable_set_is_least (E := E) (P := P) hs

theorem reachable_set_is_closed_from_core {E : X → X → Prop} {P : Set X} {s : X} :
    M.ProtectedClosed E P (M.ProtectedReachableSet E P s) := by
  refine ⟨fun x hx => protectedPath_target_mem_from_core hx, fun x y hx hy hxy => ?_⟩
  have hs : s ∈ P := protectedPath_source_mem_from_core hx
  exact (reachable_set_is_least_from_core hs).2.1.2 x y hx hy hxy

theorem protected_avoid_set_is_greatest_from_core {E : X → X → Prop} {P T : Set X} :
    M.ProtectedClosed E P (M.ProtectedAvoidSet E P T) ∧
      (∀ x, x ∈ M.ProtectedAvoidSet E P T → x ∉ T) ∧
      ∀ I : Set X, M.ProtectedClosed E P I → (∀ x, x ∈ I → x ∉ T) →
        I ⊆ M.ProtectedAvoidSet E P T := by
  rw [avoidSet_eq]
  exact G.protected_avoid_set_is_greatest (E := E) (P := P) (T := T)

theorem negative_obstruction_iff_between_extrema_from_core {E : X → X → Prop} {P T : Set X}
    {s : X} {I : Set X} (hs : s ∈ P) :
    M.NegativeObstruction E P T s I ↔
      M.ProtectedClosed E P I ∧
        M.ProtectedReachableSet E P s ⊆ I ∧ I ⊆ M.ProtectedAvoidSet E P T := by
  rw [reachableSet_eq, avoidSet_eq]
  exact G.negative_obstruction_iff_between_extrema (E := E) (T := T) (I := I) hs

theorem failure_iff_nonempty_obstruction_interval_from_core
    {E : X → X → Prop} {P T : Set X} {s : X} (hs : s ∈ P) :
    ¬ M.ProtectedRepair E P T s ↔
      ∃ I : Set X, M.ProtectedClosed E P I ∧
        M.ProtectedReachableSet E P s ⊆ I ∧ I ⊆ M.ProtectedAvoidSet E P T := by
  rw [reachableSet_eq, avoidSet_eq]
  exact (not_congr (repair_iff E P T s)).trans
    (G.failure_iff_nonempty_obstruction_interval hs)

/-! ## Capability cuts -/

theorem enabledTransition_mono_from_core {E0 : X → X → Prop} {Ecap : A → X → X → Prop}
    {B C : Set A} (hBC : B ⊆ C) {x y : X} :
    M.EnabledTransition E0 Ecap B x y → M.EnabledTransition E0 Ecap C x y :=
  G.enabledTransition_mono (B := B) (C := C) hBC

theorem protectedRepair_mono_from_core {E0 : X → X → Prop} {Ecap : A → X → X → Prop}
    {B C : Set A} {P T : Set X} {s : X} (hBC : B ⊆ C) :
    M.ProtectedRepair (M.EnabledTransition E0 Ecap B) P T s →
      M.ProtectedRepair (M.EnabledTransition E0 Ecap C) P T s :=
  fun h => (repair_iff _ _ _ _).2
    (G.protectedRepair_mono (B := B) (C := C) hBC ((repair_iff _ _ _ _).1 h))

theorem hitsAllExistingCuts_mono_from_core {E0 : X → X → Prop} {Ecap : A → X → X → Prop}
    {B C : Set A} {P T : Set X} {s : X} (hBC : B ⊆ C) :
    M.HitsAllExistingCuts E0 Ecap B P T s → M.HitsAllExistingCuts E0 Ecap C P T s :=
  G.hitsAllExistingCuts_mono (B := B) (C := C) hBC

theorem existingObstruction_closed_when_cut_missed_from_core {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B : Set A} {P T : Set X} {s : X} {I : Set X}
    (hobs : M.ExistingObstruction E0 P T s I)
    (hmiss : ∀ a, a ∈ B → a ∉ M.CapabilityCut Ecap P I) :
    M.ProtectedClosed (M.EnabledTransition E0 Ecap B) P I :=
  G.existingObstruction_closed_when_cut_missed (B := B) hobs hmiss

theorem enabledRepair_iff_hitsAllExistingCuts_from_core {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B : Set A} {P T : Set X} {s : X} (hs : s ∈ P) :
    M.ProtectedRepair (M.EnabledTransition E0 Ecap B) P T s ↔
      M.HitsAllExistingCuts E0 Ecap B P T s :=
  (repair_iff _ _ _ _).trans (G.enabledRepair_iff_hitsAllExistingCuts (B := B) hs)

theorem enabledRepair_iff_protected_and_hitsAll_from_core {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B : Set A} {P T : Set X} {s : X} :
    M.ProtectedRepair (M.EnabledTransition E0 Ecap B) P T s ↔
      s ∈ P ∧ M.HitsAllExistingCuts E0 Ecap B P T s :=
  (repair_iff _ _ _ _).trans (G.enabledRepair_iff_protected_and_hitsAll (B := B))

theorem empty_capability_cut_blocks_all_acquisitions_from_core {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {P T : Set X} {s : X} {I : Set X}
    (hobs : M.ExistingObstruction E0 P T s I)
    (hempty : M.CapabilityCut Ecap P I = (∅ : Set A)) :
    ∀ B : Set A, ¬ M.ProtectedRepair (M.EnabledTransition E0 Ecap B) P T s :=
  fun B h => G.empty_capability_cut_blocks_all_acquisitions (Ecap := Ecap) hobs
    (fun a => Set.eq_empty_iff_forall_notMem.1 hempty a) B ((repair_iff _ _ _ _).1 h)

theorem empty_capability_cut_blocks_full_menu_from_core {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {P T : Set X} {s : X} {I : Set X}
    (hobs : M.ExistingObstruction E0 P T s I)
    (hempty : M.CapabilityCut Ecap P I = (∅ : Set A)) :
    ¬ M.ProtectedRepair (M.EnabledTransition E0 Ecap (Set.univ : Set A)) P T s :=
  fun h => G.empty_capability_cut_blocks_full_menu (Ecap := Ecap) hobs
    (fun a => Set.eq_empty_iff_forall_notMem.1 hempty a) ((repair_iff _ _ _ _).1 h)

/-! ## Several starts and targets -/

theorem protectedRepair_singleton_iff_path_from_core {E : X → X → Prop} {P : Set X} {s t : X} :
    M.ProtectedRepair E P ({t} : Set X) s ↔ M.ProtectedPath E P s t :=
  (repair_iff _ _ _ _).trans
    (G.protectedRepair_singleton_iff_path.trans (path_iff E P s t).symm)

theorem existsInitialTargetRepair_iff (E : X → X → Prop) (P S T : Set X) :
    M.ExistsInitialTargetRepair E P S T ↔ G.ExistsInitialTargetRepair E P S T :=
  exists_congr fun s => and_congr Iff.rfl (repair_iff E P T s)

theorem everyInitialHasTargetRepair_iff (E : X → X → Prop) (P S T : Set X) :
    M.EveryInitialHasTargetRepair E P S T ↔ G.EveryInitialHasTargetRepair E P S T :=
  forall_congr' fun s => imp_congr Iff.rfl (repair_iff E P T s)

theorem everyInitialReachesEveryTarget_iff (E : X → X → Prop) (P S T : Set X) :
    M.EveryInitialReachesEveryTarget E P S T ↔ G.EveryInitialReachesEveryTarget E P S T :=
  forall_congr' fun s => imp_congr Iff.rfl <| forall_congr' fun t =>
    imp_congr Iff.rfl (path_iff E P s t)

theorem existsInitialTargetRepair_iff_cuts_from_core {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B : Set A} {P S T : Set X} :
    M.ExistsInitialTargetRepair (M.EnabledTransition E0 Ecap B) P S T ↔
      ∃ s, s ∈ S ∧ s ∈ P ∧ M.HitsAllExistingCuts E0 Ecap B P T s :=
  (existsInitialTargetRepair_iff _ _ _ _).trans (G.existsInitialTargetRepair_iff_cuts (B := B))

theorem everyInitialHasTargetRepair_iff_cuts_from_core {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B : Set A} {P S T : Set X} :
    M.EveryInitialHasTargetRepair (M.EnabledTransition E0 Ecap B) P S T ↔
      ∀ s, s ∈ S → s ∈ P ∧ M.HitsAllExistingCuts E0 Ecap B P T s :=
  (everyInitialHasTargetRepair_iff _ _ _ _).trans
    (G.everyInitialHasTargetRepair_iff_cuts (B := B))

theorem everyInitialReachesEveryTarget_iff_cuts_from_core {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B : Set A} {P S T : Set X} :
    M.EveryInitialReachesEveryTarget (M.EnabledTransition E0 Ecap B) P S T ↔
      ∀ s, s ∈ S → ∀ t, t ∈ T →
        s ∈ P ∧ M.HitsAllExistingCuts E0 Ecap B P ({t} : Set X) s :=
  (everyInitialReachesEveryTarget_iff _ _ _ _).trans
    (G.everyInitialReachesEveryTarget_iff_cuts (B := B))

/-! ## The derived statements are the Mathlib-side statements

Each `example` compiles only if the derived theorem and the original have the same type. -/

example : @protectedPath_source_mem_from_core = @DirectedProtectedRepair.protectedPath_source_mem := rfl
example : @protectedPath_target_mem_from_core = @DirectedProtectedRepair.protectedPath_target_mem := rfl
example : @protectedPath_append_from_core = @DirectedProtectedRepair.protectedPath_append := rfl
example : @protectedPath_prepend_from_core = @DirectedProtectedRepair.protectedPath_prepend := rfl
example : @protectedPath_mono_from_core = @DirectedProtectedRepair.protectedPath_mono := rfl
example : @protectedRepair_initial_mem_from_core = @DirectedProtectedRepair.protectedRepair_initial_mem := rfl
example : @protectedPath_preserves_closed_from_core = @DirectedProtectedRepair.protectedPath_preserves_closed := rfl
example : @protectedRepair_failure_iff_obstruction_from_core = @DirectedProtectedRepair.protectedRepair_failure_iff_obstruction := rfl
example : @protectedRepair_failure_iff_unprotected_or_obstruction_from_core = @DirectedProtectedRepair.protectedRepair_failure_iff_unprotected_or_obstruction := rfl
example : @counterexample_no_repair_from_core = @DirectedProtectedRepair.counterexample_no_repair := rfl
example : @counterexample_no_obstruction_from_core = @DirectedProtectedRepair.counterexample_no_obstruction := rfl
example : @unconditional_failure_iff_counterexample_from_core = @DirectedProtectedRepair.unconditional_failure_iff_counterexample := rfl
example : @reachable_set_is_closed_from_core = @DirectedProtectedRepair.reachable_set_is_closed := rfl
example : @reachable_set_is_least_from_core = @DirectedProtectedRepair.reachable_set_is_least := rfl
example : @protected_avoid_set_is_greatest_from_core = @DirectedProtectedRepair.protected_avoid_set_is_greatest := rfl
example : @negative_obstruction_iff_between_extrema_from_core = @DirectedProtectedRepair.negative_obstruction_iff_between_extrema := rfl
example : @failure_iff_nonempty_obstruction_interval_from_core = @DirectedProtectedRepair.failure_iff_nonempty_obstruction_interval := rfl
example : @enabledTransition_mono_from_core = @DirectedProtectedRepair.enabledTransition_mono := rfl
example : @protectedRepair_mono_from_core = @DirectedProtectedRepair.protectedRepair_mono := rfl
example : @hitsAllExistingCuts_mono_from_core = @DirectedProtectedRepair.hitsAllExistingCuts_mono := rfl
example : @existingObstruction_closed_when_cut_missed_from_core = @DirectedProtectedRepair.existingObstruction_closed_when_cut_missed := rfl
example : @enabledRepair_iff_hitsAllExistingCuts_from_core = @DirectedProtectedRepair.enabledRepair_iff_hitsAllExistingCuts := rfl
example : @enabledRepair_iff_protected_and_hitsAll_from_core = @DirectedProtectedRepair.enabledRepair_iff_protected_and_hitsAll := rfl
example : @empty_capability_cut_blocks_all_acquisitions_from_core = @DirectedProtectedRepair.empty_capability_cut_blocks_all_acquisitions := rfl
example : @empty_capability_cut_blocks_full_menu_from_core = @DirectedProtectedRepair.empty_capability_cut_blocks_full_menu := rfl
example : @existsInitialTargetRepair_iff_cuts_from_core = @DirectedProtectedRepair.existsInitialTargetRepair_iff_cuts := rfl
example : @everyInitialHasTargetRepair_iff_cuts_from_core = @DirectedProtectedRepair.everyInitialHasTargetRepair_iff_cuts := rfl
example : @protectedRepair_singleton_iff_path_from_core = @DirectedProtectedRepair.protectedRepair_singleton_iff_path := rfl

end CoreRepairCutsBridge

#print axioms CoreRepairCutsBridge.enabledRepair_iff_hitsAllExistingCuts_from_core
#print axioms CoreRepairCutsBridge.protectedRepair_failure_iff_unprotected_or_obstruction_from_core
#print axioms CoreRepairCutsBridge.failure_iff_nonempty_obstruction_interval_from_core
#print axioms CoreRepairCutsBridge.reachable_set_is_least_from_core
#print axioms CoreRepairCutsBridge.protected_avoid_set_is_greatest_from_core
