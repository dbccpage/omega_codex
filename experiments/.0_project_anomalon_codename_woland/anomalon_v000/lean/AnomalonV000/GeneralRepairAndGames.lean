import AnomalonV000.Core
import AnomalonV000.DirectedAdversarialRepair
import AnomalonV000.InfiniteFixedPoints

set_option autoImplicit false

/-!
# AnomalonV000.GeneralRepairAndGames

AuthorityEffect: None.
Terms: `AnomalonV000.Core`, `AnomalonV000.DirectedAdversarialRepair`,
`AnomalonV000.InfiniteFixedPoints` (`Init` only). Zero Mathlib, zero `sorry`,
zero `admit`, zero custom axioms, zero `native_decide`, zero `unsafe`.

Adversarial integration of Fugu derivations `003_protected_repair_cuts.lean`
and `004_adversarial_repair.lean`:
1. Arbitrary-carrier directed protected repair, negative certificate lattice
   `[ProtectedReachableSet, ProtectedAvoidSet]`, capability cuts, completed
   multi-initial / multi-target obligations (completing `003`'s truncated tail),
   strict hierarchy countermodels, and bridge to finite `DiGraph`/`reachProtected`.
2. Arbitrary-carrier finite-branching adversarial `Arena`, unified least fixed
   point proof via `InfiniteFixedPoints.kleene_lfp_eq`, positional determinacy
   (`memoryless_wins_from_winning`, `win_iff_strategy_within`), greatest trap
   duality, structural monotonicity (`AddsActions`, `RestrictsOutcomes`), and
   `004`'s countermodels.
3. Common generator reduction (Investigation A): `detArena` embeds `003` into
   `004` (`detArena_winning_iff_protectedRepair`,
   `detArena_obstruction_iff_negativeObstruction`).
4. Role B separations (Investigation B): infinite branching breaks `ω`-closure
   (`inf_branching_breaks_omega_winning`), and dropping `enabled_nonempty` yields
   vacuous winning states (`empty_outcomes_vacuous_win_countermodel`).
-/

namespace AnomalonV000.GeneralRepairAndGames

open AnomalonV000.Core
open AnomalonV000.InfiniteFixedPoints
open AnomalonV000.DirectedAdversarialRepair

/-! ## 1. Arbitrary-carrier directed protected repair (`003`, tail completed) -/

section ProtectedRepair

variable {X : Type} {A : Type}

inductive ProtectedPath (E : X → X → Prop) (P : Set X) : X → X → Prop where
  | refl {x : X} (hx : P x) : ProtectedPath E P x x
  | tail {x y z : X} (hxy : ProtectedPath E P x y)
      (hyz : E y z) (hy : P y) (hz : P z) : ProtectedPath E P x z

def ProtectedRepair (E : X → X → Prop) (P T : Set X) (s : X) : Prop :=
  ∃ t, T t ∧ ProtectedPath E P s t

def ProtectedClosed (E : X → X → Prop) (P I : Set X) : Prop :=
  SetSub I P ∧ ∀ x y, I x → P y → E x y → I y

def NegativeObstruction (E : X → X → Prop) (P T : Set X) (s : X) (I : Set X) : Prop :=
  ProtectedClosed E P I ∧ I s ∧ ∀ t, I t → ¬ T t

def ProtectedReachableSet (E : X → X → Prop) (P : Set X) (s : X) : Set X :=
  fun x => ProtectedPath E P s x

def ProtectedAvoidSet (E : X → X → Prop) (P T : Set X) : Set X :=
  fun x => P x ∧ ∀ t, T t → ¬ ProtectedPath E P x t

theorem protectedPath_source_mem {E : X → X → Prop} {P : Set X} {x y : X}
    (h : ProtectedPath E P x y) : P x := by
  induction h with
  | refl hx => exact hx
  | tail _ _ _ _ ih => exact ih

theorem protectedPath_target_mem {E : X → X → Prop} {P : Set X} {x y : X}
    (h : ProtectedPath E P x y) : P y := by
  induction h with
  | refl hx => exact hx
  | tail _ _ _ hz _ => exact hz

theorem protectedPath_append {E : X → X → Prop} {P : Set X} {x y z : X}
    (hxy : ProtectedPath E P x y) (hyz : E y z) (hz : P z) :
    ProtectedPath E P x z :=
  ProtectedPath.tail hxy hyz (protectedPath_target_mem hxy) hz

theorem protectedPath_prepend {E : X → X → Prop} {P : Set X} {x y z : X}
    (hxy : E x y) (hx : P x) (hy : P y) (hyz : ProtectedPath E P y z) :
    ProtectedPath E P x z := by
  induction hyz with
  | refl _ => exact ProtectedPath.tail (ProtectedPath.refl hx) hxy hx hy
  | tail _ hedge hmid hend ih => exact ProtectedPath.tail ih hedge hmid hend

theorem protectedPath_trans {E : X → X → Prop} {P : Set X} {x y z : X}
    (hxy : ProtectedPath E P x y) (hyz : ProtectedPath E P y z) :
    ProtectedPath E P x z := by
  induction hyz with
  | refl _ => exact hxy
  | tail _ hedge hmid hend ih => exact ProtectedPath.tail ih hedge hmid hend

theorem protectedPath_mono {E F : X → X → Prop} {P : Set X} {x y : X}
    (hEF : ∀ a b, E a b → F a b) (h : ProtectedPath E P x y) :
    ProtectedPath F P x y := by
  induction h with
  | refl hx => exact ProtectedPath.refl hx
  | tail _ hyz hy hz ih => exact ProtectedPath.tail ih (hEF _ _ hyz) hy hz

theorem protectedRepair_initial_mem {E : X → X → Prop} {P T : Set X} {s : X}
    (h : ProtectedRepair E P T s) : P s :=
  let ⟨_, _, hp⟩ := h; protectedPath_source_mem hp

theorem protectedPath_preserves_closed {E : X → X → Prop} {P I : Set X} {x y : X}
    (hcl : ProtectedClosed E P I) (hx : I x) (hp : ProtectedPath E P x y) : I y := by
  induction hp with
  | refl _ => exact hx
  | tail _ hedge _ hend ih => exact hcl.2 _ _ ih hend hedge

theorem protectedRepair_failure_iff_obstruction {E : X → X → Prop} {P T : Set X} {s : X}
    (hs : P s) :
    ¬ ProtectedRepair E P T s ↔ ∃ I : Set X, NegativeObstruction E P T s I := by
  constructor
  · intro hfail
    refine ⟨ProtectedReachableSet E P s, ?_, ProtectedPath.refl hs,
      fun t ht htT => hfail ⟨t, htT, ht⟩⟩
    exact ⟨fun _ hx => protectedPath_target_mem hx,
           fun _ _ hx hy hxy => protectedPath_append hx hxy hy⟩
  · rintro ⟨I, hcl, hsI, hdis⟩ ⟨t, htT, hp⟩
    exact hdis t (protectedPath_preserves_closed hcl hsI hp) htT

theorem protectedRepair_failure_iff_unprotected_or_obstruction
    {E : X → X → Prop} {P T : Set X} {s : X} :
    ¬ ProtectedRepair E P T s ↔
      ¬ P s ∨ ∃ I : Set X, NegativeObstruction E P T s I := by
  constructor
  · intro hfail
    by_cases hs : P s
    · exact Or.inr ((protectedRepair_failure_iff_obstruction hs).mp hfail)
    · exact Or.inl hs
  · rintro (hns | ⟨I, hcl, hsI, hdis⟩) ⟨t, htT, hp⟩
    · exact hns (protectedPath_source_mem hp)
    · exact hdis t (protectedPath_preserves_closed hcl hsI hp) htT

theorem unconditional_failure_iff_counterexample :
    let counterP : Set Bool := fun _ => False
    let counterT : Set Bool := fun b => b = true
    let counterE : Bool → Bool → Prop := fun _ _ => False
    ¬ ((¬ ProtectedRepair counterE counterP counterT false) ↔
       ∃ I : Set Bool, NegativeObstruction counterE counterP counterT false I) := by
  intro counterP counterT counterE hiff
  have hnoRep : ¬ ProtectedRepair counterE counterP counterT false :=
    fun ⟨_, _, hp⟩ => protectedPath_source_mem hp
  obtain ⟨I, hcl, hsI, _⟩ := hiff.mp hnoRep
  exact hcl.1 false hsI

theorem reachable_set_is_least {E : X → X → Prop} {P : Set X} {s : X} (hs : P s) :
    ProtectedReachableSet E P s s ∧
    ProtectedClosed E P (ProtectedReachableSet E P s) ∧
    ∀ I : Set X, ProtectedClosed E P I → I s → SetSub (ProtectedReachableSet E P s) I :=
  ⟨ProtectedPath.refl hs,
   ⟨fun _ hx => protectedPath_target_mem hx,
    fun _ _ hx hy hxy => protectedPath_append hx hxy hy⟩,
   fun _ hcl hsI _ hx => protectedPath_preserves_closed hcl hsI hx⟩

theorem protected_avoid_set_is_greatest {E : X → X → Prop} {P T : Set X} :
    ProtectedClosed E P (ProtectedAvoidSet E P T) ∧
    (∀ x, ProtectedAvoidSet E P T x → ¬ T x) ∧
    ∀ I : Set X, ProtectedClosed E P I → (∀ x, I x → ¬ T x) →
      SetSub I (ProtectedAvoidSet E P T) :=
  ⟨⟨fun _ hx => hx.1,
    fun _ _ hx hy hxy => ⟨hy, fun t ht hyt => hx.2 t ht (protectedPath_prepend hxy hx.1 hy hyt)⟩⟩,
   fun x hx hxT => hx.2 x hxT (ProtectedPath.refl hx.1),
   fun _ hcl hdis x hx => ⟨hcl.1 x hx, fun t ht hp =>
     hdis t (protectedPath_preserves_closed hcl hx hp) ht⟩⟩

theorem negative_obstruction_iff_between_extrema {E : X → X → Prop} {P T : Set X} {s : X}
    {I : Set X} (hs : P s) :
    NegativeObstruction E P T s I ↔
      ProtectedClosed E P I ∧
      SetSub (ProtectedReachableSet E P s) I ∧
      SetSub I (ProtectedAvoidSet E P T) := by
  constructor
  · rintro ⟨hcl, hsI, hdis⟩
    exact ⟨hcl,
      fun _ hx => protectedPath_preserves_closed hcl hsI hx,
      fun x hx => ⟨hcl.1 x hx, fun t ht hp => hdis t (protectedPath_preserves_closed hcl hx hp) ht⟩⟩
  · rintro ⟨hcl, hreach, havoid⟩
    exact ⟨hcl, hreach s (ProtectedPath.refl hs),
      fun t htI htT => (havoid t htI).2 t htT (ProtectedPath.refl (havoid t htI).1)⟩

theorem failure_iff_nonempty_obstruction_interval {E : X → X → Prop} {P T : Set X} {s : X}
    (hs : P s) :
    ¬ ProtectedRepair E P T s ↔
      ∃ I : Set X, ProtectedClosed E P I ∧
        SetSub (ProtectedReachableSet E P s) I ∧
        SetSub I (ProtectedAvoidSet E P T) := by
  rw [protectedRepair_failure_iff_obstruction hs]
  exact ⟨fun ⟨I, h⟩ => ⟨I, (negative_obstruction_iff_between_extrema hs).mp h⟩,
         fun ⟨I, h⟩ => ⟨I, (negative_obstruction_iff_between_extrema hs).mpr h⟩⟩

def EnabledTransition (E0 : X → X → Prop) (Ecap : A → X → X → Prop) (B : Set A) :
    X → X → Prop :=
  fun x y => E0 x y ∨ ∃ a, B a ∧ Ecap a x y

abbrev ExistingObstruction (E0 : X → X → Prop) (P T : Set X) (s : X) (I : Set X) : Prop :=
  NegativeObstruction E0 P T s I

def CapabilityCut (Ecap : A → X → X → Prop) (P I : Set X) : Set A :=
  fun a => ∃ x y, I x ∧ P x ∧ P y ∧ ¬ I y ∧ Ecap a x y

def HitsAllExistingCuts (E0 : X → X → Prop) (Ecap : A → X → X → Prop)
    (B : Set A) (P T : Set X) (s : X) : Prop :=
  ∀ I : Set X, ExistingObstruction E0 P T s I → ∃ a, B a ∧ CapabilityCut Ecap P I a

theorem enabledTransition_mono {E0 : X → X → Prop} {Ecap : A → X → X → Prop}
    {B C : Set A} (hBC : SetSub B C) {x y : X} :
    EnabledTransition E0 Ecap B x y → EnabledTransition E0 Ecap C x y := by
  rintro (h0 | ⟨a, ha, hc⟩)
  · exact Or.inl h0
  · exact Or.inr ⟨a, hBC a ha, hc⟩

theorem protectedRepair_mono {E0 : X → X → Prop} {Ecap : A → X → X → Prop}
    {B C : Set A} {P T : Set X} {s : X} (hBC : SetSub B C) :
    ProtectedRepair (EnabledTransition E0 Ecap B) P T s →
    ProtectedRepair (EnabledTransition E0 Ecap C) P T s :=
  fun ⟨t, ht, hp⟩ => ⟨t, ht, protectedPath_mono (fun _ _ h => enabledTransition_mono hBC h) hp⟩

theorem hitsAllExistingCuts_mono {E0 : X → X → Prop} {Ecap : A → X → X → Prop}
    {B C : Set A} {P T : Set X} {s : X} (hBC : SetSub B C) :
    HitsAllExistingCuts E0 Ecap B P T s → HitsAllExistingCuts E0 Ecap C P T s :=
  fun h I hI => let ⟨a, ha, hc⟩ := h I hI; ⟨a, hBC a ha, hc⟩

theorem existingObstruction_closed_when_cut_missed {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B : Set A} {P T : Set X} {s : X} {I : Set X}
    (hobs : ExistingObstruction E0 P T s I)
    (hmiss : ∀ a, B a → ¬ CapabilityCut Ecap P I a) :
    ProtectedClosed (EnabledTransition E0 Ecap B) P I := by
  refine ⟨hobs.1.1, fun x y hx hy hedge => ?_⟩
  rcases hedge with h0 | ⟨a, ha, hcap⟩
  · exact hobs.1.2 x y hx hy h0
  · exact Classical.byContradiction fun hny =>
      hmiss a ha ⟨x, y, hx, hobs.1.1 x hx, hy, hny, hcap⟩

theorem enabledRepair_iff_hitsAllExistingCuts {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B : Set A} {P T : Set X} {s : X} (hs : P s) :
    ProtectedRepair (EnabledTransition E0 Ecap B) P T s ↔
      HitsAllExistingCuts E0 Ecap B P T s := by
  constructor
  · intro hrep I hobs
    exact Classical.byContradiction fun hnoHit => by
      have hmiss : ∀ a, B a → ¬ CapabilityCut Ecap P I a := fun a ha hc => hnoHit ⟨a, ha, hc⟩
      have hclB := existingObstruction_closed_when_cut_missed hobs hmiss
      obtain ⟨t, htT, hp⟩ := hrep
      exact hobs.2.2 t (protectedPath_preserves_closed hclB hobs.2.1 hp) htT
  · intro hcuts
    exact Classical.byContradiction fun hnoRep => by
      obtain ⟨I, hclB, hsI, hdis⟩ := (protectedRepair_failure_iff_obstruction hs).mp hnoRep
      have hobs0 : ExistingObstruction E0 P T s I :=
        ⟨⟨hclB.1, fun x y hx hy h0 => hclB.2 x y hx hy (Or.inl h0)⟩, hsI, hdis⟩
      obtain ⟨a, ha, x, y, hxI, _, hyP, hyNotI, hcap⟩ := hcuts I hobs0
      exact hyNotI (hclB.2 x y hxI hyP (Or.inr ⟨a, ha, hcap⟩))

theorem enabledRepair_iff_protected_and_hitsAll {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B : Set A} {P T : Set X} {s : X} :
    ProtectedRepair (EnabledTransition E0 Ecap B) P T s ↔
      P s ∧ HitsAllExistingCuts E0 Ecap B P T s :=
  ⟨fun hr => ⟨protectedRepair_initial_mem hr,
     (enabledRepair_iff_hitsAllExistingCuts (protectedRepair_initial_mem hr)).mp hr⟩,
   fun ⟨hs, hc⟩ => (enabledRepair_iff_hitsAllExistingCuts hs).mpr hc⟩

theorem empty_capability_cut_blocks_all_acquisitions {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {P T : Set X} {s : X} {I : Set X}
    (hobs : ExistingObstruction E0 P T s I)
    (hempty : ∀ a, ¬ CapabilityCut Ecap P I a) (B : Set A) :
    ¬ ProtectedRepair (EnabledTransition E0 Ecap B) P T s := by
  intro hr
  have hs := hobs.1.1 s hobs.2.1
  obtain ⟨a, _, hc⟩ := (enabledRepair_iff_hitsAllExistingCuts hs).mp hr I hobs
  exact hempty a hc

theorem empty_capability_cut_blocks_full_menu {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {P T : Set X} {s : X} {I : Set X}
    (hobs : ExistingObstruction E0 P T s I)
    (hempty : ∀ a, ¬ CapabilityCut Ecap P I a) :
    ¬ ProtectedRepair (EnabledTransition E0 Ecap (fun _ => True)) P T s :=
  empty_capability_cut_blocks_all_acquisitions hobs hempty (fun _ => True)

/-! ### Completed truncated tail of `003` (multi-initial / multi-target obligations) -/

theorem protectedRepair_singleton_iff_path {E : X → X → Prop} {P : Set X} {s t : X} :
    ProtectedRepair E P (fun u => u = t) s ↔ ProtectedPath E P s t :=
  ⟨fun ⟨_, hEq, hp⟩ => hEq ▸ hp, fun hp => ⟨t, rfl, hp⟩⟩

abbrev ExistsInitialTargetRepair (E : X → X → Prop) (P S T : Set X) : Prop :=
  ∃ s, S s ∧ ProtectedRepair E P T s

abbrev EveryInitialHasTargetRepair (E : X → X → Prop) (P S T : Set X) : Prop :=
  ∀ s, S s → ProtectedRepair E P T s

abbrev EveryInitialReachesEveryTarget (E : X → X → Prop) (P S T : Set X) : Prop :=
  ∀ s, S s → ∀ t, T t → ProtectedPath E P s t

theorem existsInitialTargetRepair_iff_cuts {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B : Set A} {P S T : Set X} :
    ExistsInitialTargetRepair (EnabledTransition E0 Ecap B) P S T ↔
      ∃ s, S s ∧ P s ∧ HitsAllExistingCuts E0 Ecap B P T s :=
  ⟨fun ⟨s, hsS, hr⟩ => ⟨s, hsS, (enabledRepair_iff_protected_and_hitsAll.mp hr)⟩,
   fun ⟨s, hsS, hsP, hc⟩ => ⟨s, hsS, enabledRepair_iff_protected_and_hitsAll.mpr ⟨hsP, hc⟩⟩⟩

theorem everyInitialHasTargetRepair_iff_cuts {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B : Set A} {P S T : Set X} :
    EveryInitialHasTargetRepair (EnabledTransition E0 Ecap B) P S T ↔
      ∀ s, S s → P s ∧ HitsAllExistingCuts E0 Ecap B P T s :=
  ⟨fun h s hsS => enabledRepair_iff_protected_and_hitsAll.mp (h s hsS),
   fun h s hsS => enabledRepair_iff_protected_and_hitsAll.mpr (h s hsS)⟩

theorem everyInitialReachesEveryTarget_iff_cuts {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B : Set A} {P S T : Set X} :
    EveryInitialReachesEveryTarget (EnabledTransition E0 Ecap B) P S T ↔
      ∀ s, S s → ∀ t, T t →
        P s ∧ HitsAllExistingCuts E0 Ecap B P (fun u => u = t) s := by
  constructor
  · intro h s hsS t htT
    have hr := protectedRepair_singleton_iff_path.mpr (h s hsS t htT)
    exact enabledRepair_iff_protected_and_hitsAll.mp hr
  · intro h s hsS t htT
    exact protectedRepair_singleton_iff_path.mp
      (enabledRepair_iff_protected_and_hitsAll.mpr (h s hsS t htT))

/-- Role B separation on `003` multi-obligations (nonempty `S, T`):
    `EveryInitialReachesEveryTarget` is strictly stronger than
    `EveryInitialHasTargetRepair`, which is strictly stronger than
    `ExistsInitialTargetRepair`. -/
theorem multi_obligation_strict_hierarchy_nonempty :
    let P : Set (Fin 4) := fun _ => True
    let S : Set (Fin 4) := fun x => x.val = 0 ∨ x.val = 1
    let T : Set (Fin 4) := fun x => x.val = 2 ∨ x.val = 3
    let E1 : Fin 4 → Fin 4 → Prop := fun x y => x.val = 0 ∧ y.val = 2
    let E2 : Fin 4 → Fin 4 → Prop := fun x y =>
      (x.val = 0 ∧ y.val = 2) ∨ (x.val = 1 ∧ y.val = 3)
    (ExistsInitialTargetRepair E1 P S T ∧ ¬ EveryInitialHasTargetRepair E1 P S T) ∧
    (EveryInitialHasTargetRepair E2 P S T ∧ ¬ EveryInitialReachesEveryTarget E2 P S T) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨⟨0, by omega⟩, Or.inl rfl, ⟨2, by omega⟩, Or.inl rfl,
      ProtectedPath.tail (ProtectedPath.refl trivial) ⟨rfl, rfl⟩ trivial trivial⟩
  · intro hall
    obtain ⟨t, htT, hp⟩ := hall ⟨1, by omega⟩ (Or.inr rfl)
    have hinv : ∀ u v, ProtectedPath (fun x y : Fin 4 => x.val = 0 ∧ y.val = 2) (fun _ => True) u v →
        u.val = 1 → v.val = 1 := by
      intro u v hp; induction hp with
      | refl _ => intro h; exact h
      | tail _ hedge _ _ ih => intro h; have := ih h; omega
    have hv := hinv ⟨1, by omega⟩ t hp rfl
    rcases htT with h | h <;> omega
  · intro s hsS
    rcases hsS with h0 | h1
    · exact ⟨⟨2, by omega⟩, Or.inl rfl,
        ProtectedPath.tail (ProtectedPath.refl trivial) (Or.inl ⟨h0, rfl⟩) trivial trivial⟩
    · exact ⟨⟨3, by omega⟩, Or.inr rfl,
        ProtectedPath.tail (ProtectedPath.refl trivial) (Or.inr ⟨h1, rfl⟩) trivial trivial⟩
  · intro hall
    have hp := hall ⟨0, by omega⟩ (Or.inl rfl) ⟨3, by omega⟩ (Or.inr rfl)
    have hinv : ∀ u v, ProtectedPath (fun x y : Fin 4 => (x.val = 0 ∧ y.val = 2) ∨ (x.val = 1 ∧ y.val = 3))
        (fun _ => True) u v → u.val = 0 → v.val = 0 ∨ v.val = 2 := by
      intro u v hp; induction hp with
      | refl _ => intro h; exact Or.inl h
      | tail _ hedge _ _ ih =>
        intro h
        rcases ih h with ha | ha <;> rcases hedge with ⟨hb, hc⟩ | ⟨hb, hc⟩ <;>
          first | exact Or.inl (by omega) | exact Or.inr (by omega)
    rcases hinv ⟨0, by omega⟩ ⟨3, by omega⟩ hp rfl with h | h <;>
      exact absurd h (by decide)

/-- Role B edge-case separation on `003`: empty `S` or empty `T` creates vacuous truth. -/
theorem multi_obligation_empty_edge_separations :
    let E : Bool → Bool → Prop := fun _ _ => False
    let P : Set Bool := fun _ => True
    (EveryInitialHasTargetRepair E P (fun _ => False) (fun _ => True) ∧
     ¬ ExistsInitialTargetRepair E P (fun _ => False) (fun _ => True)) ∧
    (EveryInitialReachesEveryTarget E P (fun _ => True) (fun _ => False) ∧
     ¬ EveryInitialHasTargetRepair E P (fun _ => True) (fun _ => False)) := by
  refine ⟨⟨fun _ h => False.elim h, fun ⟨_, h, _⟩ => h⟩,
          ⟨fun _ _ _ h => False.elim h, fun h => let ⟨_, ht, _⟩ := h false trivial; ht⟩⟩

/-- Role B separation on `003`: hitting ONLY the cut of `I_min = ProtectedReachableSet`
    does not suffice for repair; a capability must hit ALL `ExistingObstruction` cuts. -/
theorem single_reachable_cut_insufficient :
    let E0 : Fin 3 → Fin 3 → Prop := fun _ _ => False
    let P : Set (Fin 3) := fun _ => True
    let T : Set (Fin 3) := fun x => x.val = 2
    let s : Fin 3 := ⟨0, by omega⟩
    let Ecap : Unit → Fin 3 → Fin 3 → Prop := fun _ x y => x.val = 0 ∧ y.val = 1
    let B : Set Unit := fun _ => True
    (∃ a, B a ∧ CapabilityCut Ecap P (ProtectedReachableSet E0 P s) a) ∧
    ¬ ProtectedRepair (EnabledTransition E0 Ecap B) P T s := by
  refine ⟨⟨(), trivial, ⟨0, by omega⟩, ⟨1, by omega⟩,
    ProtectedPath.refl trivial, trivial, trivial, ?_, ⟨rfl, rfl⟩⟩, ?_⟩
  · intro hp
    have hEq : ∀ u v : Fin 3, ProtectedPath (fun _ _ => False) (fun _ => True) u v → u = v := by
      intro u v h; induction h with
      | refl _ => rfl
      | tail _ hf _ _ _ => exact False.elim hf
    have := congrArg Fin.val (hEq _ _ hp)
    simp at this
  · intro ⟨t, htT, hp⟩
    have hne : ∀ u v : Fin 3,
        ProtectedPath (EnabledTransition (A := Unit) (fun _ _ : Fin 3 => False)
          (fun _ x y => x.val = 0 ∧ y.val = 1) (fun _ => True)) (fun _ => True) u v →
        u.val ≠ 2 → v.val ≠ 2 := by
      intro u v h; induction h with
      | refl _ => intro hn; exact hn
      | tail _ hedge _ _ ih =>
        intro hn
        rcases hedge with hf | ⟨_, _, _, hc⟩
        · exact False.elim hf
        · omega
    exact hne ⟨0, by omega⟩ t hp (by change 0 ≠ 2; omega) htT

/-- Canonical bridge to `AnomalonV000.DirectedAdversarialRepair.reachProtected`. -/
theorem finite_digraph_protected_equiv {n : Nat} (G : DiGraph n) (P : BitSet n) (s t : Fin n) :
    ProtectedPath (fun x y => G.edge x y = true) (fun x => P x = true) s t ↔
      reachProtected G P s t = true := by
  constructor
  · intro hp
    induction hp with
    | refl hx => exact reachProtected_start G P _ hx
    | tail _ he _ hz ih => exact reachProtected_forwardClosed G P s _ _ ih he hz
  · intro hr
    by_cases hs : P s = true
    · let dec := @Classical.propDecidable
      let I : BitSet n := fun u =>
        @decide (ProtectedPath (fun x y => G.edge x y = true) (fun x => P x = true) s u) (dec _)
      have hI : BitSet.subset (reachProtected G P s) I := by
        apply lfpFin_least _ (closeOp_mono _ (postStep_mono G P))
        apply (closeOp_closed_iff _ _ _).mpr
        constructor
        · intro u hu
          have ⟨_, hEqB⟩ := (Bool.and_eq_true _ _).mp hu
          dsimp only [BitSet.singleton] at hEqB
          have hEq : u = s := @of_decide_eq_true _ (instDecidableEqFin n u s) hEqB
          rw [hEq]
          dsimp only [I]
          exact @decide_eq_true _ (dec _) (ProtectedPath.refl hs)
        · apply (postStep_subset_iff_forwardClosed G P I).mpr
          intro u v hu he hvP
          have hu' : ProtectedPath (fun x y => G.edge x y = true) (fun x => P x = true) s u :=
            @of_decide_eq_true _ (dec _) hu
          dsimp only [I]
          exact @decide_eq_true _ (dec _) (protectedPath_append hu' he hvP)
      exact @of_decide_eq_true _ (dec _) (hI t hr)
    · have hsub : BitSet.subset (reachProtected G P s) BitSet.empty := by
        apply lfpFin_least _ (closeOp_mono _ (postStep_mono G P))
        apply (closeOp_closed_iff _ _ _).mpr
        refine ⟨fun u hu => ?_, fun u hu => ?_⟩
        · dsimp only [BitSet.inter, BitSet.singleton] at hu
          rw [Bool.and_eq_true, decide_eq_true_eq] at hu
          have hEq : u = s := hu.2
          rw [hEq] at hu
          exact False.elim (hs hu.1)
        · simp only [postStep, Bool.and_eq_true, decide_eq_true_eq] at hu
          obtain ⟨_, _, hx, _⟩ := hu; cases hx
      have := hsub t hr; cases this

end ProtectedRepair

/-! ## 2. General finite-branching adversarial games (`004`) -/

structure Arena (X A : Type) where
  enabled : X → A → Prop
  outcomes : X → A → List X
  enabled_nonempty : ∀ x a, enabled x a → outcomes x a ≠ []
  safe : Set X
  target : Set X
  target_subset : SetSub target safe

abbrev Controller (X A : Type) := List X → X → Option A

private theorem list_uniform_bound {X : Type} {q : Nat → X → Prop}
    (mono : ∀ {m n : Nat}, m ≤ n → ∀ x, q m x → q n x) :
    ∀ (xs : List X), (∀ x ∈ xs, ∃ n, q n x) → ∃ n, ∀ x ∈ xs, q n x
  | [], _ => ⟨0, fun _ h => by cases h⟩
  | a :: rest, h => by
    obtain ⟨m, hm⟩ := h a (List.mem_cons_self ..)
    obtain ⟨n, hn⟩ := list_uniform_bound mono rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨max m n, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hr
    · exact mono (Nat.le_max_left ..) x hm
    · exact mono (Nat.le_max_right ..) x (hn x hr)

namespace Arena

variable {X A : Type} (g : Arena X A)

def Good (x : X) (a : A) (s : Set X) : Prop :=
  g.enabled x a ∧ g.outcomes x a ≠ [] ∧ ∀ y ∈ g.outcomes x a, s y

def cpre (s : Set X) : Set X :=
  fun x => g.safe x ∧ ∃ a, g.Good x a s

def reachOp (s : Set X) : Set X :=
  fun x => g.target x ∨ g.cpre s x

def win : Nat → Set X
  | 0 => g.target
  | n + 1 => fun x => win n x ∨ g.cpre (win n) x

def winning : Set X := fun x => ∃ n, g.win n x
def losingRegion : Set X := fun x => g.safe x ∧ ¬ g.winning x

theorem cpre_mono : SetMono g.cpre := by
  intro s t hst x ⟨hp, a, he, hn, hall⟩
  exact ⟨hp, a, he, hn, fun y hy => hst y (hall y hy)⟩

theorem reachOp_mono : SetMono g.reachOp := by
  intro s t hst x hx
  rcases hx with ht | hc
  · exact Or.inl ht
  · exact Or.inr (g.cpre_mono s t hst x hc)

theorem win_succ_subset_from (n : Nat) : SetSub (g.win n) (g.win (n + 1)) :=
  fun _ hx => Or.inl hx

theorem win_mono {m n : Nat} (hmn : m ≤ n) : SetSub (g.win m) (g.win n) := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; exact fun _ h => h
  | succ n ih =>
    by_cases hm : m ≤ n
    · exact fun x hx => g.win_succ_subset_from n x (ih hm x hx)
    · have : m = n + 1 := by omega
      subst this; exact fun _ h => h

theorem target_subset_win (n : Nat) : SetSub g.target (g.win n) :=
  g.win_mono (Nat.zero_le n)

theorem win_subset_safe (n : Nat) : SetSub (g.win n) g.safe := by
  induction n with
  | zero => exact g.target_subset
  | succ n ih =>
    rintro x (hw | hc)
    · exact ih x hw
    · exact hc.1

theorem win_subset_winning (n : Nat) : SetSub (g.win n) g.winning :=
  fun _ hx => ⟨n, hx⟩

theorem winning_subset_safe : SetSub g.winning g.safe :=
  fun x ⟨n, hn⟩ => g.win_subset_safe n x hn

theorem win_subset_reachOp_current (n : Nat) : SetSub (g.win n) (g.reachOp (g.win n)) := by
  induction n with
  | zero => exact fun _ hx => Or.inl hx
  | succ n ih =>
    rintro x (hw | hc)
    · rcases ih x hw with ht | hcp
      · exact Or.inl ht
      · exact Or.inr (g.cpre_mono _ _ (g.win_succ_subset_from n) x hcp)
    · exact Or.inr (g.cpre_mono _ _ (g.win_succ_subset_from n) x hc)

theorem win_succ_eq_reachOp (n : Nat) : SetEq (g.win (n + 1)) (g.reachOp (g.win n)) := fun x =>
  ⟨fun hx => hx.elim (g.win_subset_reachOp_current n x) Or.inr,
   fun hx => hx.elim (fun ht => Or.inl (g.target_subset_win n x ht)) Or.inr⟩

/-- Unified generator theorem (Investigation A): `reachOp` is Scott-continuous
    because every action has a finite `List X` of outcomes. -/
theorem reachOp_scottContinuous : ScottContinuous g.reachOp := by
  intro C hCh x
  have hMonoIdx : ∀ a b, a ≤ b → SetSub (C a) (C b) := by
    intro a b hab
    induction hab with
    | refl => exact fun _ h => h
    | step _ ih => exact fun y hy => hCh _ y (ih y hy)
  constructor
  · rintro (ht | ⟨hp, a, he, hn, hall⟩)
    · exact ⟨0, Or.inl ht⟩
    · have hList : ∀ (ys : List X), (∀ y ∈ ys, ∃ k, C k y) → ∃ k, ∀ y ∈ ys, C k y :=
        list_uniform_bound (fun h => hMonoIdx _ _ h)
      obtain ⟨k, hk⟩ := hList (g.outcomes x a) hall
      exact ⟨k, Or.inr ⟨hp, a, he, hn, hk⟩⟩
  · rintro ⟨k, ht | ⟨hp, a, he, hn, hall⟩⟩
    · exact Or.inl ht
    · exact Or.inr ⟨hp, a, he, hn, fun y hy => ⟨k, hall y hy⟩⟩

private theorem iterSet_succ_eq_win : ∀ n, SetEq (iterSet g.reachOp (n + 1)) (g.win n)
  | 0 => fun x =>
    ⟨fun h => h.elim id (fun ⟨_, a, _, hn, hall⟩ =>
      match ho : g.outcomes x a with
      | [] => False.elim (hn ho)
      | y :: _ => False.elim (hall y (by rw [ho]; exact List.mem_cons_self ..))),
     fun h => Or.inl h⟩
  | n + 1 => fun x => by
    have ih := iterSet_succ_eq_win n
    have hEqC : g.cpre (iterSet g.reachOp (n + 1)) x ↔ g.cpre (g.win n) x :=
      ⟨fun ⟨hp, a, he, hn, hall⟩ => ⟨hp, a, he, hn, fun y hy => (ih y).mp (hall y hy)⟩,
       fun ⟨hp, a, he, hn, hall⟩ => ⟨hp, a, he, hn, fun y hy => (ih y).mpr (hall y hy)⟩⟩
    exact Iff.intro
      (fun h => h.elim Or.inl (fun hc => Or.inr (hEqC.mp hc)))
      (fun h => h.elim Or.inl (fun hc => Or.inr (hEqC.mpr hc)))
      |>.trans (g.win_succ_eq_reachOp n x).symm

/-- `winning` equals `InfiniteFixedPoints.lfpSet g.reachOp` via Kleene's theorem. -/
theorem winning_eq_lfpSet : SetEq g.winning (lfpSet g.reachOp) := fun x => by
  have hOm : g.winning x ↔ omegaLim g.reachOp x := by
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, (g.iterSet_succ_eq_win n x).mpr hn⟩
    · rintro ⟨k, hk⟩
      cases k with
      | zero => exact False.elim hk
      | succ n => exact ⟨n, (g.iterSet_succ_eq_win n x).mp hk⟩
  exact hOm.trans (kleene_lfp_eq g.reachOp g.reachOp_mono g.reachOp_scottContinuous x)

theorem winning_fixed : SetEq (g.reachOp g.winning) g.winning := fun x => by
  have hL := g.winning_eq_lfpSet
  have hF := lfpSet_is_fixed g.reachOp g.reachOp_mono x
  have hR : g.reachOp g.winning x ↔ g.reachOp (lfpSet g.reachOp) x :=
    ⟨fun h => g.reachOp_mono _ _ (fun y hy => (hL y).mp hy) x h,
     fun h => g.reachOp_mono _ _ (fun y hy => (hL y).mpr hy) x h⟩
  exact hR.trans (hF.trans (hL x).symm)

theorem winning_is_least_fixed_point :
    SetEq (g.reachOp g.winning) g.winning ∧
    ∀ s : Set X, SetEq (g.reachOp s) s → SetSub g.winning s :=
  ⟨g.winning_fixed, fun s hs x hx =>
    lfpSet_least g.reachOp s (fun y hy => (hs y).mp hy) x ((g.winning_eq_lfpSet x).mp hx)⟩

theorem exists_stable_layer (xs : List X) (hcov : ∀ x : X, x ∈ xs) :
    ∃ n, SetEq (g.win (n + 1)) (g.win n) := by
  let rel := xs.filter (fun x => @decide (g.winning x) (Classical.propDecidable _))
  obtain ⟨n, hn⟩ := list_uniform_bound (fun h => g.win_mono h) rel (fun x hx => by
    have hw := (List.mem_filter.mp hx).2
    exact @of_decide_eq_true _ (Classical.propDecidable _) hw)
  have heq : SetEq (g.win n) g.winning := fun x =>
    ⟨fun hx => ⟨n, hx⟩, fun hw => hn x (List.mem_filter.mpr ⟨hcov x,
      @decide_eq_true _ (Classical.propDecidable _) hw⟩)⟩
  refine ⟨n, fun x => ?_⟩
  constructor
  · intro hx
    have hr := (g.win_succ_eq_reachOp n x).mp hx
    have hr' := g.reachOp_mono _ _ (fun y hy => (heq y).mp hy) x hr
    exact (heq x).mpr ((g.winning_fixed x).mp hr')
  · exact g.win_succ_subset_from n x

theorem stable_layer_is_least_fixed_point {k : Nat} (hk : SetEq (g.win (k + 1)) (g.win k)) :
    SetEq (g.reachOp (g.win k)) (g.win k) ∧
    ∀ s : Set X, SetEq (g.reachOp s) s → SetSub (g.win k) s := by
  have heq : SetEq (g.win k) g.winning := fun x =>
    ⟨fun hx => ⟨k, hx⟩, fun hw =>
      lfpSet_least g.reachOp (g.win k) (fun y hy => (hk y).mp ((g.win_succ_eq_reachOp k y).mpr hy))
        x ((g.winning_eq_lfpSet x).mp hw)⟩
  refine ⟨fun x => (g.win_succ_eq_reachOp k x).symm.trans (hk x), fun s hs x hx =>
    g.winning_is_least_fixed_point.2 s hs x ((heq x).mp hx)⟩

/-! ### Positional determinacy (`004` core new theorem) -/

def GuaranteesWithin (σ : Controller X A) : Nat → List X → X → Prop
  | 0, _, x => g.target x
  | n + 1, h, x =>
    g.target x ∨ (g.safe x ∧ ∃ a, σ h x = some a ∧ g.enabled x a ∧
      ∀ y ∈ g.outcomes x a, GuaranteesWithin σ n (x :: h) y)

theorem win_of_guaranteesWithin (σ : Controller X A) :
    ∀ n h x, g.GuaranteesWithin σ n h x → g.win n x
  | 0, _, _, hx => hx
  | n + 1, h, x, hx =>
    (g.win_succ_eq_reachOp n x).mpr <|
      hx.elim Or.inl fun ⟨hp, a, _, he, hall⟩ =>
        Or.inr ⟨hp, a, he, g.enabled_nonempty x a he,
          fun y hy => win_of_guaranteesWithin σ n (x :: h) y (hall y hy)⟩

private theorem exists_min_nat (p : Nat → Prop) : (∃ n, p n) → ∃ m, p m ∧ ∀ k, p k → m ≤ k := by
  rintro ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k, k < n ∧ p k
    · obtain ⟨k, hkn, hk⟩ := hlt
      exact ih k hkn hk
    · refine ⟨n, hn, fun k hk => Classical.byContradiction fun hgt =>
        hlt ⟨k, by omega, hk⟩⟩

noncomputable def rank (x : X) : Nat :=
  letI := Classical.propDecidable (∃ n, g.win n x)
  if h : ∃ n, g.win n x then Classical.choose (exists_min_nat (fun n => g.win n x) h) else 0

theorem mem_win_rank {x : X} (hx : g.winning x) : g.win (rank g x) x := by
  unfold rank
  have hEx : ∃ n, g.win n x := hx
  rw [dite_eq_left hEx]
  exact (Classical.choose_spec (exists_min_nat (fun n => g.win n x) hEx)).1

theorem rank_le_of_mem_win {x : X} {n : Nat} (hx : g.win n x) : rank g x ≤ n := by
  have hw : ∃ m, g.win m x := ⟨n, hx⟩
  unfold rank
  rw [dite_eq_left hw]
  exact (Classical.choose_spec (exists_min_nat (fun m => g.win m x) hw)).2 n hx

theorem exists_rank_decreasing_action {x : X} (hx : g.winning x) (ht : ¬ g.target x) :
    ∃ a, g.Good x a (fun y => g.winning y ∧ rank g y < rank g x) := by
  have hmin := mem_win_rank g hx
  cases hr : rank g x with
  | zero => rw [hr] at hmin; exact False.elim (ht hmin)
  | succ k =>
    rw [hr] at hmin
    rcases (g.win_succ_eq_reachOp k x).mp hmin with htar | ⟨_, a, he, hn, hall⟩
    · exact False.elim (ht htar)
    · exact ⟨a, he, hn, fun y hy =>
        ⟨⟨k, hall y hy⟩, Nat.lt_succ_of_le (rank_le_of_mem_win g (hall y hy))⟩⟩

noncomputable def memoryless (x : X) : Option A :=
  letI := Classical.propDecidable (g.winning x ∧ ¬ g.target x)
  if h : g.winning x ∧ ¬ g.target x then
    some (Classical.choose (exists_rank_decreasing_action g h.1 h.2))
  else none

theorem memoryless_guarantees : ∀ (n : Nat) (h : List X) (x : X),
    g.win n x → g.GuaranteesWithin (fun _ => memoryless g) n h x
  | 0, _, _, hx => hx
  | n + 1, h, x, hx => by
    by_cases ht : g.target x
    · exact Or.inl ht
    · have hcond : g.winning x ∧ ¬ g.target x := ⟨⟨n + 1, hx⟩, ht⟩
      letI := Classical.propDecidable (g.winning x ∧ ¬ g.target x)
      let a := Classical.choose (exists_rank_decreasing_action g hcond.1 hcond.2)
      have ha : memoryless g x = some a := by unfold memoryless; rw [dite_eq_left hcond]
      obtain ⟨he, _, hall⟩ := Classical.choose_spec (exists_rank_decreasing_action g hcond.1 hcond.2)
      refine Or.inr ⟨g.win_subset_safe (n + 1) x hx, a, ha, he, fun y hy => ?_⟩
      obtain ⟨hyw, hlt⟩ := hall y hy
      have hxrk := rank_le_of_mem_win g hx
      exact memoryless_guarantees n (x :: h) y (g.win_mono (by omega) y (mem_win_rank g hyw))

theorem memoryless_wins_from_winning {x : X} (hx : g.winning x) :
    g.GuaranteesWithin (fun _ => memoryless g) (rank g x) [] x :=
  memoryless_guarantees g (rank g x) [] x (mem_win_rank g hx)

theorem win_iff_strategy_within (n : Nat) (h : List X) (x : X) :
    g.win n x ↔ ∃ σ : Controller X A, g.GuaranteesWithin σ n h x :=
  ⟨fun hx => ⟨fun _ => memoryless g, memoryless_guarantees g n h x hx⟩,
   fun ⟨σ, hs⟩ => win_of_guaranteesWithin g σ n h x hs⟩

theorem winning_iff_bounded_strategy (h : List X) (x : X) :
    g.winning x ↔ ∃ σ : Controller X A, ∃ n, g.GuaranteesWithin σ n h x :=
  ⟨fun ⟨n, hx⟩ => ⟨fun _ => memoryless g, n, memoryless_guarantees g n h x hx⟩,
   fun ⟨σ, n, hs⟩ => ⟨n, win_of_guaranteesWithin g σ n h x hs⟩⟩

end Arena

structure IsObstructionRegion {X A : Type} (g : Arena X A) (r : Set X) : Prop where
  subset_safe : SetSub r g.safe
  avoids_target : ∀ x, r x → ¬ g.target x
  reply : ∀ x, r x → ∀ a, g.enabled x a → ∃ y ∈ g.outcomes x a, ¬ g.safe y ∨ r y

namespace Arena

variable {X A : Type} (g : Arena X A)

theorem obstruction_disjoint_win {r : Set X} (hr : IsObstructionRegion g r) :
    ∀ n x, r x → ¬ g.win n x
  | 0, x, hx, hw => hr.avoids_target x hx hw
  | n + 1, x, hx, hw => by
    rcases (g.win_succ_eq_reachOp n x).mp hw with ht | ⟨_, a, he, _, hall⟩
    · exact hr.avoids_target x hx ht
    · obtain ⟨y, hy, hbad⟩ := hr.reply x hx a he
      rcases hbad with hns | hyr
      · exact hns (g.win_subset_safe n y (hall y hy))
      · exact obstruction_disjoint_win hr n y hyr (hall y hy)

theorem losingRegion_is_greatest_obstruction :
    IsObstructionRegion g g.losingRegion ∧
    ∀ r, IsObstructionRegion g r → SetSub r g.losingRegion := by
  refine ⟨⟨fun _ hx => hx.1, fun x hx ht => hx.2 ⟨0, ht⟩, fun x hx a he => ?_⟩,
    fun r hr x hx => ⟨hr.subset_safe x hx, fun ⟨n, hn⟩ => g.obstruction_disjoint_win hr n x hx hn⟩⟩
  exact Classical.byContradiction fun hnone => by
    have hall : ∀ y ∈ g.outcomes x a, g.winning y := fun y hy =>
      Classical.byContradiction fun hnw =>
        hnone ⟨y, hy,
          if hsy : @decide (g.safe y) (Classical.propDecidable _) = true then
            Or.inr ⟨@of_decide_eq_true _ (Classical.propDecidable _) hsy, hnw⟩
          else Or.inl (fun hs => hsy (@decide_eq_true _ (Classical.propDecidable _) hs))⟩
    have hcpre : g.cpre g.winning x := ⟨hx.1, a, he, g.enabled_nonempty x a he, hall⟩
    exact hx.2 ((g.winning_fixed x).mp (Or.inr hcpre))

theorem obstruction_prevents_guarantee {r : Set X} (hr : IsObstructionRegion g r)
    {x : X} (hx : r x) (σ : Controller X A) (h : List X) :
    ¬ ∃ n, g.GuaranteesWithin σ n h x :=
  fun ⟨n, hn⟩ => g.obstruction_disjoint_win hr n x hx (g.win_of_guaranteesWithin σ n h x hn)

structure AddsActions {B : Type} (old : Arena X A) (new : Arena X B) where
  old_actions : A → B
  same_safe : old.safe = new.safe
  same_target : old.target = new.target
  enabled_old : ∀ x a, old.enabled x a ↔ new.enabled x (old_actions a)
  outcomes_old : ∀ x a, old.outcomes x a = new.outcomes x (old_actions a)

structure RestrictsOutcomes (old restricted : Arena X A) where
  same_safe : old.safe = restricted.safe
  same_target : old.target = restricted.target
  same_enabled : ∀ x a, old.enabled x a ↔ restricted.enabled x a
  outcomes_subset : ∀ x a y, y ∈ restricted.outcomes x a → y ∈ old.outcomes x a

theorem winning_mono_adds_actions {B : Type} {h : Arena X B} (e : AddsActions g h) :
    SetSub g.winning h.winning := by
  have hstep : ∀ n, SetSub (g.win n) (h.win n) := by
    intro n; induction n with
    | zero => intro x hx; change h.target x; rw [← e.same_target]; exact hx
    | succ n ih =>
      rintro x (hw | ⟨hp, a, he, hn, hall⟩)
      · exact Or.inl (ih x hw)
      · exact Or.inr ⟨e.same_safe ▸ hp, e.old_actions a, (e.enabled_old x a).mp he,
          e.outcomes_old x a ▸ hn, fun y hy => ih y (hall y (e.outcomes_old x a ▸ hy))⟩
  exact fun x ⟨n, hn⟩ => ⟨n, hstep n x hn⟩

theorem winning_mono_restricts_outcomes {h : Arena X A} (r : RestrictsOutcomes g h) :
    SetSub g.winning h.winning := by
  have hstep : ∀ n, SetSub (g.win n) (h.win n) := by
    intro n; induction n with
    | zero => intro x hx; change h.target x; rw [← r.same_target]; exact hx
    | succ n ih =>
      rintro x (hw | ⟨hp, a, he, _, hall⟩)
      · exact Or.inl (ih x hw)
      · have he' := (r.same_enabled x a).mp he
        exact Or.inr ⟨r.same_safe ▸ hp, a, he', h.enabled_nonempty x a he',
          fun y hy => ih y (hall y (r.outcomes_subset x a y hy))⟩
  exact fun x ⟨n, hn⟩ => ⟨n, hstep n x hn⟩

end Arena

def OneStepWinningAction {X A : Type} (g : Arena X A) (x : X) (a : A) : Prop :=
  g.target x ∨ g.Good x a g.target

theorem adding_outcomes_can_destroy_winning :
    let simpleOld : Arena Bool Unit := {
      enabled := fun _ _ => True
      outcomes := fun _ _ => [true]
      enabled_nonempty := fun _ _ _ => List.cons_ne_nil _ _
      safe := fun _ => True
      target := fun x => x = true
      target_subset := fun _ _ => trivial
    }
    let simpleExpanded : Arena Bool Unit := {
      enabled := fun _ _ => True
      outcomes := fun x _ => if x = false then [false, true] else [true]
      enabled_nonempty := fun x _ _ => by cases x <;> simp
      safe := fun _ => True
      target := fun x => x = true
      target_subset := fun _ _ => trivial
    }
    simpleOld.winning false ∧ ¬ simpleExpanded.winning false ∧
    (¬ ∃ σ : Controller Bool Unit, ∃ n, simpleExpanded.GuaranteesWithin σ n [] false) := by
  intro simpleOld simpleExpanded
  have hOld : simpleOld.winning false :=
    ⟨1, Or.inr ⟨trivial, (), trivial, List.cons_ne_nil _ _, fun y hy => by
      simp [simpleOld] at hy; exact hy⟩⟩
  have hTrap : IsObstructionRegion simpleExpanded (fun x => x = false) :=
    ⟨(fun _ _ => trivial),
     (fun x hx ht => by rw [hx] at ht; cases ht),
     (fun x hx _ _ => ⟨false, by rw [hx]; simp [simpleExpanded], Or.inr rfl⟩)⟩
  have hLose : ¬ simpleExpanded.winning false := fun ⟨n, hn⟩ =>
    simpleExpanded.obstruction_disjoint_win hTrap n false rfl hn
  exact ⟨hOld, hLose, fun ⟨σ, n, hs⟩ => hLose ⟨n, simpleExpanded.win_of_guaranteesWithin σ n [] false hs⟩⟩

theorem observationArena_no_observation_policy_wins_both :
    let g : Arena (Fin 3) Bool := {
      enabled := fun _ _ => True
      outcomes := fun x a =>
        if x.val = 2 then [⟨2, by omega⟩]
        else if x.val = 0 then (if a then [⟨0, by omega⟩] else [⟨2, by omega⟩])
        else (if a then [⟨2, by omega⟩] else [⟨1, by omega⟩])
      enabled_nonempty := fun x a _ => by
        cases x with | mk xv hxv =>
          have : xv = 0 ∨ xv = 1 ∨ xv = 2 := by omega
          rcases this with rfl | rfl | rfl <;> cases a <;> simp
      safe := fun _ => True
      target := fun x => x.val = 2
      target_subset := fun _ _ => trivial
    }
    let obs : Fin 3 → Bool := fun x => decide (x.val = 2)
    (∀ x : Fin 3, ∃ a : Bool, OneStepWinningAction g x a) ∧
    (∀ π : Bool → Bool,
      ¬ (OneStepWinningAction g ⟨0, by omega⟩ (π (obs ⟨0, by omega⟩)) ∧
         OneStepWinningAction g ⟨1, by omega⟩ (π (obs ⟨1, by omega⟩)))) := by
  intro g obs
  refine ⟨fun x => ?_, fun π ⟨h0, h1⟩ => ?_⟩
  · cases x with | mk xv hxv =>
      have : xv = 0 ∨ xv = 1 ∨ xv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact ⟨false, Or.inr ⟨trivial, by simp [g], fun y hy => by simp [g] at hy; rw [hy]; rfl⟩⟩
      · exact ⟨true, Or.inr ⟨trivial, by simp [g], fun y hy => by simp [g] at hy; rw [hy]; rfl⟩⟩
      · exact ⟨false, Or.inl rfl⟩
  · change OneStepWinningAction g ⟨0, by omega⟩ (π false) at h0
    change OneStepWinningAction g ⟨1, by omega⟩ (π false) at h1
    cases hπ : π false with
    | false =>
      rw [hπ] at h1
      rcases h1 with ht | hgood
      · simp [g] at ht
      · have := hgood.2.2 ⟨1, by omega⟩ (by simp [g]); simp [g] at this
    | true =>
      rw [hπ] at h0
      rcases h0 with ht | hgood
      · simp [g] at ht
      · have := hgood.2.2 ⟨0, by omega⟩ (by simp [g]); simp [g] at this

/-! ## 3. Common generator reduction (Investigation A: `003` embeds into `004`) -/

def detArena {X : Type} (E : X → X → Prop) (P T : Set X) : Arena X X where
  enabled x y := E x y ∧ P y
  outcomes _ y := [y]
  enabled_nonempty _ _ _ := List.cons_ne_nil _ _
  safe := P
  target x := T x ∧ P x
  target_subset _ hx := hx.2

theorem detArena_winning_iff_protectedRepair {X : Type} (E : X → X → Prop) (P T : Set X) (s : X) :
    (detArena E P T).winning s ↔ ProtectedRepair E P T s := by
  constructor
  · rintro ⟨n, hn⟩
    have hstep : ∀ k u, (detArena E P T).win k u → ProtectedRepair E P T u := by
      intro k; induction k with
      | zero => intro u ⟨hT, hP⟩; exact ⟨u, hT, ProtectedPath.refl hP⟩
      | succ k ih =>
        rintro u (hw | ⟨hPu, y, ⟨hE, hPy⟩, _, hall⟩)
        · exact ih u hw
        · obtain ⟨t, hTt, hpy⟩ := ih y (hall y (List.mem_cons_self ..))
          exact ⟨t, hTt, protectedPath_prepend hE hPu hPy hpy⟩
    exact hstep n s hn
  · rintro ⟨t, hTt, hp⟩
    have hwinTarget : (detArena E P T).winning t := ⟨0, hTt, protectedPath_target_mem hp⟩
    have hstep : ∀ u v, ProtectedPath E P u v → (detArena E P T).winning v →
        (detArena E P T).winning u := by
      intro u v h
      induction h with
      | refl _ => exact id
      | @tail b c _ hbc hb hc ih =>
        intro ⟨n, hn⟩
        exact ih ⟨n + 1, Or.inr ⟨hb, c, ⟨hbc, hc⟩, List.cons_ne_nil _ _, fun w hw => by
          have : w = c := List.mem_singleton.mp hw; subst this; exact hn⟩⟩
    exact hstep s t hp hwinTarget

theorem detArena_obstruction_iff_negativeObstruction {X : Type} (E : X → X → Prop)
    (P T : Set X) (s : X) (I : Set X) :
    (IsObstructionRegion (detArena E P T) I ∧ I s) ↔ NegativeObstruction E P T s I := by
  constructor
  · rintro ⟨hobs, hsI⟩
    refine ⟨⟨hobs.subset_safe, fun x y hx hy hxy => ?_⟩, hsI,
      fun t ht hT => hobs.avoids_target t ht ⟨hT, hobs.subset_safe t ht⟩⟩
    obtain ⟨u, hu, hbad⟩ := hobs.reply x hx y ⟨hxy, hy⟩
    have : u = y := List.mem_singleton.mp hu
    subst this
    exact hbad.elim (fun hnp => False.elim (hnp hy)) id
  · rintro ⟨⟨hsub, hcl⟩, hsI, hdis⟩
    refine ⟨{
      subset_safe := hsub
      avoids_target := fun x hx hT => hdis x hx hT.1
      reply := fun x hx y hxy => ⟨y, List.mem_cons_self .., Or.inr (hcl x y hx hxy.2 hxy.1)⟩
    }, hsI⟩

/-! ## 4. Role B separations on `004` (Investigation B) -/

/-- Infinite branching breaks `ω`-iteration closure: `none` has `lfpSet = true`
    and `cpreInf winningInf none`, yet `¬ ∃ n, winInf n none`. -/
theorem inf_branching_breaks_omega_winning :
    let reachOpInf : Set (Option Nat) → Set (Option Nat) := fun s x =>
      match x with
      | some n => n = 0 ∨ ∃ m, n = m + 1 ∧ s (some m)
      | none => ∀ n : Nat, s (some n)
    let winInf : Nat → Set (Option Nat) := iterSet reachOpInf
    lfpSet reachOpInf none ∧
    (∀ n : Nat, winInf (n + 1) (some n)) ∧
    (∀ k : Nat, ¬ winInf k none) :=
  ⟨omega_iter_misses_transfinite_lfp.2.2,
   fun n => (iterSet_optOmegaOp_some_iff (n + 1) n).mpr (by omega),
   iterSet_optOmegaOp_none_false⟩

/-- Dropping `enabled_nonempty` lets a non-target state satisfy `Good` vacuously
    with an empty outcome list. -/
theorem empty_outcomes_vacuous_win_countermodel :
    let outcomes : Bool → Unit → List Bool := fun _ _ => []
    (∀ y ∈ outcomes false (), y = true) ∧
    (¬ ∃ y ∈ outcomes false (), y = true) :=
  ⟨(fun _ h => by cases h), (fun ⟨_, h, _⟩ => by cases h)⟩

end AnomalonV000.GeneralRepairAndGames
