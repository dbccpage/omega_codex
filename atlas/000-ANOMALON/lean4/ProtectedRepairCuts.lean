-- 003_protected_repair_cuts.lean
import Mathlib

universe u v

namespace DirectedProtectedRepair

variable {X : Type u}

inductive ProtectedPath {X : Type u} (E : X → X → Prop) (P : Set X) :
    X → X → Prop where
  | refl {x : X} (hx : x ∈ P) : ProtectedPath E P x x
  | tail {x y z : X} (hxy : ProtectedPath E P x y)
      (hyz : E y z) (hy : y ∈ P) (hz : z ∈ P) :
      ProtectedPath E P x z

def ProtectedRepair (E : X → X → Prop) (P T : Set X) (s : X) : Prop :=
  ∃ t, t ∈ T ∧ ProtectedPath E P s t

def ProtectedClosed (E : X → X → Prop) (P I : Set X) : Prop :=
  (∀ x, x ∈ I → x ∈ P) ∧
    (∀ x y, x ∈ I → y ∈ P → E x y → y ∈ I)

def NegativeObstruction (E : X → X → Prop) (P T : Set X)
    (s : X) (I : Set X) : Prop :=
  ProtectedClosed E P I ∧ s ∈ I ∧ ∀ t, t ∈ I → t ∉ T

def ProtectedReachableSet (E : X → X → Prop) (P : Set X)
    (s : X) : Set X :=
  {x | ProtectedPath E P s x}

def ProtectedAvoidSet (E : X → X → Prop) (P T : Set X) : Set X :=
  {x | x ∈ P ∧ ∀ t, t ∈ T → ¬ ProtectedPath E P x t}

theorem protectedPath_source_mem {E : X → X → Prop} {P : Set X}
    {x y : X} (hpath : ProtectedPath E P x y) : x ∈ P := by
  induction hpath with
  | refl hx => exact hx
  | tail hxy hyz hy hz ih => exact ih

theorem protectedPath_target_mem {E : X → X → Prop} {P : Set X}
    {x y : X} (hpath : ProtectedPath E P x y) : y ∈ P := by
  induction hpath with
  | refl hx => exact hx
  | tail hxy hyz hy hz ih => exact hz

theorem protectedPath_append {E : X → X → Prop} {P : Set X}
    {x y z : X} (hpath : ProtectedPath E P x y)
    (hyz : E y z) (hz : z ∈ P) : ProtectedPath E P x z :=
  ProtectedPath.tail hpath hyz (protectedPath_target_mem hpath) hz

theorem protectedPath_prepend {E : X → X → Prop} {P : Set X}
    {x y z : X} (hxy : E x y) (hx : x ∈ P) (hy : y ∈ P)
    (hyz : ProtectedPath E P y z) : ProtectedPath E P x z := by
  induction hyz with
  | refl hz =>
      exact ProtectedPath.tail (ProtectedPath.refl hx) hxy hx hy
  | tail hpath hedge hmid hend ih =>
      exact ProtectedPath.tail ih hedge hmid hend

theorem protectedPath_mono {E F : X → X → Prop} {P : Set X}
    {x y : X} (hEF : ∀ a b, E a b → F a b)
    (hpath : ProtectedPath E P x y) : ProtectedPath F P x y := by
  induction hpath with
  | refl hx => exact ProtectedPath.refl hx
  | tail hxy hyz hy hz ih =>
      exact ProtectedPath.tail ih (hEF _ _ hyz) hy hz

theorem protectedRepair_initial_mem {E : X → X → Prop} {P T : Set X}
    {s : X} (hrepair : ProtectedRepair E P T s) : s ∈ P := by
  rcases hrepair with ⟨t, ht, hpath⟩
  exact protectedPath_source_mem hpath

theorem protectedPath_preserves_closed {E : X → X → Prop} {P I : Set X}
    {x y : X} (hclosed : ProtectedClosed E P I) (hx : x ∈ I)
    (hpath : ProtectedPath E P x y) : y ∈ I := by
  induction hpath with
  | refl hx' => exact hx
  | tail hxy hedge hmid hend ih =>
      exact hclosed.2 _ _ ih hend hedge

theorem protectedRepair_failure_iff_obstruction
    {E : X → X → Prop} {P T : Set X} {s : X} (hs : s ∈ P) :
    ¬ ProtectedRepair E P T s ↔
      ∃ I : Set X, NegativeObstruction E P T s I := by
  constructor
  · intro hfail
    let I : Set X := ProtectedReachableSet E P s
    have hclosed : ProtectedClosed E P I := by
      constructor
      · intro x hx
        change ProtectedPath E P s x at hx
        exact protectedPath_target_mem hx
      · intro x y hx hy hxy
        change ProtectedPath E P s x at hx
        change ProtectedPath E P s y
        exact protectedPath_append hx hxy hy
    have hsI : s ∈ I := by
      change ProtectedPath E P s s
      exact ProtectedPath.refl hs
    have hdisjoint : ∀ t, t ∈ I → t ∉ T := by
      intro t ht htT
      change ProtectedPath E P s t at ht
      exact hfail ⟨t, htT, ht⟩
    exact ⟨I, hclosed, hsI, hdisjoint⟩
  · intro hex hrepair
    rcases hex with ⟨I, hclosed, hsI, hdisjoint⟩
    rcases hrepair with ⟨t, ht, hpath⟩
    exact hdisjoint t (protectedPath_preserves_closed hclosed hsI hpath) ht

theorem protectedRepair_failure_iff_unprotected_or_obstruction
    {E : X → X → Prop} {P T : Set X} {s : X} :
    ¬ ProtectedRepair E P T s ↔
      s ∉ P ∨ ∃ I : Set X, NegativeObstruction E P T s I := by
  classical
  constructor
  · intro hfail
    by_cases hs : s ∈ P
    · exact Or.inr
        ((protectedRepair_failure_iff_obstruction
          (E := E) (P := P) (T := T) (s := s) hs).mp hfail)
    · exact Or.inl hs
  · intro h
    rcases h with hs | hex
    · intro hrepair
      exact hs (protectedRepair_initial_mem hrepair)
    · intro hrepair
      rcases hex with ⟨I, hclosed, hsI, hdisjoint⟩
      rcases hrepair with ⟨t, ht, hpath⟩
      exact hdisjoint t (protectedPath_preserves_closed hclosed hsI hpath) ht

-- The initial state must be protected for the unqualified obstruction claim.
def counterP : Set Bool := ∅
def counterT : Set Bool := {true}
def counterE : Bool → Bool → Prop := fun _ _ => False

theorem counterexample_no_repair :
    ¬ ProtectedRepair counterE counterP counterT false := by
  intro hrepair
  rcases hrepair with ⟨t, ht, hpath⟩
  have hbad : false ∈ counterP := protectedPath_source_mem hpath
  simpa [counterP] using hbad

theorem counterexample_no_obstruction :
    ¬ ∃ I : Set Bool, NegativeObstruction counterE counterP counterT false I := by
  rintro ⟨I, hclosed, hsI, hdisjoint⟩
  have hbad : false ∈ counterP := hclosed.1 false hsI
  simpa [counterP] using hbad

theorem unconditional_failure_iff_counterexample :
    ¬ ((¬ ProtectedRepair counterE counterP counterT false) ↔
      ∃ I : Set Bool, NegativeObstruction counterE counterP counterT false I) := by
  intro hiff
  exact counterexample_no_obstruction (hiff.mp counterexample_no_repair)

theorem reachable_set_is_closed {E : X → X → Prop} {P : Set X} {s : X} :
    ProtectedClosed E P (ProtectedReachableSet E P s) := by
  constructor
  · intro x hx
    change ProtectedPath E P s x at hx
    exact protectedPath_target_mem hx
  · intro x y hx hy hxy
    change ProtectedPath E P s x at hx
    change ProtectedPath E P s y
    exact protectedPath_append hx hxy hy

theorem reachable_set_is_least {E : X → X → Prop} {P : Set X} {s : X}
    (hs : s ∈ P) :
    s ∈ ProtectedReachableSet E P s ∧
      ProtectedClosed E P (ProtectedReachableSet E P s) ∧
      ∀ I : Set X, ProtectedClosed E P I → s ∈ I →
        ProtectedReachableSet E P s ⊆ I := by
  refine ⟨?_, reachable_set_is_closed, ?_⟩
  · change ProtectedPath E P s s
    exact ProtectedPath.refl hs
  · intro I hclosed hsI x hx
    change ProtectedPath E P s x at hx
    exact protectedPath_preserves_closed hclosed hsI hx

theorem protected_avoid_set_is_greatest {E : X → X → Prop}
    {P T : Set X} :
    ProtectedClosed E P (ProtectedAvoidSet E P T) ∧
      (∀ x, x ∈ ProtectedAvoidSet E P T → x ∉ T) ∧
      ∀ I : Set X, ProtectedClosed E P I →
        (∀ x, x ∈ I → x ∉ T) →
        I ⊆ ProtectedAvoidSet E P T := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro x hx
      change x ∈ P ∧ (∀ t, t ∈ T → ¬ ProtectedPath E P x t) at hx
      exact hx.1
    · intro x y hx hy hxy
      change x ∈ P ∧ (∀ t, t ∈ T → ¬ ProtectedPath E P x t) at hx
      change y ∈ P ∧ (∀ t, t ∈ T → ¬ ProtectedPath E P y t)
      refine ⟨hy, ?_⟩
      intro t ht hyt
      exact hx.2 t ht (protectedPath_prepend hxy hx.1 hy hyt)
  · intro x hx hxT
    change x ∈ P ∧ (∀ t, t ∈ T → ¬ ProtectedPath E P x t) at hx
    exact hx.2 x hxT (ProtectedPath.refl hx.1)
  · intro I hclosed hdisjoint x hx
    change x ∈ P ∧ (∀ t, t ∈ T → ¬ ProtectedPath E P x t)
    refine ⟨hclosed.1 x hx, ?_⟩
    intro t ht hpath
    have htI : t ∈ I :=
      protectedPath_preserves_closed hclosed hx hpath
    exact hdisjoint t htI ht

theorem negative_obstruction_iff_between_extrema
    {E : X → X → Prop} {P T : Set X} {s : X} {I : Set X}
    (hs : s ∈ P) :
    NegativeObstruction E P T s I ↔
      ProtectedClosed E P I ∧
        ProtectedReachableSet E P s ⊆ I ∧
        I ⊆ ProtectedAvoidSet E P T := by
  constructor
  · rintro ⟨hclosed, hsI, hdisjoint⟩
    refine ⟨hclosed, ?_⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      change ProtectedPath E P s x at hx
      exact protectedPath_preserves_closed hclosed hsI hx
    · intro x hx
      change x ∈ P ∧ (∀ t, t ∈ T → ¬ ProtectedPath E P x t)
      refine ⟨hclosed.1 x hx, ?_⟩
      intro t ht hpath
      have htI : t ∈ I :=
        protectedPath_preserves_closed hclosed hx hpath
      exact hdisjoint t htI ht
  · rintro ⟨hclosed, hreach, havoid⟩
    refine ⟨hclosed, ?_, ?_⟩
    · have hsReach : s ∈ ProtectedReachableSet E P s := by
        change ProtectedPath E P s s
        exact ProtectedPath.refl hs
      exact hreach hsReach
    · intro t htI htT
      have htAvoid : t ∈ ProtectedAvoidSet E P T := havoid htI
      change t ∈ P ∧ (∀ u, u ∈ T → ¬ ProtectedPath E P t u) at htAvoid
      exact htAvoid.2 t htT (ProtectedPath.refl htAvoid.1)

theorem failure_iff_nonempty_obstruction_interval
    {E : X → X → Prop} {P T : Set X} {s : X} (hs : s ∈ P) :
    ¬ ProtectedRepair E P T s ↔
      ∃ I : Set X, ProtectedClosed E P I ∧
        ProtectedReachableSet E P s ⊆ I ∧
        I ⊆ ProtectedAvoidSet E P T := by
  constructor
  · intro hfail
    have hex :=
      (protectedRepair_failure_iff_obstruction
        (E := E) (P := P) (T := T) (s := s) hs).mp hfail
    rcases hex with ⟨I, hobs⟩
    exact ⟨I, (negative_obstruction_iff_between_extrema hs).mp hobs⟩
  · rintro ⟨I, hclosed, hreach, havoid⟩
    apply (protectedRepair_failure_iff_obstruction
      (E := E) (P := P) (T := T) (s := s) hs).mpr
    exact ⟨I, (negative_obstruction_iff_between_extrema hs).mpr
      ⟨hclosed, hreach, havoid⟩⟩

def EnabledTransition {A : Type v} (E0 : X → X → Prop)
    (Ecap : A → X → X → Prop) (B : Set A) : X → X → Prop :=
  fun x y => E0 x y ∨ ∃ a, a ∈ B ∧ Ecap a x y

abbrev ExistingObstruction (E0 : X → X → Prop) (P T : Set X)
    (s : X) (I : Set X) : Prop :=
  NegativeObstruction E0 P T s I

def CapabilityCut {A : Type v} (Ecap : A → X → X → Prop)
    (P I : Set X) : Set A :=
  {a | ∃ x y, x ∈ I ∧ x ∈ P ∧ y ∈ P ∧ y ∉ I ∧ Ecap a x y}

def HitsAllExistingCuts {A : Type v} (E0 : X → X → Prop)
    (Ecap : A → X → X → Prop) (B : Set A) (P T : Set X)
    (s : X) : Prop :=
  ∀ I : Set X, ExistingObstruction E0 P T s I →
    ∃ a, a ∈ B ∧ a ∈ CapabilityCut Ecap P I

theorem finite_capability_universe_is_finite {A : Type v} [Fintype A] :
    Finite A :=
  inferInstance

theorem enabledTransition_mono {A : Type v} {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B C : Set A} (hBC : B ⊆ C)
    {x y : X} :
    EnabledTransition E0 Ecap B x y →
      EnabledTransition E0 Ecap C x y := by
  intro hedge
  rcases hedge with h0 | ⟨a, ha, hcap⟩
  · exact Or.inl h0
  · exact Or.inr ⟨a, hBC ha, hcap⟩

theorem protectedRepair_mono {A : Type v} {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B C : Set A} {P T : Set X} {s : X}
    (hBC : B ⊆ C) :
    ProtectedRepair (EnabledTransition E0 Ecap B) P T s →
      ProtectedRepair (EnabledTransition E0 Ecap C) P T s := by
  rintro ⟨t, ht, hpath⟩
  have hEF : ∀ x y, EnabledTransition E0 Ecap B x y →
      EnabledTransition E0 Ecap C x y := by
    intro x y hedge
    exact enabledTransition_mono hBC hedge
  exact ⟨t, ht, protectedPath_mono hEF hpath⟩

theorem hitsAllExistingCuts_mono {A : Type v} {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B C : Set A} {P T : Set X}
    {s : X} (hBC : B ⊆ C) :
    HitsAllExistingCuts E0 Ecap B P T s →
      HitsAllExistingCuts E0 Ecap C P T s := by
  intro hcuts I hobs
  rcases hcuts I hobs with ⟨a, ha, hcut⟩
  exact ⟨a, hBC ha, hcut⟩

theorem existingObstruction_closed_when_cut_missed
    {A : Type v} {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B : Set A} {P T : Set X}
    {s : X} {I : Set X}
    (hobs : ExistingObstruction E0 P T s I)
    (hmiss : ∀ a, a ∈ B → a ∉ CapabilityCut Ecap P I) :
    ProtectedClosed (EnabledTransition E0 Ecap B) P I := by
  classical
  change NegativeObstruction E0 P T s I at hobs
  rcases hobs with ⟨hclosed, hsI, hdisjoint⟩
  constructor
  · exact hclosed.1
  · intro x y hx hy hedge
    rcases hedge with h0 | ⟨a, ha, hcap⟩
    · exact hclosed.2 x y hx hy h0
    · by_cases hyI : y ∈ I
      · exact hyI
      · exact False.elim
          (hmiss a ha ⟨x, y, hx, hclosed.1 x hx, hy, hyI, hcap⟩)

theorem enabledRepair_iff_hitsAllExistingCuts
    {A : Type v} {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B : Set A} {P T : Set X} {s : X}
    (hs : s ∈ P) :
    ProtectedRepair (EnabledTransition E0 Ecap B) P T s ↔
      HitsAllExistingCuts E0 Ecap B P T s := by
  classical
  constructor
  · intro hrepair I hobs
    by_contra hnoHit
    have hmiss : ∀ a, a ∈ B → a ∉ CapabilityCut Ecap P I := by
      intro a ha hcut
      exact hnoHit ⟨a, ha, hcut⟩
    have hclosedB :
        ProtectedClosed (EnabledTransition E0 Ecap B) P I :=
      existingObstruction_closed_when_cut_missed hobs hmiss
    rcases hobs with ⟨hclosed0, hsI, hdisjoint⟩
    rcases hrepair with ⟨t, htT, hpath⟩
    exact hdisjoint t
      (protectedPath_preserves_closed hclosedB hsI hpath) htT
  · intro hcuts
    by_contra hnotRepair
    have hobsB :
        ∃ I : Set X,
          NegativeObstruction (EnabledTransition E0 Ecap B) P T s I :=
      (protectedRepair_failure_iff_obstruction
        (E := EnabledTransition E0 Ecap B) (P := P) (T := T) (s := s) hs).mp
        hnotRepair
    rcases hobsB with ⟨I, hclosedB, hsI, hdisjoint⟩
    have hobs0 : ExistingObstruction E0 P T s I := by
      refine ⟨?_, hsI, hdisjoint⟩
      constructor
      · exact hclosedB.1
      · intro x y hx hy hedge
        exact hclosedB.2 x y hx hy (Or.inl hedge)
    rcases hcuts I hobs0 with ⟨a, ha, hcut⟩
    change ∃ x y, x ∈ I ∧ x ∈ P ∧ y ∈ P ∧
      y ∉ I ∧ Ecap a x y at hcut
    rcases hcut with ⟨x, y, hxI, hxP, hyP, hyNotI, hcap⟩
    have hyI : y ∈ I :=
      hclosedB.2 x y hxI hyP (Or.inr ⟨a, ha, hcap⟩)
    exact hyNotI hyI

theorem enabledRepair_iff_protected_and_hitsAll
    {A : Type v} {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B : Set A} {P T : Set X} {s : X} :
    ProtectedRepair (EnabledTransition E0 Ecap B) P T s ↔
      s ∈ P ∧ HitsAllExistingCuts E0 Ecap B P T s := by
  constructor
  · intro hrepair
    have hs : s ∈ P := protectedRepair_initial_mem hrepair
    refine ⟨hs, ?_⟩
    exact (enabledRepair_iff_hitsAllExistingCuts
      (E0 := E0) (Ecap := Ecap) (B := B)
      (P := P) (T := T) (s := s) hs).mp hrepair
  · rintro ⟨hs, hcuts⟩
    exact (enabledRepair_iff_hitsAllExistingCuts
      (E0 := E0) (Ecap := Ecap) (B := B)
      (P := P) (T := T) (s := s) hs).mpr hcuts

theorem empty_capability_cut_blocks_all_acquisitions
    {A : Type v} {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {P T : Set X} {s : X} {I : Set X}
    (hobs : ExistingObstruction E0 P T s I)
    (hempty : CapabilityCut Ecap P I = (∅ : Set A)) :
    ∀ B : Set A,
      ¬ ProtectedRepair (EnabledTransition E0 Ecap B) P T s := by
  intro B hrepair
  have hs : s ∈ P := by
    change NegativeObstruction E0 P T s I at hobs
    exact hobs.1.1 s hobs.2.1
  have hcuts : HitsAllExistingCuts E0 Ecap B P T s :=
    (enabledRepair_iff_hitsAllExistingCuts
      (E0 := E0) (Ecap := Ecap) (B := B)
      (P := P) (T := T) (s := s) hs).mp hrepair
  rcases hcuts I hobs with ⟨a, ha, hcut⟩
  have hnot : a ∉ CapabilityCut Ecap P I := by
    rw [hempty]
    simp
  exact hnot hcut

theorem empty_capability_cut_blocks_full_menu
    {A : Type v} {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {P T : Set X} {s : X} {I : Set X}
    (hobs : ExistingObstruction E0 P T s I)
    (hempty : CapabilityCut Ecap P I = (∅ : Set A)) :
    ¬ ProtectedRepair (EnabledTransition E0 Ecap (Set.univ : Set A)) P T s :=
  (empty_capability_cut_blocks_all_acquisitions hobs hempty) Set.univ

abbrev ExistsInitialTargetRepair (E : X → X → Prop) (P S T : Set X) : Prop :=
  ∃ s, s ∈ S ∧ ProtectedRepair E P T s

abbrev EveryInitialHasTargetRepair (E : X → X → Prop)
    (P S T : Set X) : Prop :=
  ∀ s, s ∈ S → ProtectedRepair E P T s

abbrev EveryInitialReachesEveryTarget (E : X → X → Prop)
    (P S T : Set X) : Prop :=
  ∀ s, s ∈ S → ∀ t, t ∈ T → ProtectedPath E P s t

theorem existsInitialTargetRepair_iff_cuts
    {A : Type v} {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B : Set A} {P S T : Set X} :
    ExistsInitialTargetRepair (EnabledTransition E0 Ecap B) P S T ↔
      ∃ s, s ∈ S ∧ s ∈ P ∧
        HitsAllExistingCuts E0 Ecap B P T s := by
  constructor
  · rintro ⟨s, hsS, hrepair⟩
    have hs : s ∈ P := protectedRepair_initial_mem hrepair
    refine ⟨s, hsS, hs, ?_⟩
    exact (enabledRepair_iff_hitsAllExistingCuts
      (E0 := E0) (Ecap := Ecap) (B := B)
      (P := P) (T := T) (s := s) hs).mp hrepair
  · rintro ⟨s, hsS, hs, hcuts⟩
    refine ⟨s, hsS, ?_⟩
    exact (enabledRepair_iff_hitsAllExistingCuts
      (E0 := E0) (Ecap := Ecap) (B := B)
      (P := P) (T := T) (s := s) hs).mpr hcuts

theorem everyInitialHasTargetRepair_iff_cuts
    {A : Type v} {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B : Set A} {P S T : Set X} :
    EveryInitialHasTargetRepair (EnabledTransition E0 Ecap B) P S T ↔
      ∀ s, s ∈ S →
        s ∈ P ∧ HitsAllExistingCuts E0 Ecap B P T s := by
  constructor
  · intro hall s hsS
    have hrepair :
        ProtectedRepair (EnabledTransition E0 Ecap B) P T s :=
      hall s hsS
    have hs : s ∈ P := protectedRepair_initial_mem hrepair
    exact ⟨hs, (enabledRepair_iff_hitsAllExistingCuts
      (E0 := E0) (Ecap := Ecap) (B := B)
      (P := P) (T := T) (s := s) hs).mp hrepair⟩
  · intro hcuts s hsS
    rcases hcuts s hsS with ⟨hs, hhit⟩
    exact (enabledRepair_iff_hitsAllExistingCuts
      (E0 := E0) (Ecap := Ecap) (B := B)
      (P := P) (T := T) (s := s) hs).mpr hhit

theorem protectedRepair_singleton_iff_path
    {E : X → X → Prop} {P : Set X} {s t : X} :
    ProtectedRepair E P ({t} : Set X) s ↔ ProtectedPath E P s t := by
  constructor
  · rintro ⟨u, hu, hp⟩
    exact (show u = t from hu) ▸ hp
  · intro hp
    exact ⟨t, rfl, hp⟩

end DirectedProtectedRepair

#print axioms DirectedProtectedRepair.enabledRepair_iff_hitsAllExistingCuts
