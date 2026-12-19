import Init
import One.«1.8.CapacityGenerator»

set_option autoImplicit false


/-!
# ANA-001 `SnAntiAdmission`: prohibition, withdrawal and readmission calculus (`Q-09`)

Standalone `Init`-only Lean 4.35.0 module inside `SnPresentation`.
`AuthorityEffect: None`.

A glyph ledger over a finite declared universe of glyphs. Each glyph has one status:
`absent`, `admitted`, `withdrawn`, or `prohibited`. Four events act on the ledger:

| Event | Applies when | Effect |
|---|---|---|
| `admit g` | `g` absent and its dependencies admitted | `g` admitted, fresh stock + 1 |
| `withdraw g` | `g` admitted, not protected, no admitted glyph depends on it | `g` withdrawn |
| `prohibit g` | `g` absent or withdrawn | `g` prohibited |
| `readmit g` | `g` withdrawn and its dependencies admitted | `g` admitted, fresh stock unchanged |

Every other case is refused with a typed `Refusal`, and a refusal leaves the ledger unchanged.

Results on these declared rules only:

- `withdrawal_reversible_prohibition_permanent`: a withdrawn glyph can be readmitted at zero
  fresh-glyph cost; a prohibited glyph stays prohibited under every event sequence.
- `run_preserves_closed`: every admitted glyph keeps its dependencies admitted.
- `run_keeps_protected`: an admitted protected glyph stays admitted.
- `run_accounting`: admitted count + withdrawn count ≤ cumulative fresh stock.
- `admit_live`, `withdraw_live`, `readmit_live`, `prohibit_live`: per-event counts, stated with
  `Aleph.Capacity.surviving`.
- `demand_erasure_is_not_satisfaction`: withdrawing a demand does not satisfy it.

This is one declared calculus. It does not show that these are the only reasonable rules.
-/

namespace Aleph.Erasure.AntiAdmission

open Aleph.Capacity (surviving)

/-! ## 1. Statuses, refusals, ledgers, events -/

inductive Status where
  | absent
  | admitted
  | withdrawn
  | prohibited
  deriving DecidableEq, Repr

inductive Refusal where
  | notAbsent
  | useReadmit
  | prohibitedGlyph
  | dependencyMissing
  | notAdmitted
  | protectedGlyph
  | dependentStillAdmitted
  | mustWithdrawFirst
  | alreadyProhibited
  | notWithdrawn
  deriving DecidableEq, Repr

/-- Duplicate-free list. -/
inductive NodupL {α : Type} : List α → Prop where
  | nil : NodupL []
  | cons {a : α} {l : List α} : a ∉ l → NodupL l → NodupL (a :: l)

/-- Declared finite glyph universe, dependencies, and protected glyphs. -/
structure Spec (G : Type) where
  univ        : List G
  complete    : ∀ g, g ∈ univ
  nodup       : NodupL univ
  deps        : G → List G
  isProtected : G → Bool

/-- Status of every glyph, plus the cumulative count of fresh admissions. -/
structure Ledger (G : Type) where
  status : G → Status
  fresh  : Nat

inductive Outcome (G : Type) where
  | applied (L : Ledger G)
  | refused (reason : Refusal)

inductive Event (G : Type) where
  | admit (g : G)
  | withdraw (g : G)
  | prohibit (g : G)
  | readmit (g : G)

variable {G : Type} [DecidableEq G]

def update (st : G → Status) (g : G) (x : Status) : G → Status :=
  fun h => if h = g then x else st h

theorem update_eq {st : G → Status} {g : G} {x : Status} : update st g x g = x := by
  show (if g = g then x else st g) = x
  split
  · rfl
  · next e => exact absurd rfl e

theorem update_ne {st : G → Status} {g h : G} {x : Status} (hne : h ≠ g) :
    update st g x h = st h := by
  show (if h = g then x else st h) = st h
  split
  · next e => exact absurd e hne
  · rfl

def Ledger.init : Ledger G := { status := fun _ => .absent, fresh := 0 }

def Ledger.set (L : Ledger G) (g : G) (x : Status) (f : Nat) : Ledger G :=
  { status := update L.status g x, fresh := f }

theorem set_fresh {L : Ledger G} {g : G} {x : Status} {f : Nat} : (L.set g x f).fresh = f := rfl

/-! ## 2. Side conditions -/

/-- Every dependency of `g` is admitted. -/
def DepsAdmitted (Sp : Spec G) (st : G → Status) (g : G) : Prop :=
  ∀ d ∈ Sp.deps g, st d = .admitted

instance (Sp : Spec G) (st : G → Status) (g : G) : Decidable (DepsAdmitted Sp st g) :=
  inferInstanceAs (Decidable (∀ d ∈ Sp.deps g, st d = .admitted))

/-- No admitted glyph depends on `g`. -/
def NoAdmittedDependent (Sp : Spec G) (st : G → Status) (g : G) : Prop :=
  ∀ h ∈ Sp.univ, st h = .admitted → ∀ d ∈ Sp.deps h, d ≠ g

instance (Sp : Spec G) (st : G → Status) (g : G) : Decidable (NoAdmittedDependent Sp st g) :=
  inferInstanceAs (Decidable (∀ h ∈ Sp.univ, st h = .admitted → ∀ d ∈ Sp.deps h, d ≠ g))

/-! ## 3. Event rules -/

def admitStep (Sp : Spec G) (L : Ledger G) (g : G) : Outcome G :=
  match L.status g with
  | .absent =>
    if DepsAdmitted Sp L.status g then .applied (L.set g .admitted (L.fresh + 1))
    else .refused .dependencyMissing
  | .admitted => .refused .notAbsent
  | .withdrawn => .refused .useReadmit
  | .prohibited => .refused .prohibitedGlyph

def withdrawStep (Sp : Spec G) (L : Ledger G) (g : G) : Outcome G :=
  match L.status g with
  | .admitted =>
    if Sp.isProtected g = true then .refused .protectedGlyph
    else if NoAdmittedDependent Sp L.status g then .applied (L.set g .withdrawn L.fresh)
    else .refused .dependentStillAdmitted
  | .absent => .refused .notAdmitted
  | .withdrawn => .refused .notAdmitted
  | .prohibited => .refused .prohibitedGlyph

def prohibitStep (L : Ledger G) (g : G) : Outcome G :=
  match L.status g with
  | .absent => .applied (L.set g .prohibited L.fresh)
  | .withdrawn => .applied (L.set g .prohibited L.fresh)
  | .admitted => .refused .mustWithdrawFirst
  | .prohibited => .refused .alreadyProhibited

def readmitStep (Sp : Spec G) (L : Ledger G) (g : G) : Outcome G :=
  match L.status g with
  | .withdrawn =>
    if DepsAdmitted Sp L.status g then .applied (L.set g .admitted L.fresh)
    else .refused .dependencyMissing
  | .absent => .refused .notWithdrawn
  | .admitted => .refused .notWithdrawn
  | .prohibited => .refused .prohibitedGlyph

def step (Sp : Spec G) (L : Ledger G) : Event G → Outcome G
  | .admit g => admitStep Sp L g
  | .withdraw g => withdrawStep Sp L g
  | .prohibit g => prohibitStep L g
  | .readmit g => readmitStep Sp L g

/-- Apply events in order; a refused event leaves the ledger unchanged. -/
def run (Sp : Spec G) : Ledger G → List (Event G) → Ledger G
  | L, [] => L
  | L, e :: es =>
    match step Sp L e with
    | .applied L' => run Sp L' es
    | .refused _ => run Sp L es

/-! ## 4. What an applied event looks like -/

theorem admitStep_applied {Sp : Spec G} {L L' : Ledger G} {g : G}
    (h : admitStep Sp L g = .applied L') :
    L.status g = .absent ∧ DepsAdmitted Sp L.status g ∧ L' = L.set g .admitted (L.fresh + 1) := by
  unfold admitStep at h
  split at h
  next hs =>
    split at h
    next hd => cases h; exact ⟨hs, hd, rfl⟩
    next => cases h
  all_goals cases h

theorem withdrawStep_applied {Sp : Spec G} {L L' : Ledger G} {g : G}
    (h : withdrawStep Sp L g = .applied L') :
    L.status g = .admitted ∧ Sp.isProtected g ≠ true ∧ NoAdmittedDependent Sp L.status g ∧
      L' = L.set g .withdrawn L.fresh := by
  unfold withdrawStep at h
  split at h
  next hs =>
    split at h
    next => cases h
    next hp =>
      split at h
      next hn => cases h; exact ⟨hs, hp, hn, rfl⟩
      next => cases h
  all_goals cases h

theorem prohibitStep_applied {L L' : Ledger G} {g : G}
    (h : prohibitStep L g = .applied L') :
    (L.status g = .absent ∨ L.status g = .withdrawn) ∧ L' = L.set g .prohibited L.fresh := by
  unfold prohibitStep at h
  split at h
  next hs => cases h; exact ⟨Or.inl hs, rfl⟩
  next hs => cases h; exact ⟨Or.inr hs, rfl⟩
  all_goals cases h

theorem readmitStep_applied {Sp : Spec G} {L L' : Ledger G} {g : G}
    (h : readmitStep Sp L g = .applied L') :
    L.status g = .withdrawn ∧ DepsAdmitted Sp L.status g ∧ L' = L.set g .admitted L.fresh := by
  unfold readmitStep at h
  split at h
  next hs =>
    split at h
    next hd => cases h; exact ⟨hs, hd, rfl⟩
    next => cases h
  all_goals cases h

/-- Any property kept by every applied event is kept by every run. -/
theorem run_preserves {Sp : Spec G} (P : Ledger G → Prop)
    (hstep : ∀ L L' e, P L → step Sp L e = .applied L' → P L') :
    ∀ (L : Ledger G) (es : List (Event G)), P L → P (run Sp L es)
  | L, [], hP => hP
  | L, e :: es, hP => by
    simp only [run]
    split
    next L' h => exact run_preserves P hstep L' es (hstep L L' e hP h)
    next => exact run_preserves P hstep L es hP

/-! ## 5. Prohibition is permanent; withdrawal is reversible -/

theorem step_keeps_prohibited {Sp : Spec G} {L L' : Ledger G} {e : Event G} {g : G}
    (hp : L.status g = .prohibited) (h : step Sp L e = .applied L') :
    L'.status g = .prohibited := by
  cases e with
  | admit g' =>
    obtain ⟨hs, _, rfl⟩ := admitStep_applied h
    show update L.status g' .admitted g = .prohibited
    by_cases hg : g = g'
    · subst hg; rw [hp] at hs; cases hs
    · rw [update_ne hg]; exact hp
  | withdraw g' =>
    obtain ⟨hs, _, _, rfl⟩ := withdrawStep_applied h
    show update L.status g' .withdrawn g = .prohibited
    by_cases hg : g = g'
    · subst hg; rw [hp] at hs; cases hs
    · rw [update_ne hg]; exact hp
  | prohibit g' =>
    obtain ⟨_, rfl⟩ := prohibitStep_applied h
    show update L.status g' .prohibited g = .prohibited
    by_cases hg : g = g'
    · subst hg; exact update_eq
    · rw [update_ne hg]; exact hp
  | readmit g' =>
    obtain ⟨hs, _, rfl⟩ := readmitStep_applied h
    show update L.status g' .admitted g = .prohibited
    by_cases hg : g = g'
    · subst hg; rw [hp] at hs; cases hs
    · rw [update_ne hg]; exact hp

theorem run_keeps_prohibited {Sp : Spec G} {g : G} (L : Ledger G) (es : List (Event G))
    (hp : L.status g = .prohibited) : (run Sp L es).status g = .prohibited :=
  run_preserves (Sp := Sp) (fun L => L.status g = .prohibited)
    (fun _ _ _ hP h => step_keeps_prohibited hP h) L es hp

theorem readmit_restores {Sp : Spec G} {L : Ledger G} {g : G}
    (hs : L.status g = .withdrawn) (hd : DepsAdmitted Sp L.status g) :
    step Sp L (.readmit g) = .applied (L.set g .admitted L.fresh) := by
  show readmitStep Sp L g = _
  unfold readmitStep
  split
  next =>
    split
    next => rfl
    next hn => exact absurd hd hn
  all_goals (rename_i hs'; rw [hs] at hs'; cases hs')

theorem withdrawal_reversible_prohibition_permanent (Sp : Spec G) (L : Ledger G) (g : G) :
    (L.status g = .withdrawn → DepsAdmitted Sp L.status g →
      ∃ L', step Sp L (.readmit g) = .applied L' ∧ L'.status g = .admitted ∧ L'.fresh = L.fresh) ∧
    (L.status g = .prohibited → ∀ es : List (Event G), (run Sp L es).status g = .prohibited) :=
  ⟨fun hs hd => ⟨L.set g .admitted L.fresh, readmit_restores hs hd, update_eq, rfl⟩,
   fun hp es => run_keeps_prohibited L es hp⟩

theorem readmit_zero_fresh {Sp : Spec G} {L L' : Ledger G} {g : G}
    (h : step Sp L (.readmit g) = .applied L') : L'.fresh = L.fresh := by
  obtain ⟨_, _, rfl⟩ := readmitStep_applied h
  rfl

theorem readmit_requires_withdrawn {Sp : Spec G} {L L' : Ledger G} {g : G}
    (h : step Sp L (.readmit g) = .applied L') : L.status g = .withdrawn :=
  (readmitStep_applied h).1

theorem step_fresh_monotone {Sp : Spec G} {L L' : Ledger G} {e : Event G}
    (h : step Sp L e = .applied L') : L.fresh ≤ L'.fresh := by
  cases e with
  | admit g' => obtain ⟨_, _, rfl⟩ := admitStep_applied h; exact Nat.le_succ _
  | withdraw g' => obtain ⟨_, _, _, rfl⟩ := withdrawStep_applied h; exact Nat.le_refl _
  | prohibit g' => obtain ⟨_, rfl⟩ := prohibitStep_applied h; exact Nat.le_refl _
  | readmit g' => obtain ⟨_, _, rfl⟩ := readmitStep_applied h; exact Nat.le_refl _

/-! ## 6. Dependent admissions and protected glyphs -/

/-- Every admitted glyph has its dependencies admitted. -/
def DepClosed (Sp : Spec G) (st : G → Status) : Prop :=
  ∀ h, st h = .admitted → ∀ d ∈ Sp.deps h, st d = .admitted

private theorem admitted_after_admit {Sp : Spec G} {st : G → Status} {g : G}
    (hc : DepClosed Sp st) (hd : DepsAdmitted Sp st g) :
    DepClosed Sp (update st g .admitted) := by
  intro x hx d hdm
  have hdA : st d = .admitted := by
    by_cases hxg : x = g
    · subst hxg; exact hd d hdm
    · rw [update_ne hxg] at hx; exact hc x hx d hdm
  by_cases hdg : d = g
  · subst hdg; exact update_eq
  · rw [update_ne hdg]; exact hdA

private theorem admitted_after_retire {Sp : Spec G} {st : G → Status} {g : G} {x : Status}
    (hx : x ≠ .admitted) (hc : DepClosed Sp st)
    (hfree : ∀ h, st h = .admitted → ∀ d ∈ Sp.deps h, d ≠ g) :
    DepClosed Sp (update st g x) := by
  intro y hy d hdm
  have hyg : y ≠ g := by
    intro e; subst e; rw [update_eq] at hy; exact hx hy
  rw [update_ne hyg] at hy
  rw [update_ne (hfree y hy d hdm)]
  exact hc y hy d hdm

theorem step_preserves_closed {Sp : Spec G} {L L' : Ledger G} {e : Event G}
    (hc : DepClosed Sp L.status) (h : step Sp L e = .applied L') : DepClosed Sp L'.status := by
  cases e with
  | admit g' =>
    obtain ⟨_, hd, rfl⟩ := admitStep_applied h
    exact admitted_after_admit hc hd
  | readmit g' =>
    obtain ⟨_, hd, rfl⟩ := readmitStep_applied h
    exact admitted_after_admit hc hd
  | withdraw g' =>
    obtain ⟨_, _, hn, rfl⟩ := withdrawStep_applied h
    exact admitted_after_retire (fun e => Status.noConfusion e) hc
      (fun y hy d hdm => hn y (Sp.complete y) hy d hdm)
  | prohibit g' =>
    obtain ⟨hs, rfl⟩ := prohibitStep_applied h
    refine admitted_after_retire (fun e => Status.noConfusion e) hc ?_
    intro y hy d hdm e
    subst e
    have hdA := hc y hy d hdm
    rcases hs with hs | hs <;> (rw [hdA] at hs; cases hs)

omit [DecidableEq G] in
theorem init_closed (Sp : Spec G) : DepClosed Sp (Ledger.init (G := G)).status := by
  intro h hh
  cases hh

theorem run_preserves_closed (Sp : Spec G) (es : List (Event G)) :
    DepClosed Sp (run Sp Ledger.init es).status :=
  run_preserves (Sp := Sp) (fun L => DepClosed Sp L.status)
    (fun _ _ _ hP h => step_preserves_closed hP h) Ledger.init es (init_closed Sp)

theorem step_keeps_protected {Sp : Spec G} {L L' : Ledger G} {e : Event G} {g : G}
    (hprot : Sp.isProtected g = true) (ha : L.status g = .admitted)
    (h : step Sp L e = .applied L') : L'.status g = .admitted := by
  cases e with
  | admit g' =>
    obtain ⟨_, _, rfl⟩ := admitStep_applied h
    show update L.status g' .admitted g = .admitted
    by_cases hg : g = g'
    · subst hg; exact update_eq
    · rw [update_ne hg]; exact ha
  | withdraw g' =>
    obtain ⟨_, hp, _, rfl⟩ := withdrawStep_applied h
    show update L.status g' .withdrawn g = .admitted
    by_cases hg : g = g'
    · subst hg; exact absurd hprot hp
    · rw [update_ne hg]; exact ha
  | prohibit g' =>
    obtain ⟨hs, rfl⟩ := prohibitStep_applied h
    show update L.status g' .prohibited g = .admitted
    by_cases hg : g = g'
    · subst hg; rcases hs with hs | hs <;> (rw [ha] at hs; cases hs)
    · rw [update_ne hg]; exact ha
  | readmit g' =>
    obtain ⟨_, _, rfl⟩ := readmitStep_applied h
    show update L.status g' .admitted g = .admitted
    by_cases hg : g = g'
    · subst hg; exact update_eq
    · rw [update_ne hg]; exact ha

theorem run_keeps_protected {Sp : Spec G} {g : G} (hprot : Sp.isProtected g = true)
    (L : Ledger G) (es : List (Event G)) (ha : L.status g = .admitted) :
    (run Sp L es).status g = .admitted :=
  run_preserves (Sp := Sp) (fun L => L.status g = .admitted)
    (fun _ _ _ hP h => step_keeps_protected hprot hP h) L es ha

/-! ## 7. Counting -/

def statusInd : Status → Status → Nat
  | .absent, .absent => 1
  | .absent, .admitted => 0
  | .absent, .withdrawn => 0
  | .absent, .prohibited => 0
  | .admitted, .absent => 0
  | .admitted, .admitted => 1
  | .admitted, .withdrawn => 0
  | .admitted, .prohibited => 0
  | .withdrawn, .absent => 0
  | .withdrawn, .admitted => 0
  | .withdrawn, .withdrawn => 1
  | .withdrawn, .prohibited => 0
  | .prohibited, .absent => 0
  | .prohibited, .admitted => 0
  | .prohibited, .withdrawn => 0
  | .prohibited, .prohibited => 1

def countSt (st : G → Status) (s : Status) : List G → Nat
  | [] => 0
  | h :: t => statusInd (st h) s + countSt st s t

theorem countSt_update_not_mem {st : G → Status} {g : G} {x s : Status} :
    ∀ {l : List G}, g ∉ l → countSt (update st g x) s l = countSt st s l
  | [], _ => rfl
  | h :: t, hn => by
    have hne : h ≠ g := fun e => hn (by subst e; exact List.Mem.head t)
    have ht : g ∉ t := fun m => hn (List.Mem.tail h m)
    show statusInd (update st g x h) s + countSt (update st g x) s t =
      statusInd (st h) s + countSt st s t
    rw [update_ne hne, countSt_update_not_mem ht]

theorem countSt_update_mem {st : G → Status} {g : G} {x s : Status} :
    ∀ {l : List G}, NodupL l → g ∈ l →
      countSt (update st g x) s l + statusInd (st g) s = countSt st s l + statusInd x s
  | [], _, hm => nomatch hm
  | h :: t, hnd, hm => by
    cases hnd with
    | cons hnt hndt =>
      show statusInd (update st g x h) s + countSt (update st g x) s t + statusInd (st g) s =
        statusInd (st h) s + countSt st s t + statusInd x s
      by_cases hg : h = g
      · subst hg
        rw [update_eq, countSt_update_not_mem hnt]
        omega
      · have hmt : g ∈ t := by
          cases hm with
          | head => exact absurd rfl hg
          | tail _ m => exact m
        have ih := countSt_update_mem (st := st) (x := x) (s := s) hndt hmt
        rw [update_ne hg]
        omega

/-- Currently admitted glyphs. -/
def live (Sp : Spec G) (L : Ledger G) : Nat := countSt L.status .admitted Sp.univ

/-- Currently withdrawn glyphs. -/
def retired (Sp : Spec G) (L : Ledger G) : Nat := countSt L.status .withdrawn Sp.univ

theorem count_after_set (Sp : Spec G) (L : Ledger G) (g : G) (x s : Status) (f : Nat) :
    countSt (L.set g x f).status s Sp.univ + statusInd (L.status g) s =
      countSt L.status s Sp.univ + statusInd x s :=
  countSt_update_mem Sp.nodup (Sp.complete g)

theorem admit_live {Sp : Spec G} {L L' : Ledger G} {g : G}
    (h : step Sp L (.admit g) = .applied L') :
    live Sp L' = surviving (live Sp L) 1 0 ∧ L'.fresh = L.fresh + 1 := by
  obtain ⟨hs, _, rfl⟩ := admitStep_applied h
  have h1 := count_after_set Sp L g .admitted .admitted (L.fresh + 1)
  rw [hs] at h1
  simp only [statusInd] at h1
  unfold live surviving
  exact ⟨by omega, rfl⟩

theorem withdraw_live {Sp : Spec G} {L L' : Ledger G} {g : G}
    (h : step Sp L (.withdraw g) = .applied L') :
    live Sp L' = surviving (live Sp L) 0 1 ∧ L'.fresh = L.fresh := by
  obtain ⟨hs, _, _, rfl⟩ := withdrawStep_applied h
  have h1 := count_after_set Sp L g .withdrawn .admitted L.fresh
  rw [hs] at h1
  simp only [statusInd] at h1
  unfold live surviving
  exact ⟨by omega, rfl⟩

theorem readmit_live {Sp : Spec G} {L L' : Ledger G} {g : G}
    (h : step Sp L (.readmit g) = .applied L') :
    live Sp L' = surviving (live Sp L) 1 0 ∧ L'.fresh = L.fresh := by
  obtain ⟨hs, _, rfl⟩ := readmitStep_applied h
  have h1 := count_after_set Sp L g .admitted .admitted L.fresh
  rw [hs] at h1
  simp only [statusInd] at h1
  unfold live surviving
  exact ⟨by omega, rfl⟩

theorem prohibit_live {Sp : Spec G} {L L' : Ledger G} {g : G}
    (h : step Sp L (.prohibit g) = .applied L') :
    live Sp L' = live Sp L ∧ L'.fresh = L.fresh := by
  obtain ⟨hs, rfl⟩ := prohibitStep_applied h
  have h1 := count_after_set Sp L g .prohibited .admitted L.fresh
  unfold live
  rcases hs with hs | hs <;>
    (rw [hs] at h1; simp only [statusInd] at h1; exact ⟨by omega, rfl⟩)

/-- Admitted + withdrawn never exceeds the cumulative fresh stock. -/
def Accounted (Sp : Spec G) (L : Ledger G) : Prop := live Sp L + retired Sp L ≤ L.fresh

theorem step_accounting {Sp : Spec G} {L L' : Ledger G} {e : Event G}
    (hacc : Accounted Sp L) (h : step Sp L e = .applied L') : Accounted Sp L' := by
  unfold Accounted live retired at *
  cases e with
  | admit g' =>
    obtain ⟨hs, _, rfl⟩ := admitStep_applied h
    have h1 := count_after_set Sp L g' .admitted .admitted (L.fresh + 1)
    have h2 := count_after_set Sp L g' .admitted .withdrawn (L.fresh + 1)
    rw [hs] at h1 h2
    simp only [statusInd] at h1 h2
    rw [set_fresh]
    omega
  | withdraw g' =>
    obtain ⟨hs, _, _, rfl⟩ := withdrawStep_applied h
    have h1 := count_after_set Sp L g' .withdrawn .admitted L.fresh
    have h2 := count_after_set Sp L g' .withdrawn .withdrawn L.fresh
    rw [hs] at h1 h2
    simp only [statusInd] at h1 h2
    rw [set_fresh]
    omega
  | prohibit g' =>
    obtain ⟨hs, rfl⟩ := prohibitStep_applied h
    have h1 := count_after_set Sp L g' .prohibited .admitted L.fresh
    have h2 := count_after_set Sp L g' .prohibited .withdrawn L.fresh
    rw [set_fresh]
    rcases hs with hs | hs <;>
      (rw [hs] at h1 h2; simp only [statusInd] at h1 h2; omega)
  | readmit g' =>
    obtain ⟨hs, _, rfl⟩ := readmitStep_applied h
    have h1 := count_after_set Sp L g' .admitted .admitted L.fresh
    have h2 := count_after_set Sp L g' .admitted .withdrawn L.fresh
    rw [hs] at h1 h2
    simp only [statusInd] at h1 h2
    rw [set_fresh]
    omega

omit [DecidableEq G] in
theorem countSt_init_zero {s : Status} (hs : s ≠ .absent) :
    ∀ l : List G, countSt (Ledger.init (G := G)).status s l = 0
  | [] => rfl
  | _ :: t => by
    show statusInd .absent s + countSt (Ledger.init (G := G)).status s t = 0
    rw [countSt_init_zero hs t]
    cases s with
    | absent => exact absurd rfl hs
    | admitted => rfl
    | withdrawn => rfl
    | prohibited => rfl

omit [DecidableEq G] in
theorem init_accounted (Sp : Spec G) : Accounted Sp (Ledger.init (G := G)) := by
  unfold Accounted live retired
  rw [countSt_init_zero (fun e => Status.noConfusion e),
    countSt_init_zero (fun e => Status.noConfusion e)]
  exact Nat.le_refl 0

theorem run_accounting (Sp : Spec G) (es : List (Event G)) :
    live Sp (run Sp Ledger.init es) + retired Sp (run Sp Ledger.init es) ≤
      (run Sp Ledger.init es).fresh :=
  run_preserves (Sp := Sp) (fun L => Accounted Sp L)
    (fun _ _ _ hP h => step_accounting hP h) Ledger.init es (init_accounted Sp)

/-! ## 8. Demands: erasure is not satisfaction -/

inductive DemandState (G : Type) where
  | pending
  | satisfied (witness : G)
  | withdrawn

def DemandSatisfied : DemandState G → Prop
  | .satisfied _ => True
  | .pending => False
  | .withdrawn => False

def withdrawDemand (_ : DemandState G) : DemandState G := .withdrawn

def satisfyDemand (L : Ledger G) (g : G) : Option (DemandState G) :=
  if L.status g = .admitted then some (.satisfied g) else none

omit [DecidableEq G] in
theorem demand_erasure_is_not_satisfaction (d : DemandState G) :
    ¬ DemandSatisfied (withdrawDemand d) := fun h => h

omit [DecidableEq G] in
theorem satisfaction_needs_admitted_witness {L : Ledger G} {g : G} {d : DemandState G}
    (h : satisfyDemand L g = some d) : L.status g = .admitted ∧ d = .satisfied g := by
  unfold satisfyDemand at h
  split at h
  next ha => cases h; exact ⟨ha, rfl⟩
  next => cases h

/-! ## 9. A finite instance: glyph `true` depends on glyph `false` -/

def boolSpec : Spec Bool where
  univ := [false, true]
  complete := fun b => match b with
    | false => List.Mem.head _
    | true => List.Mem.tail _ (List.Mem.head _)
  nodup := NodupL.cons
    (fun h => by cases h with | tail _ h' => cases h')
    (NodupL.cons (fun h => nomatch h) NodupL.nil)
  deps := fun b => match b with
    | true => [false]
    | false => []
  isProtected := fun _ => false

def boolEvents : List (Event Bool) :=
  [ .admit true,
    .admit false,
    .admit true,
    .withdraw false,
    .withdraw true,
    .prohibit true,
    .readmit true,
    .withdraw false,
    .readmit false ]

theorem bool_run_receipt :
    (run boolSpec Ledger.init boolEvents).status false = .admitted ∧
      (run boolSpec Ledger.init boolEvents).status true = .prohibited ∧
      (run boolSpec Ledger.init boolEvents).fresh = 2 ∧
      live boolSpec (run boolSpec Ledger.init boolEvents) = 1 ∧
      retired boolSpec (run boolSpec Ledger.init boolEvents) = 0 := by
  decide

theorem bool_refusals :
    step boolSpec Ledger.init (.admit true) = .refused .dependencyMissing ∧
      (match step boolSpec Ledger.init (.admit false) with
        | .applied L => step boolSpec L (.prohibit false) = .refused .mustWithdrawFirst
        | .refused _ => False) := by
  refine ⟨rfl, ?_⟩
  exact rfl

/-! ## 10. Axiom audit -/

#print axioms update_eq
#print axioms update_ne
#print axioms admitStep_applied
#print axioms withdrawStep_applied
#print axioms prohibitStep_applied
#print axioms readmitStep_applied
#print axioms run_preserves
#print axioms step_keeps_prohibited
#print axioms run_keeps_prohibited
#print axioms readmit_restores
#print axioms withdrawal_reversible_prohibition_permanent
#print axioms readmit_zero_fresh
#print axioms readmit_requires_withdrawn
#print axioms step_fresh_monotone
#print axioms step_preserves_closed
#print axioms run_preserves_closed
#print axioms step_keeps_protected
#print axioms run_keeps_protected
#print axioms countSt_update_mem
#print axioms admit_live
#print axioms withdraw_live
#print axioms readmit_live
#print axioms prohibit_live
#print axioms step_accounting
#print axioms run_accounting
#print axioms demand_erasure_is_not_satisfaction
#print axioms satisfaction_needs_admitted_witness
#print axioms bool_run_receipt
#print axioms bool_refusals

end Aleph.Erasure.AntiAdmission
