import InternalMetatheory

/-!
# The requirement channel of the represented kernel

Source: 19L57G1 at revision 217130a,
`research/endogenous_demand/lean/EndogenousDemand.lean`
(`stepE_reqs_mem`, `applyDelta_reqs`, `replay_reqs_iff_impose`).

Layer: formal distinction on an operational specification. The module
re-models the sealed reqs-channel result on Omega's `InternalMetatheory.World`.
It is an adaptation, not a copy: the source event that writes requirements is
`impose` and its step is partial (`Option`), so a successful replay already
forces every guard to pass. Omega's writer is `require`, and `step` is total:
a `require` whose guard `reqOkB` fails is a silent no-op. The replay statement
below therefore quantifies over every history from `genesis` and names the
successful occurrence explicitly (`SuccessfulRequire`), with a fixture showing
that bare occurrence of `require` in the history is not enough. The source's
`applyDelta_reqs` (delta application leaves `reqs` unchanged) has no
counterpart here: Omega's `World` has no delta-application step, so it is
not carried.

Carried statements:
* every event other than `require` leaves `w.reqs` unchanged;
* `require i j` appends `(i, j)` exactly when `reqOkB w i j` holds, and leaves
  `w.reqs` unchanged otherwise;
* for every history `h`, `p ∈ (replay h genesis).reqs` iff a successful
  `require p.1 p.2` occurs in `h`;
* corollary: `reqs` cannot grow at a step that is not a successful `require`,
  and a history with no `require` ends with empty `reqs`.

Admissions: `S0_lean_core_host` (Lean 4 core host), `S1_off_diagonal_pair_witness`
(inherited through `reqOkB`'s `i != j` guard), `M3_step_history_dynamics`
(the event history is an external step index). No minimum is claimed.

Open remainder: the instance channel (requirements read from instance-encoded
data that never enter `World.reqs`) is not covered by this channel and is
recorded OPEN in the derivation DAG, not as a theorem here.
-/
set_option autoImplicit false

namespace OmegaCodex.RequirementChannel

open OmegaCodex.InternalMetatheory

/-- A successful `require p.1 p.2` occurs in `h`: some occurrence of it is
reached in a world where its guard `reqOkB` holds. -/
def SuccessfulRequire (h : List Event) (p : Req) : Prop :=
  ∃ pre post : List Event,
    h = pre ++ Event.require p.1 p.2 :: post ∧
      reqOkB (replay pre genesis) p.1 p.2 = true

theorem step_reqs_of_not_require (w : World) (e : Event)
    (he : ∀ i j : Nat, e ≠ Event.require i j) : (step w e).reqs = w.reqs := by
  cases e with
  | require i j => exact absurd rfl (he i j)
  | admitTok t =>
      show (if t ∈ w.data then w else { w with data := w.data ++ [t] }).reqs = w.reqs
      split <;> rfl
  | mark v p =>
      show (if markOkB w v p && decide (0 < w.budget) then
        { markApply w v p with budget := w.budget - 1 } else w).reqs = w.reqs
      split <;> rfl
  | addView c =>
      show (if augOkB w c && w.augLicensed && decide (0 < w.budget) then
        { augApply w c with budget := w.budget - 1 } else w).reqs = w.reqs
      split <;> rfl
  | refuse i j =>
      show (if obstructedB w (i, j) && !(decide ((i, j) ∈ w.refusals)) then
        { w with refusals := w.refusals ++ [(i, j)] } else w).reqs = w.reqs
      split <;> rfl
  | note n => rfl
  | setBudget n => rfl
  | setAugLicense b => rfl

theorem step_require_fails_keeps (w : World) (i j : Nat)
    (hg : reqOkB w i j = false) : (step w (.require i j)).reqs = w.reqs := by
  show (if reqOkB w i j then { w with reqs := w.reqs ++ [(i, j)] } else w).reqs = w.reqs
  rw [hg]
  rfl

theorem step_require_appends_iff (w : World) (i j : Nat) :
    (step w (.require i j)).reqs = w.reqs ++ [(i, j)] ↔ reqOkB w i j = true := by
  constructor
  · intro h
    cases hg : reqOkB w i j with
    | true => rfl
    | false =>
        rw [step_require_fails_keeps w i j hg] at h
        have hl : w.reqs.length = w.reqs.length + 1 :=
          (congrArg List.length h).trans (List.length_append (as := w.reqs) (bs := [(i, j)]))
        exact absurd hl (Nat.ne_of_lt (Nat.lt_succ_self _))
  · intro hg
    show (if reqOkB w i j then { w with reqs := w.reqs ++ [(i, j)] } else w).reqs = _
    rw [hg]
    rfl

theorem step_reqs_mem (w : World) (e : Event) (p : Req) :
    p ∈ (step w e).reqs ↔
      p ∈ w.reqs ∨ (e = Event.require p.1 p.2 ∧ reqOkB w p.1 p.2 = true) := by
  cases e with
  | require i j =>
      cases hg : reqOkB w i j with
      | true =>
          rw [(step_require_appends_iff w i j).2 hg, List.mem_append, List.mem_singleton]
          constructor
          · intro hp
            cases hp with
            | inl hm => exact Or.inl hm
            | inr hq => subst hq; exact Or.inr ⟨rfl, hg⟩
          · intro hp
            cases hp with
            | inl hm => exact Or.inl hm
            | inr hq =>
                obtain ⟨he, _⟩ := hq
                cases he
                exact Or.inr rfl
      | false =>
          rw [step_require_fails_keeps w i j hg]
          constructor
          · exact Or.inl
          · intro hp
            cases hp with
            | inl hm => exact hm
            | inr hq =>
                obtain ⟨he, hok⟩ := hq
                cases he
                rw [hg] at hok
                cases hok
  | _ =>
      rw [step_reqs_of_not_require w _ (fun _ _ h => Event.noConfusion h)]
      constructor
      · exact Or.inl
      · intro hp
        cases hp with
        | inl hm => exact hm
        | inr hq => exact Event.noConfusion hq.1

theorem replay_reqs_mem_from (h : List Event) (w : World) (p : Req) :
    p ∈ (replay h w).reqs ↔
      p ∈ w.reqs ∨ ∃ pre post : List Event,
        h = pre ++ Event.require p.1 p.2 :: post ∧
          reqOkB (replay pre w) p.1 p.2 = true := by
  induction h generalizing w with
  | nil =>
      constructor
      · exact Or.inl
      · intro hp
        cases hp with
        | inl hm => exact hm
        | inr hx =>
            obtain ⟨pre, post, heq, _⟩ := hx
            cases pre <;> cases heq
  | cons e t ih =>
      have hr : replay (e :: t) w = replay t (step w e) := rfl
      rw [hr, ih (step w e), step_reqs_mem]
      constructor
      · intro hp
        cases hp with
        | inl hs =>
            cases hs with
            | inl hm => exact Or.inl hm
            | inr hq => exact Or.inr ⟨[], t, by rw [hq.1]; rfl, hq.2⟩
        | inr hx =>
            obtain ⟨pre, post, heq, hok⟩ := hx
            exact Or.inr ⟨e :: pre, post, by rw [heq]; rfl, hok⟩
      · intro hp
        cases hp with
        | inl hm => exact Or.inl (Or.inl hm)
        | inr hx =>
            obtain ⟨pre, post, heq, hok⟩ := hx
            cases pre with
            | nil =>
                cases heq
                exact Or.inl (Or.inr ⟨rfl, hok⟩)
            | cons e' pre' =>
                cases heq
                exact Or.inr ⟨pre', post, rfl, hok⟩

/-- Replay from genesis: `p` is required iff a successful `require p` occurs. -/
theorem replay_reqs_iff_successful_require (h : List Event) (p : Req) :
    p ∈ (replay h genesis).reqs ↔ SuccessfulRequire h p := by
  rw [replay_reqs_mem_from]
  constructor
  · intro hp
    cases hp with
    | inl hm => cases hm
    | inr hx => exact hx
  · exact Or.inr

theorem replay_reqs_of_no_require (h : List Event) (w : World)
    (hn : ∀ i j : Nat, Event.require i j ∉ h) : (replay h w).reqs = w.reqs := by
  induction h generalizing w with
  | nil => rfl
  | cons e t ih =>
      have hr : replay (e :: t) w = replay t (step w e) := rfl
      rw [hr, ih (step w e) (fun i j hm => hn i j (List.mem_cons_of_mem e hm))]
      exact step_reqs_of_not_require w e
        (fun i j he => hn i j (he ▸ List.mem_cons_self))

/-- Corollary: `reqs` cannot grow at a step that is not a successful `require`. -/
theorem reqs_cannot_grow_without_require (h : List Event) (e : Event) (p : Req)
    (hp : p ∈ (replay (h ++ [e]) genesis).reqs)
    (hn : p ∉ (replay h genesis).reqs) :
    e = Event.require p.1 p.2 ∧ reqOkB (replay h genesis) p.1 p.2 = true := by
  have hr : replay (h ++ [e]) genesis = step (replay h genesis) e := List.foldl_append
  rw [hr, step_reqs_mem] at hp
  cases hp with
  | inl hm => exact absurd hm hn
  | inr hq => exact hq

/-! ## Fixtures -/

/-- Two admitted tokens and one admitted requirement `(0, 1)`. -/
def fixtureWorld : World :=
  replay [.admitTok 10, .admitTok 20, .require 0 1] genesis

/-- Negative fixture: a `require` whose guard fails (index out of range,
duplicate, or diagonal) leaves `reqs` unchanged, while a passing one appends. -/
theorem failed_guard_leaves_reqs :
    fixtureWorld.reqs = [(0, 1)] ∧
    reqOkB fixtureWorld 0 5 = false ∧
    (step fixtureWorld (.require 0 5)).reqs = fixtureWorld.reqs ∧
    reqOkB fixtureWorld 0 1 = false ∧
    (step fixtureWorld (.require 0 1)).reqs = fixtureWorld.reqs ∧
    reqOkB fixtureWorld 1 1 = false ∧
    (step fixtureWorld (.require 1 1)).reqs = fixtureWorld.reqs ∧
    (step fixtureWorld (.require 1 0)).reqs = [(0, 1), (1, 0)] := by
  decide

/-- Negative fixture: bare occurrence of `require 0 1` in a history is not
enough; issued before any token is admitted, its guard fails and `(0, 1)`
never enters `reqs`. -/
theorem occurrence_without_guard_not_required :
    Event.require 0 1 ∈ [Event.require 0 1, .admitTok 10, .admitTok 20] ∧
    (0, 1) ∉ (replay [Event.require 0 1, .admitTok 10, .admitTok 20] genesis).reqs ∧
    ¬ SuccessfulRequire [Event.require 0 1, .admitTok 10, .admitTok 20] (0, 1) := by
  have hn : (0, 1) ∉ (replay [Event.require 0 1, .admitTok 10, .admitTok 20] genesis).reqs := by
    decide
  exact ⟨List.mem_cons_self, hn,
    fun hs => hn ((replay_reqs_iff_successful_require _ _).2 hs)⟩

end OmegaCodex.RequirementChannel
