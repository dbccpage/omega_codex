import Aleph.«1.1.0.0.180.WdpBatch12»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/EnginePrefixSimulation.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


namespace WitnessedDifference.EnginePrefixSimulation

open WdpBatch9 WdpBatch10 WdpBatch12

/-- The responder can offer multiple tied events. Its measure and validity
arguments are those of the running declaration. The host supplies the
other eight readings, growth events, and the two genesis readings. -/
structure Host (S E : Type) where
  root : Bool → S
  separated : S → Nat → Nat → Bool
  heldPair : S → Nat → Nat → Prop
  reading : StakeMenuRule → S → Nat → Nat → StakeLabel
  respond : Bool → Bool → S → Nat → Nat → E → S → Prop
  grow : S → E → S → Prop

def label (host : Host S E) (rule : StakeMenuRule) (s : S) (i j : Nat) : StakeLabel :=
  match rule with
  | .E1 => if host.separated s i j then .apart else .same
  | r => host.reading r s i j

def demand (host : Host S E) (e : EngineDecl) (s : S) (flip : Bool) (i j : Nat) : Prop :=
  host.heldPair s i j ∧
    match label host e.rule s i j with
    | .free => False
    | .apart => host.separated s i j = flip
    | .same => host.separated s i j ≠ flip

inductive Event (E : Type)
  | response (event : E)
  | growth (event : E)
  | switch

inductive Step (h : Host S E) (e : EngineDecl) : S × Bool → Event E → S × Bool → Prop
  | response (hd : demand h e s mode i j) (hr : h.respond e.measure e.validity s i j ev t) :
      Step h e (s,mode) (.response ev) (t,mode)
  | growth (hq : ∀ i j, ¬demand h e s mode i j) (hc : e.cont = .growth ∨ e.cont = .growthSwitch)
      (hg : h.grow s ev t) : Step h e (s,mode) (.growth ev) (t,mode)
  | switch (hq : ∀ i j, ¬demand h e s mode i j) (hc : e.cont = .switch ∨ e.cont = .growthSwitch) :
      Step h e (s,mode) .switch (s,!mode)

inductive Trace (h : Host S E) (e : EngineDecl) : S × Bool → List (Event E) → Prop
  | stop : Trace h e s []
  | more : Step h e s a t → Trace h e t rest → Trace h e s (a::rest)

/-- Simulation is inclusion of performed finite event prefixes at each
plain genesis reading. Each comparison is a proposition. -/
def Simulates (h : Host S E) (source target : EngineDecl) : Prop :=
  ∀ root events, Trace h source (h.root root,false) events → Trace h target (h.root root,false) events

theorem simulation_refl (h : Host S E) (e : EngineDecl) : Simulates h e e := fun _ _ t => t

theorem simulation_trans (h : Host S E) {a b c : EngineDecl}
    (ab : Simulates h a b) (bc : Simulates h b c) : Simulates h a c :=
  fun r ev t => bc r ev (ab r ev t)

private theorem e1_quiet (h : Host S E) (s : S) (i j) :
    ¬ demand h minEngineE1 s false i j := by
  intro ⟨_,hd⟩
  cases he : h.separated s i j <;> simp [label,minEngineE1,he] at hd

theorem initial_prefix (h : Host S E) :
    minEngineE1 ∈ allEngines ∧ ∀ e ∈ allEngines, Simulates h minEngineE1 e := by
  refine ⟨by decide, ?_⟩
  intro e _ root events tr
  cases tr with
  | stop => exact .stop
  | more step _ =>
    cases step with
    | response hd _ => exact False.elim (e1_quiet h _ _ _ hd)
    | growth _ hc _ => simp [minEngineE1] at hc
    | switch _ hc => simp [minEngineE1] at hc

end WitnessedDifference.EnginePrefixSimulation
