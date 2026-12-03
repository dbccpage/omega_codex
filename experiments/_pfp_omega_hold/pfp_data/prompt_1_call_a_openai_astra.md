---
schema_version: fugu.pfp-combined-record.v1
authority_effect: None
record_id: prompt_1_call_a_openai_astra
record_kind: direct_response
prompt_id: PROMPT_1_CALL_A_OPENAI_ASTRA
generation_id: 0
family_name: direct_responses
parents: []
provider: openai
model: gpt-6.2-astra
status: completed
---

# prompt_1_call_a_openai_astra

| Field | Value |
|---|---|
| `generation_id` | `0` |
| `prompt_id` | `PROMPT_1_CALL_A_OPENAI_ASTRA` |
| `family_name` | `direct_responses` |
| `parents` | `[]` |
| `record_kind` | `direct_response` |
| `provider` | `openai` |
| `model` | `gpt-6.2-astra` |
| `status` | `completed` |
| `source_files` | `_ow/oc_eschaton/prompt_1_call_a_prompt.md, fugu/responses/prompt_1_call_a_openai_astra_response.md, fugu/responses/prompt_1_call_a_openai_astra_receipt.json` |

## Operads

- **Mode:** `direct_markdown_prompt`
- **Notes:** Direct Markdown prompt via /v1/responses; no formal YAML operad packet attached to this prompt.

## Prompt

### User Prompt

````text
# Call A — Construct the strongest justified account

**Role:** Constructive mathematical collaborator

## Shared context

Repository: `dbccpage/19L57G1`
Revision: `f7bc4af97ed616c9f03c791dc038ae65146bd9ff`

We are studying:

\[
x\sim_O y\iff O.\operatorname{Zero}(O.\delta(x,y)).
\]

`DiffObs` supplies proofs that this relation is reflexive, symmetric, and transitive. `ObsDescent` studies when a function can be recovered from the resulting quotient.

Our research question is:

> Under what exact terms can a quotient that suffices for specified questions also support specified subsequent changes?

Work from the source. Do not assume that current agreement guarantees agreement after a change.

## Prompt

Explain the precise relationship among these three claims:

1. A specified question \(q:X\to A\) descends through the quotient map \(\pi:X\to X/{\sim_O}\).
2. A separately supplied transition \(T:X\to X\) descends to a function \(\bar T\) satisfying
   \[
   \pi\circ T=\bar T\circ\pi.
   \]
3. A later observer \(O'\) refines \(O\), preserving old distinctions while potentially making additional distinctions.

For each claim, state necessary and sufficient conditions where justified. Identify what the existing files prove, what their structures require, and what would need a new theorem.

In particular: if the refined observer separates inputs previously identified, what map exists between the two quotients, in which direction, and under what terms could that map be inverted?

Give one small finite example and Python code illustrating the essential issue. End with a short explanation suitable for someone learning these definitions through the card-and-color example.

## Required response

Keep explanatory prose under 900 words, plus necessary mathematics and code:

1. Exact statement and terms.
2. Source identifiers supporting the answer.
3. Derivation or counterexample.
4. What is established versus proposed.
5. One short teaching explanation.
6. One question this raises for a cosmological continuation that preserves relations while discarding scale.

The final cosmological question is ours to investigate; do not attribute an invented answer to Penrose.

## Attached Sources (`dbccpage/19L57G1` @ `f7bc4af97ed616c9f03c791dc038ae65146bd9ff`)

### `lean4/Derivation/DiffInterface.lean`

```lean
/-!
# A native primitive-difference interface

Externally imposed challenge (caller request, 2026-08-12): a
self-contained theorem package exposing the pipeline

    reflection certificate → retained/protected zero-pair
      → active obstruction → map-saturated closure step
      or separately represented extension proposal.

Everything here is built from core Lean only; nothing is assumed about
any downstream consumer.  An independent adapter mapping these native
definitions into other types is the caller's evidence, out of scope
here by design.

Discipline carried over from the development: the three obstruction
conditions (retained / observer-zero / protected) are separate
predicates, never conflated; proposals are data, never applied;
equivalence is proved before any quotient is constructed; the abstract
demand carrier is a predicate, so closure does not choose a preferred
representative; and every countermodel is a concrete finite instance.
-/

namespace DiffInterface

variable {X X' R V : Type}

/-! ## The typed difference operation

`δ : X → X → R` with `Zero : R → Prop`.  The equivalence laws are
*fields*: an observer is admitted only together with its proofs. -/

structure DiffObs (X R : Type) where
  delta : X → X → R
  Zero : R → Prop
  zero_refl : ∀ x, Zero (delta x x)
  zero_symm : ∀ {x y}, Zero (delta x y) → Zero (delta y x)
  zero_trans : ∀ {x y z},
    Zero (delta x y) → Zero (delta y z) → Zero (delta x z)

/-- `ZeroRel x y` iff the observer's difference value is zero. -/
def ZeroRel (O : DiffObs X R) (x y : X) : Prop := O.Zero (O.delta x y)

/-- The equivalence proof — established *before* any quotient below. -/
theorem zeroRel_equivalence (O : DiffObs X R) :
    Equivalence (ZeroRel O) :=
  ⟨fun x => O.zero_refl x, fun h => O.zero_symm h,
   fun h1 h2 => O.zero_trans h1 h2⟩

/-- Kernel observers: the difference value of a view `v : X → V` is
the ordered pair of views, zero exactly on view-equality.  The
equivalence laws come for free — every concrete observer below is a
kernel observer. -/
def kernelObs (view : X → V) : DiffObs X (V × V) where
  delta x y := (view x, view y)
  Zero p := p.1 = p.2
  zero_refl _ := rfl
  zero_symm h := h.symm
  zero_trans h1 h2 := h1.trans h2

theorem kernel_zeroRel (view : X → V) (x y : X) :
    ZeroRel (kernelObs view) x y ↔ view x = view y := Iff.rfl

/-! ## The quotient — constructed only downstream of the equivalence

`ObsQuotient` needs the `Setoid`, which needs `zeroRel_equivalence`:
the ordering discipline is enforced by the dependency itself. -/

def obsSetoid (O : DiffObs X R) : Setoid X :=
  ⟨ZeroRel O, zeroRel_equivalence O⟩

def ObsQuotient (O : DiffObs X R) : Type := Quotient (obsSetoid O)

def ObsQuotient.mk (O : DiffObs X R) (x : X) : ObsQuotient O :=
  Quotient.mk (obsSetoid O) x

/-- The quotient identifies exactly the zero-pairs (soundness half). -/
theorem obsQuotient_eq_of_zero (O : DiffObs X R) {x y : X}
    (h : ZeroRel O x y) : ObsQuotient.mk O x = ObsQuotient.mk O y :=
  Quotient.sound h

/-! ## Stages and the three separated conditions

A stage carries a liveness designation, a retention relation, a
protection relation (`guarded` — "protected" is a reserved word; a
guarded pair is one that must eventually be distinguished), and an
observer.  The three predicates are independent fields; no coherence
between them is assumed.  The blocking lemmas below isolate each
necessary conjunct; the concrete countermodels later focus on examples
where protection is absent. -/

structure Stage (X R : Type) where
  live : X → Prop
  retained : X → X → Prop
  guarded : X → X → Prop
  obs : DiffObs X R

/-- An active obstruction is exactly the conjunction of the three
separated conditions: the pair is retained, the current observer does
not distinguish it, and it is protected. -/
def ActiveObstruction (S : Stage X R) (x y : X) : Prop :=
  S.retained x y ∧ ZeroRel S.obs x y ∧ S.guarded x y

/-- Same carrier, same result type, new observer. -/
def Stage.withObs (S : Stage X R) (O : DiffObs X R) : Stage X R :=
  { S with obs := O }

/-! Independence of the three conditions: dropping any one blocks the
conjunction.  (Used by the countermodels.) -/

theorem no_guard_no_obstruction (S : Stage X R)
    (h : ∀ x y, ¬ S.guarded x y) : ∀ x y, ¬ ActiveObstruction S x y :=
  fun x y ⟨_, _, hg⟩ => h x y hg

theorem unretained_not_active (S : Stage X R) (x y : X)
    (h : ¬ S.retained x y) : ¬ ActiveObstruction S x y :=
  fun ⟨hr, _, _⟩ => h hr

theorem distinguished_not_active (S : Stage X R) (x y : X)
    (h : ¬ ZeroRel S.obs x y) : ¬ ActiveObstruction S x y :=
  fun ⟨_, hz, _⟩ => h hz

/-! ## Bare reflection, factored

The step is a bundle of declared data: an old-to-new embedding with a
retraction, a point outside the image of every old live point, a
declared parent, preservation
of old structure (zero-pairs preserved *and reflected* on the old live
region; retention and protection preserved), and the retained,
protected parent/new pair that the pre-closure observer considers
zero. -/

structure BareReflection (S : Stage X R) (S' : Stage X' R) where
  embed : X → X'
  retract : X' → X
  retract_embed : ∀ x, retract (embed x) = x
  fresh : X'
  fresh_live : S'.live fresh
  fresh_from_live_image : ∀ x, S.live x → embed x ≠ fresh
  parent : X
  parent_live : S.live parent
  live_embed : ∀ x, S.live x → S'.live (embed x)
  zero_preserved : ∀ x y, S.live x → S.live y →
    (ZeroRel S.obs x y ↔ ZeroRel S'.obs (embed x) (embed y))
  retained_embed : ∀ x y, S.retained x y →
    S'.retained (embed x) (embed y)
  guarded_embed : ∀ x y, S.guarded x y → S'.guarded (embed x) (embed y)
  pair_retained : S'.retained (embed parent) fresh
  pair_guarded : S'.guarded (embed parent) fresh
  pair_zero : ZeroRel S'.obs (embed parent) fresh

/-- A bare-reflection certificate includes an active obstruction on its
declared parent/new pair.  The conclusion uses the certificate's three
pair fields; it is not derived from freshness alone. -/
theorem bare_reflection_certifies_active_obstruction
    {S : Stage X R} {S' : Stage X' R} (B : BareReflection S S') :
    B.embed B.parent ≠ B.fresh ∧
      ActiveObstruction S' (B.embed B.parent) B.fresh :=
  ⟨B.fresh_from_live_image _ B.parent_live,
   B.pair_retained, B.pair_zero, B.pair_guarded⟩

/-! ## Observer refinement -/

/-- `O₂` refines `O₁`: strictly fewer identifications are permitted —
every zero-pair of the refined observer was already zero before. -/
def Refines (O₂ O₁ : DiffObs X R) : Prop :=
  ∀ x y, ZeroRel O₂ x y → ZeroRel O₁ x y

/-- Refinement preserves every old distinction (the contrapositive,
stated explicitly because it is the load-bearing direction). -/
theorem refines_preserves_distinctions {O₂ O₁ : DiffObs X R}
    (h : Refines O₂ O₁) :
    ∀ x y, ¬ ZeroRel O₁ x y → ¬ ZeroRel O₂ x y :=
  fun x y h1 h2 => h1 (h x y h2)

/-! ## Preserving maps, map-saturated demands, closure steps

Demands are an abstract predicate `D : X → X → Prop`, so the closure
interface does not select a preferred representative.  Map saturation
requires closure under exchange and under every declared map.  These
maps preserve the named stage structure; no inverse or composition law
is assumed. -/

structure StageMaps (S : Stage X R) where
  maps : List (X → X)
  id_mem : (fun x => x) ∈ maps
  live_pres : ∀ g ∈ maps, ∀ x, S.live x → S.live (g x)
  retained_pres : ∀ g ∈ maps, ∀ x y,
    S.retained x y → S.retained (g x) (g y)
  guarded_pres : ∀ g ∈ maps, ∀ x y,
    S.guarded x y → S.guarded (g x) (g y)
  zero_pres : ∀ g ∈ maps, ∀ x y, S.live x → S.live y →
    ZeroRel S.obs x y → ZeroRel S.obs (g x) (g y)

def MapSaturated {S : Stage X R} (G : StageMaps S)
    (D : X → X → Prop) : Prop :=
  (∀ x y, D x y → D y x) ∧
    (∀ g ∈ G.maps, ∀ x y, D x y → D (g x) (g y))

/-- A same-carrier closure step: it discharges a map-saturated set of
demands, all of which are active obstructions, by an observer
refinement over the *same* carrier and the *same* result type. -/
structure ClosureStep (S : Stage X R) (G : StageMaps S) where
  D : X → X → Prop
  demands_active : ∀ x y, D x y → ActiveObstruction S x y
  demand_offdiag : ∀ x y, D x y → x ≠ y
  map_saturated : MapSaturated G D
  obs' : DiffObs X R
  refines : Refines obs' S.obs
  discharges : ∀ x y, D x y → x ≠ y → ¬ ZeroRel obs' x y

def ClosureStep.apply {S : Stage X R} {G : StageMaps S}
    (C : ClosureStep S G) : Stage X R := S.withObs C.obs'

/-- Closure preserves every old distinction. -/
theorem closure_preserves_old_distinctions {S : Stage X R}
    {G : StageMaps S} (C : ClosureStep S G) :
    ∀ x y, ¬ ZeroRel S.obs x y → ¬ ZeroRel C.apply.obs x y :=
  refines_preserves_distinctions C.refines

/-- Every demanded pair is off-diagonal by construction and stops being
an active obstruction. -/
theorem closure_kills_demanded {S : Stage X R} {G : StageMaps S}
    (C : ClosureStep S G) (x y : X) (hD : C.D x y) :
    ¬ ActiveObstruction C.apply x y :=
  fun ⟨_, hz, _⟩ => C.discharges x y hD (C.demand_offdiag x y hD) hz

/-- Closure creates no new active obstruction: activity after a step
pulls back to activity before it.  Together with discharge, this is an
ingredient of a decrease proof; finiteness and a removed active pair are
separate obligations, discharged for the concrete measure below. -/
theorem closure_adds_no_obstruction {S : Stage X R} {G : StageMaps S}
    (C : ClosureStep S G) (x y : X) :
    ActiveObstruction C.apply x y → ActiveObstruction S x y :=
  fun ⟨hr, hz, hg⟩ => ⟨hr, C.refines x y hz, hg⟩

/-! ## Extension proposals — data, never transitions

The interface can represent a request for a new carrier point or new
observer structure as a proposal.  Constructing one changes no stage;
authorization and proposal selection are separate acts this package
never performs. -/

inductive RequestKind where
  | carrierPoint
  | observerStructure
deriving Repr, DecidableEq

structure ExtensionProposal (X R : Type) where
  kind : RequestKind
  demanded : X → X → Prop

inductive ClosureOutcome (S : Stage X R) (G : StageMaps S) where
  | step (C : ClosureStep S G)
  | propose (p : ExtensionProposal X R)

/-! ## The fuel driver and its termination -/

inductive RunResult (σ P : Type) where
  | closed (s : σ)
  | proposal (s : σ) (p : P)
  | outOfFuel (s : σ)

def drive {σ P : Type} (next : σ → Option (σ ⊕ P)) :
    Nat → σ → RunResult σ P
  | 0, s => .outOfFuel s
  | fuel + 1, s =>
      match next s with
      | none => .closed s
      | some (.inl s') => drive next fuel s'
      | some (.inr p) => .proposal s p

/-- **Fuel termination.**  If every same-carrier step strictly
decreases a declared finite measure, then fuel exceeding the initial
measure never runs out: the driver reaches `closed` or `proposal`. -/
theorem drive_terminates {σ P : Type} (next : σ → Option (σ ⊕ P))
    (μ : σ → Nat)
    (hdec : ∀ s s', next s = some (.inl s') → μ s' < μ s) :
    ∀ fuel s, μ s < fuel →
      (∃ s', drive next fuel s = .closed s') ∨
        (∃ s' p, drive next fuel s = .proposal s' p) := by
  intro fuel
  induction fuel with
  | zero => intro s h; exact absurd h (Nat.not_lt_zero _)
  | succ f ih =>
      intro s h
      cases hn : next s with
      | none => exact Or.inl ⟨s, by simp [drive, hn]⟩
      | some v =>
          cases v with
          | inl s' =>
              have hd := hdec s s' hn
              have := ih s' (by omega)
              simpa [drive, hn] using this
          | inr p => exact Or.inr ⟨s, p, by simp [drive, hn]⟩

/-! ## The concrete realization: the reflective tower

Carrier `Nat`; result type `Nat × Nat`; the observer is the kernel of
the horizon-capped rank view `min · h`.  A closed stage at size `s`
has horizon `s - 1` (every live point has its own rank); reflection
adds a fresh point the *stale* observer cannot tell from its declared
parent; closure re-synchronizes the horizon over the full demand
predicate — uniformly, with no preferred pair chosen. -/

def cview (h i : Nat) : Nat := min i h

def mkStage (s h : Nat) : Stage Nat (Nat × Nat) where
  live i := i < s
  retained i j := i < s ∧ j < s
  guarded i j := i < s ∧ j < s ∧ i ≠ j
  obs := kernelObs (cview h)

/-- Distinctions persist under horizon growth: the capped ranks of a
lower horizon factor through any higher one. -/
theorem cview_distinct_mono {h h' i j : Nat} (hh : h ≤ h')
    (hne : cview h i ≠ cview h j) : cview h' i ≠ cview h' j := by
  intro he
  apply hne
  show min i h = min j h
  have he' : min i h' = min j h' := he
  omega

/-- A closed tower stage has no active obstruction: with horizon
`s - 1`, live ranks are injective. -/
theorem tower_closed (s : Nat) (x y : Nat)
    (h : ActiveObstruction (mkStage s (s - 1)) x y) : False := by
  obtain ⟨⟨hx, hy⟩, hz, _, _, hne⟩ := h
  have hv : min x (s - 1) = min y (s - 1) := hz
  omega

/-- The bare reflection step of the tower: identity embedding and
retraction, fresh point `n + 1`, declared parent `n`, stale observer
(horizon still `n`). -/
def towerReflection (n : Nat) :
    BareReflection (mkStage (n + 1) n) (mkStage (n + 2) n) where
  embed := fun x => x
  retract := fun x => x
  retract_embed _ := rfl
  fresh := n + 1
  fresh_live := by show n + 1 < n + 2; omega
  fresh_from_live_image := fun x hx => by
    have hx' : x < n + 1 := hx
    show x ≠ n + 1
    omega
  parent := n
  parent_live := by show n < n + 1; omega
  live_embed := fun x hx => by
    have hx' : x < n + 1 := hx
    show x < n + 2
    omega
  zero_preserved := fun x y _ _ => Iff.rfl
  retained_embed := fun x y ⟨hx, hy⟩ =>
    ⟨by show x < n + 2; omega, by show y < n + 2; omega⟩
  guarded_embed := fun x y ⟨hx, hy, hne⟩ =>
    ⟨by show x < n + 2; omega, by show y < n + 2; omega, hne⟩
  pair_retained :=
    ⟨by show n < n + 2; omega, by show n + 1 < n + 2; omega⟩
  pair_guarded :=
    ⟨by show n < n + 2; omega, by show n + 1 < n + 2; omega,
     by show n ≠ n + 1; omega⟩
  pair_zero := by
    show min n n = min (n + 1) n
    omega

/-- The tower's certificate instantiates the abstract theorem: an
active obstruction on a parent/new pair outside the old live image. -/
theorem tower_obstruction (n : Nat) :
    (n : Nat) ≠ n + 1 ∧ ActiveObstruction (mkStage (n + 2) n) n (n + 1) :=
  bare_reflection_certifies_active_obstruction (towerReflection n)

/-- A declared relation-preserving map of the pre-closure stage.  On
the live region it exchanges the two rank-collided top points. -/
def swapTop (n x : Nat) : Nat := if x < n then x else 2 * n + 1 - x

theorem swapTop_view (n x : Nat) (hx : x < n + 2) :
    cview n (swapTop n x) = cview n x := by
  unfold swapTop cview
  split <;> omega

theorem swapTop_live_inj (n x y : Nat) (hx : x < n + 2) (hy : y < n + 2)
    (h : swapTop n x = swapTop n y) : x = y := by
  unfold swapTop at h
  split at h <;> split at h <;> omega

def towerMaps (n : Nat) : StageMaps (mkStage (n + 2) n) where
  maps := [fun x => x, swapTop n]
  id_mem := List.mem_cons_self
  live_pres := by
    intro g hg x hx
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact hx
    · rcases List.mem_cons.mp hg' with rfl | h0
      · have : x < n + 2 := hx
        show swapTop n x < n + 2
        unfold swapTop
        split <;> omega
      · cases h0
  retained_pres := by
    intro g hg x y hxy
    obtain ⟨hx, hy⟩ := hxy
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact ⟨hx, hy⟩
    · rcases List.mem_cons.mp hg' with rfl | h0
      · constructor <;> (unfold swapTop; split <;> omega)
      · cases h0
  guarded_pres := by
    intro g hg x y hxy
    obtain ⟨hx, hy, hne⟩ := hxy
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact ⟨hx, hy, hne⟩
    · rcases List.mem_cons.mp hg' with rfl | h0
      · refine ⟨?_, ?_, ?_⟩
        · unfold swapTop; split <;> omega
        · unfold swapTop; split <;> omega
        · intro he
          exact hne (swapTop_live_inj n x y hx hy he)
      · cases h0
  zero_pres := by
    intro g hg x y hx hy hz
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact hz
    · rcases List.mem_cons.mp hg' with rfl | h0
      · have hx' : x < n + 2 := hx
        have hy' : y < n + 2 := hy
        show cview n (swapTop n x) = cview n (swapTop n y)
        rw [swapTop_view n x hx', swapTop_view n y hy']
        exact hz
      · cases h0

/-- The map-saturated demand predicate for the tower's obstruction:
both orientations of the collided pair. -/
def towerDemand (n : Nat) (x y : Nat) : Prop :=
  (x = n ∧ y = n + 1) ∨ (x = n + 1 ∧ y = n)

/-- The closure step of the tower: refine the observer to the new
horizon uniformly over the full demand predicate. -/
def towerClosure (n : Nat) :
    ClosureStep (mkStage (n + 2) n) (towerMaps n) where
  D := towerDemand n
  demands_active := by
    intro x y hD
    rcases hD with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
    · exact ⟨⟨by omega, by omega⟩,
        by show min n n = min (n+1) n; omega,
        by omega, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩,
        by show min (n+1) n = min n n; omega,
        by omega, by omega, by omega⟩
  demand_offdiag := by
    intro x y hD
    rcases hD with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega
  map_saturated := by
    constructor
    · intro x y hD
      rcases hD with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inr ⟨hy, hx⟩
      · exact Or.inl ⟨hy, hx⟩
    · intro g hg x y hD
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact hD
      · rcases List.mem_cons.mp hg' with rfl | h0
        · rcases hD with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
          · right
            constructor <;> (unfold swapTop; split <;> omega)
          · left
            constructor <;> (unfold swapTop; split <;> omega)
        · cases h0
  obs' := kernelObs (cview (n + 1))
  refines := by
    intro x y hz
    show min x n = min y n
    have h' : min x (n + 1) = min y (n + 1) := hz
    omega
  discharges := by
    intro x y hD _ hz
    have h' : min x (n + 1) = min y (n + 1) := hz
    rcases hD with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega

/-- The successor step composes exactly: applying the closure step to
the reflected stage is the next closed stage, definitionally. -/
theorem tower_step_composes (n : Nat) :
    (towerClosure n).apply = mkStage (n + 2) (n + 1) := rfl

/-- A uniform successor-step witness: for every index there is a bare
reflection and a map-saturated closure step whose application is the
next closed stage.  This theorem is pointwise; it does not construct a
trace object or prove a separate finite-prefix induction theorem. -/
theorem tower_successor_step (n : Nat) :
    ∃ (_ : BareReflection (mkStage (n + 1) n) (mkStage (n + 2) n))
      (C : ClosureStep (mkStage (n + 2) n) (towerMaps n)),
      C.apply = mkStage (n + 2) (n + 1) :=
  ⟨towerReflection n, towerClosure n, rfl⟩

/-! ## The declared finite measure and fuel termination, concretely -/

def activePairs (s h : Nat) : List (Nat × Nat) :=
  (List.range s).flatMap fun i =>
    ((List.range s).filter fun j =>
      i != j && (min i h == min j h)).map fun j => (i, j)

theorem mem_activePairs {s h i j : Nat} :
    (i, j) ∈ activePairs s h ↔
      i < s ∧ j < s ∧ i ≠ j ∧ min i h = min j h := by
  constructor
  · intro hm
    simp only [activePairs, List.mem_flatMap, List.mem_map,
               List.mem_filter, List.mem_range] at hm
    obtain ⟨a, ha, b, ⟨hb, hab⟩, heq⟩ := hm
    injection heq with h1 h2
    subst h1; subst h2
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hab
    exact ⟨ha, hb, hab.1, hab.2⟩
  · intro ⟨hi, hj, hne, hv⟩
    simp only [activePairs, List.mem_flatMap, List.mem_map,
               List.mem_filter, List.mem_range]
    refine ⟨i, hi, j, ⟨hj, ?_⟩, rfl⟩
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨hne, hv⟩

/-- The declared measure: the number of retained, protected,
observer-zero ordered pairs on the live region. -/
def measureC (s h : Nat) : Nat := (activePairs s h).length

/-- The measure characterizes activity in the concrete stages. -/
theorem mem_activePairs_iff_active {s h i j : Nat} (hne : i ≠ j) :
    (i, j) ∈ activePairs s h ↔
      ActiveObstruction (mkStage s h) i j := by
  rw [mem_activePairs]
  constructor
  · intro ⟨hi, hj, hne', hv⟩
    exact ⟨⟨hi, hj⟩, hv, hi, hj, hne'⟩
  · intro ⟨⟨hi, hj⟩, hz, _⟩
    exact ⟨hi, hj, hne, hz⟩

/-- A stage at full horizon is measure-zero (closed). -/
theorem closed_measure_zero (s : Nat) : measureC s (s - 1) = 0 := by
  unfold measureC
  have hnil : activePairs s (s - 1) = [] := by
    cases hp : activePairs s (s - 1) with
    | nil => rfl
    | cons p l =>
        exfalso
        have hm : p ∈ activePairs s (s - 1) := by
          rw [hp]; exact List.mem_cons_self
        obtain ⟨i, j⟩ := p
        rw [mem_activePairs] at hm
        obtain ⟨hi, hj, hne, hv⟩ := hm
        omega
  rw [hnil]
  rfl

/-- The pre-closure stage has positive measure: the reflected pair is
in it. -/
theorem preclose_measure_pos (n : Nat) : 0 < measureC (n + 2) n := by
  have hm : (n, n + 1) ∈ activePairs (n + 2) n :=
    mem_activePairs.mpr ⟨by omega, by omega, by omega, by omega⟩
  have hne := List.ne_nil_of_mem hm
  unfold measureC
  cases hp : activePairs (n + 2) n with
  | nil => exact absurd hp hne
  | cons a l => simp

/-- Concrete finite evidence for the tower demand predicate.  Unlike
the abstract predicate interface, this enumerator is a list so its
cardinality can be checked. -/
def towerDemandList (n : Nat) : List (Nat × Nat) :=
  [(n, n + 1), (n + 1, n)]

theorem tower_demand_characterized (n x y : Nat) :
    towerDemand n x y ↔ (x, y) ∈ towerDemandList n := by
  unfold towerDemand towerDemandList
  constructor
  · intro h
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  · intro h
    rcases List.mem_cons.mp h with heq | h'
    · injection heq with h1 h2
      exact Or.inl ⟨h1, h2⟩
    · rcases List.mem_cons.mp h' with heq | h0
      · injection heq with h1 h2
        exact Or.inr ⟨h1, h2⟩
      · cases h0

theorem tower_demand_bound (n : Nat) : (towerDemandList n).length = 2 :=
  rfl

/-- The concrete driver: close if no active pair remains, else one
same-carrier re-synchronization.  (This family never needs an
extension — its result type has room at every horizon; the family that
has no closed view in its declared grammar is below.) -/
def towerNext (st : Nat × Nat) :
    Option ((Nat × Nat) ⊕ ExtensionProposal Nat (Nat × Nat)) :=
  if activePairs st.1 st.2 = [] then none
  else some (.inl (st.1, st.1 - 1))

theorem towerNext_decrease (st st' : Nat × Nat)
    (h : towerNext st = some (.inl st')) :
    measureC st'.1 st'.2 < measureC st.1 st.2 := by
  unfold towerNext at h
  split at h
  · cases h
  · rename_i hne
    cases h
    show measureC st.1 (st.1 - 1) < measureC st.1 st.2
    rw [closed_measure_zero]
    unfold measureC
    cases hp : activePairs st.1 st.2 with
    | nil => exact absurd hp hne
    | cons a l => simp

/-- **Fuel termination, concretely**: with fuel exceeding the declared
measure, the tower driver reaches `closed` or `proposal` — via the
strict decrease and the generic driver theorem. -/
theorem tower_fuel_terminates (s h fuel : Nat)
    (hfuel : measureC s h < fuel) :
    (∃ st, drive towerNext fuel (s, h) = .closed st) ∨
      (∃ st p, drive towerNext fuel (s, h) = .proposal st p) :=
  drive_terminates towerNext (fun st => measureC st.1 st.2)
    towerNext_decrease fuel (s, h) hfuel

/-! ## A bounded observer grammar with no closed view

Three protected points, observers drawn from the Boolean-view grammar.
Whatever view is chosen — including any refinement chosen later — two
points collide, so no view in this grammar closes the stage.  A proposal
requesting new observer structure is defined below as available data;
no theorem here derives a decision procedure that must select it. -/

theorem bool_view_pigeonhole (view : Nat → Bool) :
    view 0 = view 1 ∨ view 0 = view 2 ∨ view 1 = view 2 := by
  cases h0 : view 0 <;> cases h1 : view 1 <;> cases h2 : view 2 <;>
    decide

def bStage (view : Nat → Bool) : Stage Nat (Bool × Bool) where
  live i := i < 3
  retained i j := i < 3 ∧ j < 3
  guarded i j := i < 3 ∧ j < 3 ∧ i ≠ j
  obs := kernelObs view

/-- Every Boolean-view observer leaves an active obstruction among
three protected points. -/
theorem bool_grammar_obstruction (view : Nat → Bool) :
    ∃ x y, x ≠ y ∧ ActiveObstruction (bStage view) x y := by
  rcases bool_view_pigeonhole view with h | h | h
  · exact ⟨0, 1, by omega,
      ⟨by omega, by omega⟩, h, by omega, by omega, by omega⟩
  · exact ⟨0, 2, by omega,
      ⟨by omega, by omega⟩, h, by omega, by omega, by omega⟩
  · exact ⟨1, 2, by omega,
      ⟨by omega, by omega⟩, h, by omega, by omega, by omega⟩

/-- No Boolean view in the declared grammar closes the family. -/
theorem no_bool_view_is_closed (view : Nat → Bool) :
    ∃ x y, x ≠ y ∧ ActiveObstruction (bStage view) x y :=
  bool_grammar_obstruction view

/-- An available proposal for this family: a request for new observer
structure carrying the undischarged demand set.  Data only — no stage
is constructed from it here, and no decision theorem forces its use. -/
def boolProposal (view' : Nat → Bool) :
    ExtensionProposal Nat (Bool × Bool) :=
  { kind := .observerStructure
    demanded := fun x y =>
      x < 3 ∧ y < 3 ∧ x ≠ y ∧ ZeroRel (kernelObs view') x y }

/-! ## Countermodels

Each names a feature that does **not**, by itself, produce
observer-visible difference.  Each accompanying stage is unprotected,
and the theorem explicitly verifies that its displayed pair is not an
active obstruction.  All are concrete finite instances. -/

/-- **Freshness alone.**  The tower's new point `1` (outside the live
image of the size-1 stage) is observer-zero with its parent under the stale
horizon; with protection removed, it is not an active obstruction
either. -/
def freshUnguarded : Stage Nat (Nat × Nat) :=
  { mkStage 2 0 with guarded := fun _ _ => False }

theorem cm_freshness :
    ((0 : Nat) ≠ 1) ∧ ZeroRel (mkStage 2 0).obs 0 1 ∧
      ¬ ActiveObstruction freshUnguarded 0 1 :=
  ⟨by decide, by show cview 0 0 = cview 0 1; decide,
   no_guard_no_obstruction _ (fun _ _ h => h) 0 1⟩

/-- **Tagging alone.**  A presence tag carried by both points: the
kernel observer of the tag bit sees zero, and without protection there
is no obstruction. -/
def tagView (i : Nat) : Bool := decide (0 < i)

def tagStage : Stage Nat (Bool × Bool) :=
  { live := fun i => i < 3
    retained := fun i j => i < 3 ∧ j < 3
    guarded := fun _ _ => False
    obs := kernelObs tagView }

theorem cm_tagging :
    tagView 1 = true ∧ tagView 2 = true ∧ ((1 : Nat) ≠ 2) ∧
      ZeroRel tagStage.obs 1 2 ∧ ¬ ActiveObstruction tagStage 1 2 :=
  ⟨by decide, by decide, by decide,
   by show tagView 1 = tagView 2; decide,
   no_guard_no_obstruction _ (fun _ _ h => h) 1 2⟩

/-- **An edge alone.**  Under a symmetric incidence view, both
endpoints of the single edge look identical: an admitted relation
instance does not by itself separate (or orient) its endpoints. -/
def edgeView (i : Nat) : Bool :=
  [((0 : Nat), (1 : Nat))].any fun e => e.1 == i || e.2 == i

def edgeStage : Stage Nat (Bool × Bool) where
  live i := i < 2
  retained i j := i < 2 ∧ j < 2
  guarded := fun _ _ => False
  obs := kernelObs edgeView

theorem cm_edge :
    edgeView 0 = true ∧ edgeView 1 = true ∧ ((0 : Nat) ≠ 1) ∧
      ZeroRel edgeStage.obs 0 1 ∧ ¬ ActiveObstruction edgeStage 0 1 := by
  refine ⟨by decide, by decide, by decide, ?_,
    no_guard_no_obstruction _ (fun _ _ h => h) 0 1⟩
  show edgeView 0 = edgeView 1
  decide

/-- **A new hash alone.**  An injective label external to the observer (here
the identity) that the observer does not read: distinct hashes, zero
difference. -/
def hashStage : Stage Nat (Unit × Unit) where
  live i := i < 2
  retained i j := i < 2 ∧ j < 2
  guarded := fun _ _ => False
  obs := kernelObs (fun _ : Nat => ())

theorem cm_hash :
    (∀ i j : Nat, (fun x => x) i = (fun x => x) j → i = j) ∧
      ((0 : Nat) ≠ 1) ∧
      ZeroRel hashStage.obs 0 1 ∧ ¬ ActiveObstruction hashStage 0 1 :=
  ⟨fun _ _ h => h, by decide, rfl,
   no_guard_no_obstruction _ (fun _ _ h => h) 0 1⟩

/-- **Repetition alone.**  Two occurrence indices presenting one token:
the token view collapses them; occurrence multiplicity is invisible to
a presence-grade observer. -/
def tokenOf : Nat → Unit := fun _ => ()

def repetitionStage : Stage Nat (Unit × Unit) where
  live i := i < 2
  retained i j := i < 2 ∧ j < 2
  guarded := fun _ _ => False
  obs := kernelObs tokenOf

theorem cm_repetition :
    tokenOf 0 = tokenOf 1 ∧ ((0 : Nat) ≠ 1) ∧
      ZeroRel repetitionStage.obs 0 1 ∧
      ¬ ActiveObstruction repetitionStage 0 1 :=
  ⟨rfl, by decide, rfl,
   no_guard_no_obstruction _ (fun _ _ h => h) 0 1⟩

end DiffInterface

```

### `lean4/Derivation/ObsDescent.lean`

```lean
import Derivation.DiffInterface
import Derivation.Compression

/-!
# Observer descent: the quotient-descent layer over the native observer

The native `DiffInterface.DiffObs` already carries the typed difference
operation, the zero relation, its equivalence proof, and the quotient
(`ObsQuotient`) with the soundness half (`obsQuotient_eq_of_zero`).
This module completes that layer with the descent theory the quotient
earns, and nothing more:

1. **Exactness**: the quotient identifies *exactly* the zero-pairs
   (`obsQuotient_exact`, `obsQuotient_mk_eq_iff`), and every class is
   the class of a point (`obsQuotient_mk_surjective`) — the projection
   is epi by quotient induction, which is why every uniqueness
   statement below is global rather than image-scoped.
2. **Unary descent**: a view `f : X → Y` factors through the quotient
   iff it is constant on zero-classes (`ClassConstant`,
   `descend_exists_iff`), uniquely (`descend_unique`); a zero-pair on
   which the view disagrees blocks descent
   (`descend_blocked_of_witness`).
3. **Binary descent of the difference map itself** (`DeltaConstant`,
   `deltaDescend_exists_iff`, `deltaDescend_unique`,
   `deltaDescend_blocked_of_witness`).
4. **Pairing**: a pair view is compatible exactly componentwise
   (`classConstant_pair_iff`, `pair_descend_exists_iff`); a
   compatible view paired with a component that disagrees on a
   zero-pair descends alone and is blocked jointly
   (`view_descends_pair_blocked`).
5. **The mod-setoid layer, collapsed**: descent into a further
   quotient of the value side reduces to the equality layer at
   `Quotient.mk S ∘ f` (`classConstant_comp_mk_iff`), with the
   existence forms (`descendMod_exists_iff`,
   `deltaDescendMod_exists_iff`), coarsening transport (`coarsenMap`,
   `descendMod_exists_of_coarsen`), and the product setoid
   (`pairSetoid`, `pairSetoid_mk_eq_iff`).
6. **Tag realization**: a tag-augmented view observer is the native
   `kernelObs` of the view composed with the second projection
   (`tag_view_zeroRel`) — the tag component adds no observational
   content, definitionally.
7. **The integer tail**: the subtraction observer on `Int`
   (`intDiffObs`) with the one-line arithmetic lemmas that subsume
   value-difference reasoning, and the record that difference values
   carry orientation while the zero relation cannot
   (`value_orientation_survives`).
8. **The all-zero countermodel** (`collapseAllObs`): a two-point
   observer whose declared zero relation identifies everything while
   its difference map still separates — the difference map is not
   class-constant, so neither it nor the identity view descends
   (`collapseAllObs_not_deltaConstant`,
   `collapseAllObs_no_delta_descend`,
   `collapseAllObs_id_not_classConstant`,
   `collapseAllObs_no_view_descend`).  `Bool` is minimal — METATHEORY,
   not a Lean theorem: on a subsingleton every map is class-constant
   (`Subsingleton.elim`), so no descent obstruction can live there.
9. **The factorization dictionary**: global quotient descent for a
   kernel observer is exactly the native list-scoped factorization
   quantified over *every* represented domain
   (`classConstant_iff_fiberConstant_all`,
   `descend_iff_factorsOn_all`); at any one fixed domain the native
   notion is strictly weaker (`fiberConstant_fixed_D_not_classConstant`);
   the question-family form of the pairing law is signature splitting
   over list append (`sigEq_append_iff`).

Metatheory used (declared): types, functions, propositional logic,
the quotient machinery of the metalanguage (`Quotient.lift`,
`Quotient.lift₂`, `Quotient.sound`, `Quotient.exact`), function
extensionality, and linear integer arithmetic (`omega`).  No choice,
no excluded middle.
-/

namespace ObsDescent

open DiffInterface

variable {X R Y Z : Type}

/-! ## Exactness of the observer quotient -/

/-- The quotient identifies only zero-pairs: the exactness half,
converse to the sealed `obsQuotient_eq_of_zero`. -/
theorem obsQuotient_exact (O : DiffObs X R) {x y : X}
    (h : ObsQuotient.mk O x = ObsQuotient.mk O y) : ZeroRel O x y :=
  Quotient.exact h

/-- Classes are equal exactly on zero-pairs. -/
theorem obsQuotient_mk_eq_iff (O : DiffObs X R) (x y : X) :
    ObsQuotient.mk O x = ObsQuotient.mk O y ↔ ZeroRel O x y :=
  ⟨obsQuotient_exact O, obsQuotient_eq_of_zero O⟩

/-- Every class is the class of a point: the projection is epi, by
quotient induction.  This is the exact reason descent uniqueness in
this module is global where image-scoped presentation uniqueness is
not. -/
theorem obsQuotient_mk_surjective (O : DiffObs X R)
    (q : ObsQuotient O) : ∃ x, ObsQuotient.mk O x = q :=
  Quotient.inductionOn q fun x => ⟨x, rfl⟩

/-! ## Unary descent -/

/-- Compatibility of a view with the observer: constant on
zero-classes. -/
def ClassConstant (O : DiffObs X R) (f : X → Y) : Prop :=
  ∀ x y, ZeroRel O x y → f x = f y

/-- The descended view on the quotient. -/
def descend (O : DiffObs X R) (f : X → Y)
    (hf : ClassConstant O f) : ObsQuotient O → Y :=
  Quotient.lift f hf

/-- The descended view computes on classes. -/
theorem descend_mk (O : DiffObs X R) (f : X → Y)
    (hf : ClassConstant O f) (x : X) :
    descend O f hf (ObsQuotient.mk O x) = f x := rfl

/-- **Existence iff compatibility**: a view factors through the
quotient exactly when it is constant on zero-classes. -/
theorem descend_exists_iff (O : DiffObs X R) (f : X → Y) :
    (∃ F : ObsQuotient O → Y, ∀ x, F (ObsQuotient.mk O x) = f x) ↔
      ClassConstant O f := by
  constructor
  · intro h x y hxy
    obtain ⟨F, hF⟩ := h
    calc f x = F (ObsQuotient.mk O x) := (hF x).symm
      _ = F (ObsQuotient.mk O y) := by
            rw [obsQuotient_eq_of_zero O hxy]
      _ = f y := hF y
  · intro hf
    exact ⟨descend O f hf, fun _ => rfl⟩

/-- **Global uniqueness**: two factorizations agreeing on classes are
equal on the whole quotient, because the projection is epi. -/
theorem descend_unique (O : DiffObs X R) (f : X → Y)
    (F G : ObsQuotient O → Y)
    (hF : ∀ x, F (ObsQuotient.mk O x) = f x)
    (hG : ∀ x, G (ObsQuotient.mk O x) = f x) : F = G :=
  funext fun q =>
    Quotient.inductionOn q fun x => (hF x).trans (hG x).symm

/-- A zero-pair on which the view disagrees blocks descent. -/
theorem descend_blocked_of_witness (O : DiffObs X R) (f : X → Y)
    {x y : X} (hxy : ZeroRel O x y) (hne : f x ≠ f y) :
    ¬ ∃ F : ObsQuotient O → Y, ∀ z, F (ObsQuotient.mk O z) = f z :=
  fun h => hne ((descend_exists_iff O f).mp h x y hxy)

/-! ## Binary descent of the difference map -/

/-- Compatibility of the difference map with its own zero relation:
constant on zero-classes in both arguments. -/
def DeltaConstant (O : DiffObs X R) : Prop :=
  ∀ x x' y y', ZeroRel O x x' → ZeroRel O y y' →
    O.delta x y = O.delta x' y'

/-- The descended difference map on the quotient. -/
def deltaDescend (O : DiffObs X R) (h : DeltaConstant O) :
    ObsQuotient O → ObsQuotient O → R :=
  Quotient.lift₂ O.delta fun x y x' y' hx hy => h x x' y y' hx hy

/-- The descended difference map computes on classes. -/
theorem deltaDescend_mk (O : DiffObs X R) (h : DeltaConstant O)
    (x y : X) :
    deltaDescend O h (ObsQuotient.mk O x) (ObsQuotient.mk O y) =
      O.delta x y := rfl

/-- **Existence iff compatibility, binary form**: the difference map
factors through the quotient in both arguments exactly when it is
constant on zero-classes in both. -/
theorem deltaDescend_exists_iff (O : DiffObs X R) :
    (∃ F : ObsQuotient O → ObsQuotient O → R,
        ∀ x y, F (ObsQuotient.mk O x) (ObsQuotient.mk O y) =
          O.delta x y) ↔
      DeltaConstant O := by
  constructor
  · intro h x x' y y' hx hy
    obtain ⟨F, hF⟩ := h
    calc O.delta x y
        = F (ObsQuotient.mk O x) (ObsQuotient.mk O y) :=
          (hF x y).symm
      _ = F (ObsQuotient.mk O x') (ObsQuotient.mk O y') := by
            rw [obsQuotient_eq_of_zero O hx,
                obsQuotient_eq_of_zero O hy]
      _ = O.delta x' y' := hF x' y'
  · intro h
    exact ⟨deltaDescend O h, fun _ _ => rfl⟩

/-- Symmetric two-map uniqueness for the descended difference map. -/
theorem deltaDescend_unique (O : DiffObs X R)
    (F G : ObsQuotient O → ObsQuotient O → R)
    (hF : ∀ x y, F (ObsQuotient.mk O x) (ObsQuotient.mk O y) =
      O.delta x y)
    (hG : ∀ x y, G (ObsQuotient.mk O x) (ObsQuotient.mk O y) =
      O.delta x y) : F = G :=
  funext fun q₁ => funext fun q₂ =>
    Quotient.inductionOn₂ q₁ q₂ fun x y =>
      (hF x y).trans (hG x y).symm

/-- A pair of zero-pairs on which the difference values disagree
blocks descent of the difference map. -/
theorem deltaDescend_blocked_of_witness (O : DiffObs X R)
    {x x' y y' : X} (hx : ZeroRel O x x') (hy : ZeroRel O y y')
    (hne : O.delta x y ≠ O.delta x' y') :
    ¬ ∃ F : ObsQuotient O → ObsQuotient O → R,
        ∀ x y, F (ObsQuotient.mk O x) (ObsQuotient.mk O y) =
          O.delta x y :=
  fun h => hne ((deltaDescend_exists_iff O).mp h x x' y y' hx hy)

/-! ## Pairing and the flagship obstruction -/

/-- A pair view is class-constant exactly when both components
are. -/
theorem classConstant_pair_iff (O : DiffObs X R) (f : X → Y)
    (g : X → Z) :
    ClassConstant O (fun x => (f x, g x)) ↔
      ClassConstant O f ∧ ClassConstant O g := by
  constructor
  · intro h
    exact ⟨fun x y hxy => congrArg Prod.fst (h x y hxy),
           fun x y hxy => congrArg Prod.snd (h x y hxy)⟩
  · intro h x y hxy
    show (f x, g x) = (f y, g y)
    rw [h.1 x y hxy, h.2 x y hxy]

/-- The pair view descends exactly when both components descend. -/
theorem pair_descend_exists_iff (O : DiffObs X R) (f : X → Y)
    (g : X → Z) :
    (∃ F : ObsQuotient O → Y × Z,
        ∀ x, F (ObsQuotient.mk O x) = (f x, g x)) ↔
      (∃ Fy : ObsQuotient O → Y,
          ∀ x, Fy (ObsQuotient.mk O x) = f x) ∧
        (∃ Fz : ObsQuotient O → Z,
            ∀ x, Fz (ObsQuotient.mk O x) = g x) := by
  constructor
  · intro h
    have hc := (classConstant_pair_iff O f g).mp
      ((descend_exists_iff O fun x => (f x, g x)).mp h)
    exact ⟨(descend_exists_iff O f).mpr hc.1,
           (descend_exists_iff O g).mpr hc.2⟩
  · intro h
    exact (descend_exists_iff O fun x => (f x, g x)).mpr
      ((classConstant_pair_iff O f g).mpr
        ⟨(descend_exists_iff O f).mp h.1,
         (descend_exists_iff O g).mp h.2⟩)

/-- **The flagship obstruction, in witness form**: a class-constant
view descends alone, while pairing it with a component that disagrees
on a zero-pair blocks the joint descent. -/
theorem view_descends_pair_blocked (O : DiffObs X R) (f : X → Y)
    (g : X → Z) (hf : ClassConstant O f) {x y : X}
    (hxy : ZeroRel O x y) (hg : g x ≠ g y) :
    (∃ F : ObsQuotient O → Y, ∀ z, F (ObsQuotient.mk O z) = f z) ∧
      ¬ ∃ F : ObsQuotient O → Y × Z,
          ∀ z, F (ObsQuotient.mk O z) = (f z, g z) :=
  ⟨(descend_exists_iff O f).mpr hf,
   descend_blocked_of_witness O (fun z => (f z, g z)) hxy
     fun he => hg (congrArg Prod.snd he)⟩

/-! ## The mod-setoid layer, collapsed to the equality layer -/

/-- Transport along a coarsening of setoids on the value side. -/
def coarsenMap (S T : Setoid Y)
    (h : ∀ a b, S.r a b → T.r a b) : Quotient S → Quotient T :=
  Quotient.lift (fun a => Quotient.mk T a)
    fun a b hab => Quotient.sound (h a b hab)

/-- The coarsening transport computes on classes. -/
theorem coarsenMap_mk (S T : Setoid Y)
    (h : ∀ a b, S.r a b → T.r a b) (a : Y) :
    coarsenMap S T h (Quotient.mk S a) = Quotient.mk T a := rfl

/-- **The key reduction**: a view into a value quotient is
class-constant exactly when the underlying view is compatible up to
the value setoid.  Every mod-setoid descent statement is the
corresponding equality-layer statement at `Quotient.mk S ∘ f`,
through this lemma. -/
theorem classConstant_comp_mk_iff (O : DiffObs X R) (f : X → Y)
    (S : Setoid Y) :
    ClassConstant O (fun x => Quotient.mk S (f x)) ↔
      ∀ x y, ZeroRel O x y → S.r (f x) (f y) :=
  ⟨fun h x y hxy => Quotient.exact (h x y hxy),
   fun h x y hxy => Quotient.sound (h x y hxy)⟩

/-- Existence form of mod-setoid descent for views. -/
theorem descendMod_exists_iff (O : DiffObs X R) (f : X → Y)
    (S : Setoid Y) :
    (∃ F : ObsQuotient O → Quotient S,
        ∀ x, F (ObsQuotient.mk O x) = Quotient.mk S (f x)) ↔
      ∀ x y, ZeroRel O x y → S.r (f x) (f y) :=
  (descend_exists_iff O fun x => Quotient.mk S (f x)).trans
    (classConstant_comp_mk_iff O f S)

/-- Existence form of mod-setoid descent for the difference map. -/
theorem deltaDescendMod_exists_iff (O : DiffObs X R) (S : Setoid R) :
    (∃ F : ObsQuotient O → ObsQuotient O → Quotient S,
        ∀ x y, F (ObsQuotient.mk O x) (ObsQuotient.mk O y) =
          Quotient.mk S (O.delta x y)) ↔
      ∀ x x' y y', ZeroRel O x x' → ZeroRel O y y' →
        S.r (O.delta x y) (O.delta x' y') := by
  constructor
  · intro h x x' y y' hx hy
    obtain ⟨F, hF⟩ := h
    have he : Quotient.mk S (O.delta x y) =
        Quotient.mk S (O.delta x' y') := by
      calc Quotient.mk S (O.delta x y)
          = F (ObsQuotient.mk O x) (ObsQuotient.mk O y) :=
            (hF x y).symm
        _ = F (ObsQuotient.mk O x') (ObsQuotient.mk O y') := by
              rw [obsQuotient_eq_of_zero O hx,
                  obsQuotient_eq_of_zero O hy]
        _ = Quotient.mk S (O.delta x' y') := hF x' y'
    exact Quotient.exact he
  · intro h
    exact ⟨Quotient.lift₂ (fun x y => Quotient.mk S (O.delta x y))
        (fun x y x' y' hx hy => Quotient.sound (h x x' y y' hx hy)),
      fun _ _ => rfl⟩

/-- The product setoid on a pair of value types. -/
def pairSetoid (S : Setoid Y) (T : Setoid Z) : Setoid (Y × Z) where
  r p q := S.r p.1 q.1 ∧ T.r p.2 q.2
  iseqv :=
    { refl := fun p => ⟨S.iseqv.refl p.1, T.iseqv.refl p.2⟩
      symm := fun h => ⟨S.iseqv.symm h.1, T.iseqv.symm h.2⟩
      trans := fun h1 h2 =>
        ⟨S.iseqv.trans h1.1 h2.1, T.iseqv.trans h1.2 h2.2⟩ }

/-- Product-setoid classes are equal exactly componentwise. -/
theorem pairSetoid_mk_eq_iff (S : Setoid Y) (T : Setoid Z)
    (p q : Y × Z) :
    Quotient.mk (pairSetoid S T) p = Quotient.mk (pairSetoid S T) q ↔
      S.r p.1 q.1 ∧ T.r p.2 q.2 :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Mod-setoid descent transports along value-side coarsening. -/
theorem descendMod_exists_of_coarsen (O : DiffObs X R) (f : X → Y)
    (S T : Setoid Y) (h : ∀ a b, S.r a b → T.r a b) :
    (∃ F : ObsQuotient O → Quotient S,
        ∀ x, F (ObsQuotient.mk O x) = Quotient.mk S (f x)) →
      ∃ F : ObsQuotient O → Quotient T,
        ∀ x, F (ObsQuotient.mk O x) = Quotient.mk T (f x) :=
  fun ⟨F, hF⟩ =>
    ⟨fun q => coarsenMap S T h (F q),
     fun x => (congrArg (coarsenMap S T h) (hF x)).trans
       (coarsenMap_mk S T h (f x))⟩

/-! ## Tag-augmented views are kernel observers -/

/-- A tag-augmented view observer is the native `kernelObs` of the
view composed with the second projection: the tag component adds no
observational content, definitionally. -/
theorem tag_view_zeroRel {K X G : Type} (φ : X → G) (s t : K × X) :
    ZeroRel (kernelObs fun p : K × X => φ p.2) s t ↔
      φ s.2 = φ t.2 := Iff.rfl

/-! ## The integer subtraction observer and its tail -/

/-- The subtraction observer on the integers: difference is
subtraction, zero is the literal zero, and the three law fields are
proved (not admitted) by linear arithmetic. -/
def intDiffObs : DiffObs Int Int where
  delta a b := a - b
  Zero v := v = 0
  zero_refl x := by show x - x = 0; omega
  zero_symm := fun {x y} h => by
    have h' : x - y = 0 := h
    show y - x = 0
    omega
  zero_trans := fun {x y z} h1 h2 => by
    have h1' : x - y = 0 := h1
    have h2' : y - z = 0 := h2
    show x - z = 0
    omega

/-- Its zero relation is equality. -/
theorem intDiffObs_zeroRel (a b : Int) :
    ZeroRel intDiffObs a b ↔ a = b := by
  show a - b = 0 ↔ a = b
  constructor
  · intro h
    omega
  · intro h
    omega

/-- Nonzero subtraction is exactly value inequality: the one-line
subsumption lemma for inequality tails on the integers. -/
theorem int_sub_ne_zero_iff (a b : Int) : a - b ≠ 0 ↔ a ≠ b := by
  constructor
  · intro h he
    omega
  · intro h he
    omega

/-- Strict order gives nonzero subtraction. -/
theorem int_sub_ne_zero_of_gt (a b : Int) (h : b < a) : a - b ≠ 0 := by
  omega

/-- Shift cancellation: a common summand drops out of the
difference. -/
theorem int_shift_cancel (a c b : Int) :
    (a + c + 2 * b) - (a + c) = 2 * b := by
  omega

/-- Doubling detects zero on the integers. -/
theorem int_two_mul_eq_zero_iff (b : Int) : 2 * b = 0 ↔ b = 0 := by
  constructor
  · intro h
    omega
  · intro h
    omega

/-- Additive cancellation of a declared shift. -/
theorem int_add_sub_cancel (s d : Int) : (s + d) - s = d := by
  omega

/-- Difference values carry orientation; the zero relation cannot:
the two ordered difference values at a distinct pair differ, while
the zero relation holds of neither order and so agrees on both. -/
theorem value_orientation_survives :
    intDiffObs.delta 0 1 ≠ intDiffObs.delta 1 0 ∧
      (ZeroRel intDiffObs 0 1 ↔ ZeroRel intDiffObs 1 0) := by
  constructor
  · show (0 : Int) - 1 ≠ 1 - 0
    omega
  · show ((0 : Int) - 1 = 0) ↔ ((1 : Int) - 0 = 0)
    constructor
    · intro h
      omega
    · intro h
      omega

/-! ## The all-zero countermodel -/

/-- The all-zero observer on `Bool`: the difference map is the first
projection — it still separates the two points — while the declared
zero predicate accepts every value.  This is the observer incarnation
of the native quotient barrier: total collapse with surviving
value-level difference. -/
def collapseAllObs : DiffObs Bool Bool where
  delta x _ := x
  Zero _ := True
  zero_refl _ := trivial
  zero_symm _ := trivial
  zero_trans _ _ := trivial

/-- Every pair is a zero-pair: the quotient has a single class. -/
theorem collapseAllObs_all_zero :
    ∀ a b : Bool, ZeroRel collapseAllObs a b :=
  fun _ _ => trivial

/-- The difference map is not constant on zero-classes: the declared
zero relation destroys the compatibility of its own difference
map. -/
theorem collapseAllObs_not_deltaConstant :
    ¬ DeltaConstant collapseAllObs :=
  fun h => Bool.noConfusion (h true false true false trivial trivial)

/-- Hence the difference map does not descend to the quotient: the
value-level structure survives no total collapse. -/
theorem collapseAllObs_no_delta_descend :
    ¬ ∃ F : ObsQuotient collapseAllObs →
        ObsQuotient collapseAllObs → Bool,
        ∀ x y, F (ObsQuotient.mk collapseAllObs x)
          (ObsQuotient.mk collapseAllObs y) =
            collapseAllObs.delta x y :=
  fun h => collapseAllObs_not_deltaConstant
    ((deltaDescend_exists_iff collapseAllObs).mp h)

/-- The identity view is not class-constant over the total
collapse. -/
theorem collapseAllObs_id_not_classConstant :
    ¬ ClassConstant collapseAllObs (fun x => x) :=
  fun h => Bool.noConfusion (h true false trivial)

/-- Hence no factorization of the identity view exists: nothing on
the one-class quotient recovers the two points.  The carrier is
minimal — on a subsingleton carrier every view is class-constant. -/
theorem collapseAllObs_no_view_descend :
    ¬ ∃ F : ObsQuotient collapseAllObs → Bool,
        ∀ x, F (ObsQuotient.mk collapseAllObs x) = x :=
  fun h => collapseAllObs_id_not_classConstant
    ((descend_exists_iff collapseAllObs fun x => x).mp h)

/-! ## The factorization dictionary with target-relative compression

The native `Compression` layer factors questions through
presentations on a *represented* finite domain `D : List Nat`; the
quotient-descent layer above factors views through the observer
quotient *globally*.  The dictionary: for a kernel observer, global
descent is exactly factorization over every represented domain — the
same third notion, priced once by `Quot.sound` gluing and once by
representedness with first-match selection. -/

/-- Class-constancy for a kernel observer is fiber-constancy over
every represented domain. -/
theorem classConstant_iff_fiberConstant_all (p q : Nat → Nat) :
    ClassConstant (kernelObs p) q ↔
      ∀ D : List Nat, Compression.FiberConstant D p q := by
  constructor
  · intro h D x _ x' _ hp
    exact h x x' hp
  · intro h x y hp
    exact h [x, y] x List.mem_cons_self y
      (List.mem_cons_of_mem x List.mem_cons_self) hp

/-- **The dictionary headline**: a view descends to the observer
quotient of a kernel observer exactly when it factors through the
presentation on every represented domain. -/
theorem descend_iff_factorsOn_all (p q : Nat → Nat) :
    (∃ F : ObsQuotient (kernelObs p) → Nat,
        ∀ x, F (ObsQuotient.mk (kernelObs p) x) = q x) ↔
      ∀ D : List Nat, Compression.FactorsOn D p q :=
  (descend_exists_iff (kernelObs p) q).trans
    ((classConstant_iff_fiberConstant_all p q).trans
      ⟨fun h D => (Compression.factors_iff_fiberConstant D p q).mpr
          (h D),
       fun h D => (Compression.factors_iff_fiberConstant D p q).mp
          (h D)⟩)

/-- At a fixed represented domain the native notion is strictly
weaker: over the empty domain every question is vacuously
fiber-constant, while the identity view over the constant
presentation is not class-constant.  The `∀ D` quantifier in the
dictionary is not removable. -/
theorem fiberConstant_fixed_D_not_classConstant :
    Compression.FiberConstant [] (fun _ => 0) (fun x => x) ∧
      ¬ ClassConstant (kernelObs fun _ : Nat => 0) (fun x => x) :=
  ⟨fun _ hx => (nomatch hx),
   fun h => absurd (h 0 1 rfl) (by decide)⟩

/-- The question-family form of the pairing law: signature equality
over an appended family splits componentwise, exactly as pair descent
splits into component descents. -/
theorem sigEq_append_iff (Q₁ Q₂ : List (Nat → Nat)) (x x' : Nat) :
    Compression.SigEq (Q₁ ++ Q₂) x x' ↔
      Compression.SigEq Q₁ x x' ∧ Compression.SigEq Q₂ x x' :=
  ⟨fun h => ⟨fun s hs => h s (List.mem_append.mpr (Or.inl hs)),
     fun s hs => h s (List.mem_append.mpr (Or.inr hs))⟩,
   fun h s hs => (List.mem_append.mp hs).elim (h.1 s) (h.2 s)⟩

end ObsDescent

```

### Additional definitions from `lean4/Derivation/Compression.lean` (lines 1-215, needed for `ObsDescent` dictionary theorems)

```lean
import Derivation.PrimitiveCore

/-!
# Target-relative presentation compression

A represented finite domain `D : List Nat` (membership is the domain),
a declared question family `Q : List (Nat → Nat)` (the family is
represented data — a list, not a view from nowhere), and presentations
`p : Nat → Nat`.

Results, each scoped exactly:

* **A — factorization.**  A question factors through a presentation on
  `D` iff the presentation's fibers over `D` are question-constant
  (`factors_iff_fiberConstant`).  The factoring map is unique on the
  image of `D` (`factor_unique_on_image`) and provably not unique off
  it (`factor_not_unique_off_image`).
* **B — the signature quotient.**  `pQ D Q` sends each point to the
  first element of `D` carrying the same `Q`-signature.  Its fibers
  over `D` are exactly the signature classes (`pQ_exact`); it is
  `Q`-adequate (`pQ_adequate`); it factors through every `Q`-adequate
  presentation (`pQ_coarsest`), uniquely on that presentation's image
  over `D` (`pQ_unique_on_image`).  Nothing is claimed off-image or
  for undeclared question families.
* **C — descent failure.**  If a presentation merges two points that
  some declared question separates, a witnessing question is
  constructed (list recursion, no choice principle):
  `descent_witness`.
* **D — enlargement.**  Enlarging the family only refines agreement
  (`enlarge_refines`); a class splits exactly when the enlarged family
  carries a new separator across an old agreement
  (`splits_iff_new_separator`).
* **E — no absolute adequacy.**  A presentation is adequate for
  *every* family iff it is injective on `D`
  (`absolute_adequacy_iff_injective`): absolute adequacy is exactly
  no-compression.  Every genuine compression is adequate only
  *relative to* a declared, represented question family — the family,
  its source, and its revisions are represented data, never a view
  from nowhere.
* **F — repetition and digests add no questions.**  Duplicating the
  family (`dup_no_refine`) or appending a digest of existing answers
  (`postcompose_no_refine`) separates nothing new; a genuine split
  requires a question that is not signature-determined
  (`refine_requires_separator`).  Replay is evidential only when it
  carries a new represented separator.
* **Countermodels.**  Refinement is not unique
  (`refinement_not_unique`) and equal-cost refinements tie
  (`refinement_tie`): both recorded on `D = [0,1,2]`.
* **Bound.**  The class count never exceeds `D.length`
  (`refine_bounded`); a strict split strictly increases it
  (`strict_split_increases`); hence any chain of strictly-refining
  families over a nonempty `D` has length at most `D.length`
  (`chain_bounded`, `strict_steps_lt`).

Metatheory used (declared): types, functions, lists, propositional
logic, structural recursion, and the decidability apparatus of the
metalanguage (`Decidable`, `decide`).  No choice principles.
-/

namespace Compression

/-! ## Signatures and agreement -/

/-- The answer signature of `x` under the declared family `Q`: the
list of answers, in family order.  The family is represented data. -/
def sigList (Q : List (Nat → Nat)) (x : Nat) : List Nat :=
  Q.map (fun q => q x)

/-- Agreement of `x` and `x'` on every question of the declared
family. -/
def SigEq (Q : List (Nat → Nat)) (x x' : Nat) : Prop :=
  ∀ q, q ∈ Q → q x = q x'

/-- Family agreement is exactly signature equality. -/
theorem sigEq_iff_sigList (Q : List (Nat → Nat)) (x x' : Nat) :
    SigEq Q x x' ↔ sigList Q x = sigList Q x' := by
  induction Q with
  | nil => exact ⟨fun _ => rfl, fun _ q hq => by cases hq⟩
  | cons q T ih =>
    constructor
    · intro h
      show q x :: sigList T x = q x' :: sigList T x'
      rw [h q List.mem_cons_self,
        ih.mp (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]
    · intro h q' hq'
      have hh : q x :: sigList T x = q x' :: sigList T x' := h
      injection hh with h1 h2
      cases hq' with
      | head => exact h1
      | tail _ hm => exact ih.mpr h2 q' hm

/-- `p` is adequate for the declared family on `D`: points merged by
`p` agree on every declared question.  Adequacy is target-relative by
construction. -/
def Adequate (D : List Nat) (Q : List (Nat → Nat))
    (p : Nat → Nat) : Prop :=
  ∀ x, x ∈ D → ∀ x', x' ∈ D → p x = p x' → SigEq Q x x'

/-- The fibers of `p` over `D` are `q`-constant. -/
def FiberConstant (D : List Nat) (p q : Nat → Nat) : Prop :=
  ∀ x, x ∈ D → ∀ x', x' ∈ D → p x = p x' → q x = q x'

/-- `q` factors through `p` on `D`. -/
def FactorsOn (D : List Nat) (p q : Nat → Nat) : Prop :=
  ∃ g : Nat → Nat, ∀ x, x ∈ D → g (p x) = q x

/-! ## First-match selection (replaces any library search) -/

/-- First element of `D` satisfying the boolean test, if any. -/
def pick (D : List Nat) (P : Nat → Bool) : Option Nat :=
  match D with
  | [] => none
  | a :: t => if P a then some a else pick t P

theorem pick_cons (a : Nat) (t : List Nat) (P : Nat → Bool) :
    pick (a :: t) P = if P a then some a else pick t P := rfl

theorem pick_mem (D : List Nat) (P : Nat → Bool) :
    ∀ r, pick D P = some r → r ∈ D := by
  induction D with
  | nil =>
    intro r h
    have h' : (none : Option Nat) = some r := h
    cases h'
  | cons a t ih =>
    intro r h
    rw [pick_cons] at h
    split at h
    · injection h with h1
      subst h1
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih r h)

theorem pick_holds (D : List Nat) (P : Nat → Bool) :
    ∀ r, pick D P = some r → P r = true := by
  induction D with
  | nil =>
    intro r h
    have h' : (none : Option Nat) = some r := h
    cases h'
  | cons a t ih =>
    intro r h
    rw [pick_cons] at h
    split at h
    · rename_i hp
      injection h with h1
      subst h1
      exact hp
    · exact ih r h

theorem pick_some_of_mem (D : List Nat) (P : Nat → Bool) :
    ∀ x, x ∈ D → P x = true → ∃ r, pick D P = some r := by
  induction D with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    intro x hx hP
    rw [pick_cons]
    split
    · exact ⟨a, rfl⟩
    · rename_i hpa
      cases hx with
      | head => exact absurd hP hpa
      | tail _ hm => exact ih x hm hP

/-! ## A — factorization -/

/-- A question factors through a presentation on `D` exactly when the
presentation's fibers over `D` are question-constant.  The factoring
map is built by first-match selection over the represented `D`; no
choice principle. -/
theorem factors_iff_fiberConstant (D : List Nat) (p q : Nat → Nat) :
    FactorsOn D p q ↔ FiberConstant D p q := by
  constructor
  · intro hf x hx x' hx' hp
    obtain ⟨g, hg⟩ := hf
    rw [← hg x hx, ← hg x' hx', hp]
  · intro hfc
    refine ⟨fun y => q ((pick D (fun z => decide (p z = y))).getD 0),
      ?_⟩
    intro x hx
    obtain ⟨r, hr⟩ :=
      pick_some_of_mem D (fun z => decide (p z = p x)) x hx
        (decide_eq_true rfl)
    have hrD := pick_mem D (fun z => decide (p z = p x)) r hr
    have hpr : p r = p x :=
      of_decide_eq_true (pick_holds D _ r hr)
    show q ((pick D (fun z => decide (p z = p x))).getD 0) = q x
    rw [hr]
    exact hfc r hrD x hx hpr

/-- On the image of `D`, any two factoring maps agree. -/
theorem factor_unique_on_image (D : List Nat) (p q g g' : Nat → Nat)
    (h : ∀ x, x ∈ D → g (p x) = q x)
    (h' : ∀ x, x ∈ D → g' (p x) = q x) :
    ∀ x, x ∈ D → g (p x) = g' (p x) :=
  fun x hx => (h x hx).trans (h' x hx).symm

/-- Off the image of `D`, factoring maps are not unique: a concrete
witness. -/
theorem factor_not_unique_off_image :
    ∃ (D : List Nat) (p q g g' : Nat → Nat),
      (∀ x, x ∈ D → g (p x) = q x) ∧
      (∀ x, x ∈ D → g' (p x) = q x) ∧ g ≠ g' := by
  refine ⟨[0], id, id, id, fun n => if n = 5 then 6 else n,
    fun x _ => rfl, ?_, ?_⟩
  · intro x hx
    cases hx with
    | head => decide
    | tail _ hm => cases hm
  · intro h
    exact absurd (congrFun h 5) (by decide)

/-! ## B — the signature quotient -/

/-- The signature quotient presentation: each point goes to the first
```
````

## Response

- **Status:** `completed`

Write \(Q_O=X/{\sim_O}\) and \(\pi_O(x)=[x]_O\). `DiffInterface.zeroRel_equivalence` packages the three `DiffObs` law fields into the equivalence used by `obsSetoid`. In `ObsDescent`, `obsQuotient_mk_eq_iff` gives \([x]_O=[y]_O\iff x\sim_O y\), and `obsQuotient_mk_surjective` says every class has a representative. Thus a rule on representatives, if well-defined, determines a unique function on the whole quotient.

**1. A question descends exactly when its answer is independent of the representative.**
\[
\bigl(\exists!\,\bar q:Q_O\to A,\quad \bar q\circ\pi_O=q\bigr)
\iff
\forall x,y,\quad x\sim_O y\ \Longrightarrow\ q(x)=q(y).
\]
The rule is \(\bar q([x]_O)=q(x)\). This is `ObsDescent.ClassConstant`, `descend_exists_iff`, `descend_mk`, and `descend_unique`. The scope matters: for natural-number kernel presentations, `descend_iff_factorsOn_all` relates global descent to `Compression.FactorsOn` on **every** represented list, not just one test domain.

**2. A transition descends exactly when its output *class* is independent of the representative.**
\[
\bigl(\exists!\,\bar T:Q_O\to Q_O,\quad \bar T\circ\pi_O=\pi_O\circ T\bigr)
\iff
\forall x,y,\quad x\sim_O y\ \Longrightarrow\ Tx\sim_O Ty.
\]
Apply (1) to \(\pi_O\circ T\), not to the \(X\)-valued function \(T\): the forced rule is \(\bar T([x]_O)=[Tx]_O\), which does not require \(Tx=Ty\). The existence criterion is already `ObsDescent.descendMod_exists_iff` at `T` and `obsSetoid O`. For an update **from \(Q_O\) to \(Q_{O'}\)**, the same theorem gives the test \(x\sim_O y\Rightarrow Tx\sim_{O'}Ty\).

For specified families, check (1) per question and (2) per transition. Then \(q\circ T=\bar q\circ\bar T\circ\pi_O\), and the lifts compose for successive updates. To predict *only* the next answers, test each \(q\circ T\) by (1). This tests the whole next class if joint question agreement characterizes \(\sim_O\); mere question adequacy does not say that.

**3. Refinement induces a comparison in the fine-to-coarse direction.** `DiffInterface.Refines O' O` requires the same \(X,R\) and means \(\sim_{O'}\subseteq\sim_O\), not necessarily strictly. `refines_preserves_distinctions` deduces \(\neg(x\sim_O y)\Rightarrow\neg(x\sim_{O'}y)\); the positive inclusion is the definition, not an inference from double negation.

Applying the mixed-observer test to the identity gives
\[
\sim_{O'}\subseteq\sim_O
\iff
\exists!\,p:Q_{O'}\to Q_O,\quad p\circ\pi_{O'}=\pi_O.
\]
`ObsDescent.coarsenMap` and `coarsenMap_mk` implement \(p([x]_{O'})=[x]_O\) on the two observer setoids. It is onto because \(\pi_O\) is onto. Every old descended answer remains available as \(\bar q\circ p\). If \(T\) descends at both observers, \(p\circ\bar T'=\bar T\circ p\) by evaluation on representatives.

The reverse rule \([x]_O\mapsto[x]_{O'}\) exists **iff** \(\sim_O\subseteq\sim_{O'}\). Under refinement this means equality of the zero relations, and the two rules are then inverse on every class. A witnessed split instead gives two distinct fine classes with the same \(p\)-image. Choosing one fine class per coarse class would give a section, not a two-sided inverse.

**What the stage structures supply.** `DiffInterface.StageMaps` takes declared maps with preservation proofs. `live_pres` and `zero_pres` suffice on the live subtype; `zero_pres` does not cover arbitrary inputs of \(X\). `ClosureStep` supplies a refined observer and discharges its off-diagonal active demands; `closure_preserves_old_distinctions` uses its `refines` field. `MapSaturated` closes the *demands* under exchange and declared maps, not the refined zero relation. The transition and inversion tests above are corollaries of existing quotient lemmas. A theorem that particular maps still act after closure must establish preservation for the **new** relation, globally if the full quotient is intended.

**One finite example.** Take two hearts, a diamond, and a spade. For the kernel views color and suit, attained labels name the classes (`DiffInterface.kernel_zeroRel`).

```python
color = {"H1": "red", "H2": "red", "D": "red", "S": "black"}
suit  = {"H1": "H",   "H2": "H",   "D": "D",   "S": "S"}

def factor(view, values):
    """Return the map on class labels, or None for conflicting answers."""
    g = {}
    for x, label in view.items():
        if label in g and g[label] != values[x]:
            return None
        g[label] = values[x]
    return g

def step(view, changes):
    # Unlisted cards stay put.
    return factor(view, {x: view[changes.get(x, x)] for x in view})

red = {x: color[x] == "red" for x in color}
assert factor(color, red) == {"red": True, "black": False}
assert factor(suit, color) == {"H": "red", "D": "red", "S": "black"}
assert factor(color, suit) is None

T = {"D": "S", "S": "D"}
U = {"H2": "D", "D": "H2"}
assert step(color, T) is None and step(suit, T) is not None
assert step(color, U) is not None and step(suit, U) is None
```

**In card terms:** “Red” answers the color question. But when the diamond trades places with the spade, a red heart stays red and the red diamond goes to black. There is no single next color for “red.” A suit label tells you the color; a color label cannot tell you which red suit you had.

**Our cosmological question:** If two boundary states agree on the retained relations but differ by a discarded rescaling, does a proposed continuation give them identical answers to every specified later relational question?

## Complete Record JSON

<!-- PFP_RECORD_JSON_START -->
````json
{
  "schema_version": "fugu.pfp-combined-record.v1",
  "authority_effect": "None",
  "record_id": "prompt_1_call_a_openai_astra",
  "record_kind": "direct_response",
  "generation_id": 0,
  "prompt_id": "PROMPT_1_CALL_A_OPENAI_ASTRA",
  "lineage": {
    "family_name": "direct_responses",
    "generation_id": 0,
    "parents": [],
    "mutation_kind": "direct_prompt",
    "downstream_packets": []
  },
  "source_files": [
    "_ow/oc_eschaton/prompt_1_call_a_prompt.md",
    "fugu/responses/prompt_1_call_a_openai_astra_response.md",
    "fugu/responses/prompt_1_call_a_openai_astra_receipt.json"
  ],
  "operads": {
    "mode": "direct_markdown_prompt",
    "source_packet_yaml": null,
    "template": null,
    "licensed_operators": [],
    "operad_layers": null,
    "antibody_injections": [],
    "operators_used": [],
    "intermediate_bindings": [],
    "congruence_checks": [],
    "invariant_witnesses": [],
    "candidate_antibodies_mined": [],
    "downstream_packets": [],
    "notes": "Direct Markdown prompt via /v1/responses; no formal YAML operad packet attached to this prompt."
  },
  "prompt": {
    "packet_id": "PROMPT_1_CALL_A_OPENAI_ASTRA",
    "system_prompt": null,
    "user_prompt": "# Call A — Construct the strongest justified account\n\n**Role:** Constructive mathematical collaborator\n\n## Shared context\n\nRepository: `dbccpage/19L57G1`\nRevision: `f7bc4af97ed616c9f03c791dc038ae65146bd9ff`\n\nWe are studying:\n\n\\[\nx\\sim_O y\\iff O.\\operatorname{Zero}(O.\\delta(x,y)).\n\\]\n\n`DiffObs` supplies proofs that this relation is reflexive, symmetric, and transitive. `ObsDescent` studies when a function can be recovered from the resulting quotient.\n\nOur research question is:\n\n> Under what exact terms can a quotient that suffices for specified questions also support specified subsequent changes?\n\nWork from the source. Do not assume that current agreement guarantees agreement after a change.\n\n## Prompt\n\nExplain the precise relationship among these three claims:\n\n1. A specified question \\(q:X\\to A\\) descends through the quotient map \\(\\pi:X\\to X/{\\sim_O}\\).\n2. A separately supplied transition \\(T:X\\to X\\) descends to a function \\(\\bar T\\) satisfying\n   \\[\n   \\pi\\circ T=\\bar T\\circ\\pi.\n   \\]\n3. A later observer \\(O'\\) refines \\(O\\), preserving old distinctions while potentially making additional distinctions.\n\nFor each claim, state necessary and sufficient conditions where justified. Identify what the existing files prove, what their structures require, and what would need a new theorem.\n\nIn particular: if the refined observer separates inputs previously identified, what map exists between the two quotients, in which direction, and under what terms could that map be inverted?\n\nGive one small finite example and Python code illustrating the essential issue. End with a short explanation suitable for someone learning these definitions through the card-and-color example.\n\n## Required response\n\nKeep explanatory prose under 900 words, plus necessary mathematics and code:\n\n1. Exact statement and terms.\n2. Source identifiers supporting the answer.\n3. Derivation or counterexample.\n4. What is established versus proposed.\n5. One short teaching explanation.\n6. One question this raises for a cosmological continuation that preserves relations while discarding scale.\n\nThe final cosmological question is ours to investigate; do not attribute an invented answer to Penrose.\n\n## Attached Sources (`dbccpage/19L57G1` @ `f7bc4af97ed616c9f03c791dc038ae65146bd9ff`)\n\n### `lean4/Derivation/DiffInterface.lean`\n\n```lean\n/-!\n# A native primitive-difference interface\n\nExternally imposed challenge (caller request, 2026-08-12): a\nself-contained theorem package exposing the pipeline\n\n    reflection certificate → retained/protected zero-pair\n      → active obstruction → map-saturated closure step\n      or separately represented extension proposal.\n\nEverything here is built from core Lean only; nothing is assumed about\nany downstream consumer.  An independent adapter mapping these native\ndefinitions into other types is the caller's evidence, out of scope\nhere by design.\n\nDiscipline carried over from the development: the three obstruction\nconditions (retained / observer-zero / protected) are separate\npredicates, never conflated; proposals are data, never applied;\nequivalence is proved before any quotient is constructed; the abstract\ndemand carrier is a predicate, so closure does not choose a preferred\nrepresentative; and every countermodel is a concrete finite instance.\n-/\n\nnamespace DiffInterface\n\nvariable {X X' R V : Type}\n\n/-! ## The typed difference operation\n\n`δ : X → X → R` with `Zero : R → Prop`.  The equivalence laws are\n*fields*: an observer is admitted only together with its proofs. -/\n\nstructure DiffObs (X R : Type) where\n  delta : X → X → R\n  Zero : R → Prop\n  zero_refl : ∀ x, Zero (delta x x)\n  zero_symm : ∀ {x y}, Zero (delta x y) → Zero (delta y x)\n  zero_trans : ∀ {x y z},\n    Zero (delta x y) → Zero (delta y z) → Zero (delta x z)\n\n/-- `ZeroRel x y` iff the observer's difference value is zero. -/\ndef ZeroRel (O : DiffObs X R) (x y : X) : Prop := O.Zero (O.delta x y)\n\n/-- The equivalence proof — established *before* any quotient below. -/\ntheorem zeroRel_equivalence (O : DiffObs X R) :\n    Equivalence (ZeroRel O) :=\n  ⟨fun x => O.zero_refl x, fun h => O.zero_symm h,\n   fun h1 h2 => O.zero_trans h1 h2⟩\n\n/-- Kernel observers: the difference value of a view `v : X → V` is\nthe ordered pair of views, zero exactly on view-equality.  The\nequivalence laws come for free — every concrete observer below is a\nkernel observer. -/\ndef kernelObs (view : X → V) : DiffObs X (V × V) where\n  delta x y := (view x, view y)\n  Zero p := p.1 = p.2\n  zero_refl _ := rfl\n  zero_symm h := h.symm\n  zero_trans h1 h2 := h1.trans h2\n\ntheorem kernel_zeroRel (view : X → V) (x y : X) :\n    ZeroRel (kernelObs view) x y ↔ view x = view y := Iff.rfl\n\n/-! ## The quotient — constructed only downstream of the equivalence\n\n`ObsQuotient` needs the `Setoid`, which needs `zeroRel_equivalence`:\nthe ordering discipline is enforced by the dependency itself. -/\n\ndef obsSetoid (O : DiffObs X R) : Setoid X :=\n  ⟨ZeroRel O, zeroRel_equivalence O⟩\n\ndef ObsQuotient (O : DiffObs X R) : Type := Quotient (obsSetoid O)\n\ndef ObsQuotient.mk (O : DiffObs X R) (x : X) : ObsQuotient O :=\n  Quotient.mk (obsSetoid O) x\n\n/-- The quotient identifies exactly the zero-pairs (soundness half). -/\ntheorem obsQuotient_eq_of_zero (O : DiffObs X R) {x y : X}\n    (h : ZeroRel O x y) : ObsQuotient.mk O x = ObsQuotient.mk O y :=\n  Quotient.sound h\n\n/-! ## Stages and the three separated conditions\n\nA stage carries a liveness designation, a retention relation, a\nprotection relation (`guarded` — \"protected\" is a reserved word; a\nguarded pair is one that must eventually be distinguished), and an\nobserver.  The three predicates are independent fields; no coherence\nbetween them is assumed.  The blocking lemmas below isolate each\nnecessary conjunct; the concrete countermodels later focus on examples\nwhere protection is absent. -/\n\nstructure Stage (X R : Type) where\n  live : X → Prop\n  retained : X → X → Prop\n  guarded : X → X → Prop\n  obs : DiffObs X R\n\n/-- An active obstruction is exactly the conjunction of the three\nseparated conditions: the pair is retained, the current observer does\nnot distinguish it, and it is protected. -/\ndef ActiveObstruction (S : Stage X R) (x y : X) : Prop :=\n  S.retained x y ∧ ZeroRel S.obs x y ∧ S.guarded x y\n\n/-- Same carrier, same result type, new observer. -/\ndef Stage.withObs (S : Stage X R) (O : DiffObs X R) : Stage X R :=\n  { S with obs := O }\n\n/-! Independence of the three conditions: dropping any one blocks the\nconjunction.  (Used by the countermodels.) -/\n\ntheorem no_guard_no_obstruction (S : Stage X R)\n    (h : ∀ x y, ¬ S.guarded x y) : ∀ x y, ¬ ActiveObstruction S x y :=\n  fun x y ⟨_, _, hg⟩ => h x y hg\n\ntheorem unretained_not_active (S : Stage X R) (x y : X)\n    (h : ¬ S.retained x y) : ¬ ActiveObstruction S x y :=\n  fun ⟨hr, _, _⟩ => h hr\n\ntheorem distinguished_not_active (S : Stage X R) (x y : X)\n    (h : ¬ ZeroRel S.obs x y) : ¬ ActiveObstruction S x y :=\n  fun ⟨_, hz, _⟩ => h hz\n\n/-! ## Bare reflection, factored\n\nThe step is a bundle of declared data: an old-to-new embedding with a\nretraction, a point outside the image of every old live point, a\ndeclared parent, preservation\nof old structure (zero-pairs preserved *and reflected* on the old live\nregion; retention and protection preserved), and the retained,\nprotected parent/new pair that the pre-closure observer considers\nzero. -/\n\nstructure BareReflection (S : Stage X R) (S' : Stage X' R) where\n  embed : X → X'\n  retract : X' → X\n  retract_embed : ∀ x, retract (embed x) = x\n  fresh : X'\n  fresh_live : S'.live fresh\n  fresh_from_live_image : ∀ x, S.live x → embed x ≠ fresh\n  parent : X\n  parent_live : S.live parent\n  live_embed : ∀ x, S.live x → S'.live (embed x)\n  zero_preserved : ∀ x y, S.live x → S.live y →\n    (ZeroRel S.obs x y ↔ ZeroRel S'.obs (embed x) (embed y))\n  retained_embed : ∀ x y, S.retained x y →\n    S'.retained (embed x) (embed y)\n  guarded_embed : ∀ x y, S.guarded x y → S'.guarded (embed x) (embed y)\n  pair_retained : S'.retained (embed parent) fresh\n  pair_guarded : S'.guarded (embed parent) fresh\n  pair_zero : ZeroRel S'.obs (embed parent) fresh\n\n/-- A bare-reflection certificate includes an active obstruction on its\ndeclared parent/new pair.  The conclusion uses the certificate's three\npair fields; it is not derived from freshness alone. -/\ntheorem bare_reflection_certifies_active_obstruction\n    {S : Stage X R} {S' : Stage X' R} (B : BareReflection S S') :\n    B.embed B.parent ≠ B.fresh ∧\n      ActiveObstruction S' (B.embed B.parent) B.fresh :=\n  ⟨B.fresh_from_live_image _ B.parent_live,\n   B.pair_retained, B.pair_zero, B.pair_guarded⟩\n\n/-! ## Observer refinement -/\n\n/-- `O₂` refines `O₁`: strictly fewer identifications are permitted —\nevery zero-pair of the refined observer was already zero before. -/\ndef Refines (O₂ O₁ : DiffObs X R) : Prop :=\n  ∀ x y, ZeroRel O₂ x y → ZeroRel O₁ x y\n\n/-- Refinement preserves every old distinction (the contrapositive,\nstated explicitly because it is the load-bearing direction). -/\ntheorem refines_preserves_distinctions {O₂ O₁ : DiffObs X R}\n    (h : Refines O₂ O₁) :\n    ∀ x y, ¬ ZeroRel O₁ x y → ¬ ZeroRel O₂ x y :=\n  fun x y h1 h2 => h1 (h x y h2)\n\n/-! ## Preserving maps, map-saturated demands, closure steps\n\nDemands are an abstract predicate `D : X → X → Prop`, so the closure\ninterface does not select a preferred representative.  Map saturation\nrequires closure under exchange and under every declared map.  These\nmaps preserve the named stage structure; no inverse or composition law\nis assumed. -/\n\nstructure StageMaps (S : Stage X R) where\n  maps : List (X → X)\n  id_mem : (fun x => x) ∈ maps\n  live_pres : ∀ g ∈ maps, ∀ x, S.live x → S.live (g x)\n  retained_pres : ∀ g ∈ maps, ∀ x y,\n    S.retained x y → S.retained (g x) (g y)\n  guarded_pres : ∀ g ∈ maps, ∀ x y,\n    S.guarded x y → S.guarded (g x) (g y)\n  zero_pres : ∀ g ∈ maps, ∀ x y, S.live x → S.live y →\n    ZeroRel S.obs x y → ZeroRel S.obs (g x) (g y)\n\ndef MapSaturated {S : Stage X R} (G : StageMaps S)\n    (D : X → X → Prop) : Prop :=\n  (∀ x y, D x y → D y x) ∧\n    (∀ g ∈ G.maps, ∀ x y, D x y → D (g x) (g y))\n\n/-- A same-carrier closure step: it discharges a map-saturated set of\ndemands, all of which are active obstructions, by an observer\nrefinement over the *same* carrier and the *same* result type. -/\nstructure ClosureStep (S : Stage X R) (G : StageMaps S) where\n  D : X → X → Prop\n  demands_active : ∀ x y, D x y → ActiveObstruction S x y\n  demand_offdiag : ∀ x y, D x y → x ≠ y\n  map_saturated : MapSaturated G D\n  obs' : DiffObs X R\n  refines : Refines obs' S.obs\n  discharges : ∀ x y, D x y → x ≠ y → ¬ ZeroRel obs' x y\n\ndef ClosureStep.apply {S : Stage X R} {G : StageMaps S}\n    (C : ClosureStep S G) : Stage X R := S.withObs C.obs'\n\n/-- Closure preserves every old distinction. -/\ntheorem closure_preserves_old_distinctions {S : Stage X R}\n    {G : StageMaps S} (C : ClosureStep S G) :\n    ∀ x y, ¬ ZeroRel S.obs x y → ¬ ZeroRel C.apply.obs x y :=\n  refines_preserves_distinctions C.refines\n\n/-- Every demanded pair is off-diagonal by construction and stops being\nan active obstruction. -/\ntheorem closure_kills_demanded {S : Stage X R} {G : StageMaps S}\n    (C : ClosureStep S G) (x y : X) (hD : C.D x y) :\n    ¬ ActiveObstruction C.apply x y :=\n  fun ⟨_, hz, _⟩ => C.discharges x y hD (C.demand_offdiag x y hD) hz\n\n/-- Closure creates no new active obstruction: activity after a step\npulls back to activity before it.  Together with discharge, this is an\ningredient of a decrease proof; finiteness and a removed active pair are\nseparate obligations, discharged for the concrete measure below. -/\ntheorem closure_adds_no_obstruction {S : Stage X R} {G : StageMaps S}\n    (C : ClosureStep S G) (x y : X) :\n    ActiveObstruction C.apply x y → ActiveObstruction S x y :=\n  fun ⟨hr, hz, hg⟩ => ⟨hr, C.refines x y hz, hg⟩\n\n/-! ## Extension proposals — data, never transitions\n\nThe interface can represent a request for a new carrier point or new\nobserver structure as a proposal.  Constructing one changes no stage;\nauthorization and proposal selection are separate acts this package\nnever performs. -/\n\ninductive RequestKind where\n  | carrierPoint\n  | observerStructure\nderiving Repr, DecidableEq\n\nstructure ExtensionProposal (X R : Type) where\n  kind : RequestKind\n  demanded : X → X → Prop\n\ninductive ClosureOutcome (S : Stage X R) (G : StageMaps S) where\n  | step (C : ClosureStep S G)\n  | propose (p : ExtensionProposal X R)\n\n/-! ## The fuel driver and its termination -/\n\ninductive RunResult (σ P : Type) where\n  | closed (s : σ)\n  | proposal (s : σ) (p : P)\n  | outOfFuel (s : σ)\n\ndef drive {σ P : Type} (next : σ → Option (σ ⊕ P)) :\n    Nat → σ → RunResult σ P\n  | 0, s => .outOfFuel s\n  | fuel + 1, s =>\n      match next s with\n      | none => .closed s\n      | some (.inl s') => drive next fuel s'\n      | some (.inr p) => .proposal s p\n\n/-- **Fuel termination.**  If every same-carrier step strictly\ndecreases a declared finite measure, then fuel exceeding the initial\nmeasure never runs out: the driver reaches `closed` or `proposal`. -/\ntheorem drive_terminates {σ P : Type} (next : σ → Option (σ ⊕ P))\n    (μ : σ → Nat)\n    (hdec : ∀ s s', next s = some (.inl s') → μ s' < μ s) :\n    ∀ fuel s, μ s < fuel →\n      (∃ s', drive next fuel s = .closed s') ∨\n        (∃ s' p, drive next fuel s = .proposal s' p) := by\n  intro fuel\n  induction fuel with\n  | zero => intro s h; exact absurd h (Nat.not_lt_zero _)\n  | succ f ih =>\n      intro s h\n      cases hn : next s with\n      | none => exact Or.inl ⟨s, by simp [drive, hn]⟩\n      | some v =>\n          cases v with\n          | inl s' =>\n              have hd := hdec s s' hn\n              have := ih s' (by omega)\n              simpa [drive, hn] using this\n          | inr p => exact Or.inr ⟨s, p, by simp [drive, hn]⟩\n\n/-! ## The concrete realization: the reflective tower\n\nCarrier `Nat`; result type `Nat × Nat`; the observer is the kernel of\nthe horizon-capped rank view `min · h`.  A closed stage at size `s`\nhas horizon `s - 1` (every live point has its own rank); reflection\nadds a fresh point the *stale* observer cannot tell from its declared\nparent; closure re-synchronizes the horizon over the full demand\npredicate — uniformly, with no preferred pair chosen. -/\n\ndef cview (h i : Nat) : Nat := min i h\n\ndef mkStage (s h : Nat) : Stage Nat (Nat × Nat) where\n  live i := i < s\n  retained i j := i < s ∧ j < s\n  guarded i j := i < s ∧ j < s ∧ i ≠ j\n  obs := kernelObs (cview h)\n\n/-- Distinctions persist under horizon growth: the capped ranks of a\nlower horizon factor through any higher one. -/\ntheorem cview_distinct_mono {h h' i j : Nat} (hh : h ≤ h')\n    (hne : cview h i ≠ cview h j) : cview h' i ≠ cview h' j := by\n  intro he\n  apply hne\n  show min i h = min j h\n  have he' : min i h' = min j h' := he\n  omega\n\n/-- A closed tower stage has no active obstruction: with horizon\n`s - 1`, live ranks are injective. -/\ntheorem tower_closed (s : Nat) (x y : Nat)\n    (h : ActiveObstruction (mkStage s (s - 1)) x y) : False := by\n  obtain ⟨⟨hx, hy⟩, hz, _, _, hne⟩ := h\n  have hv : min x (s - 1) = min y (s - 1) := hz\n  omega\n\n/-- The bare reflection step of the tower: identity embedding and\nretraction, fresh point `n + 1`, declared parent `n`, stale observer\n(horizon still `n`). -/\ndef towerReflection (n : Nat) :\n    BareReflection (mkStage (n + 1) n) (mkStage (n + 2) n) where\n  embed := fun x => x\n  retract := fun x => x\n  retract_embed _ := rfl\n  fresh := n + 1\n  fresh_live := by show n + 1 < n + 2; omega\n  fresh_from_live_image := fun x hx => by\n    have hx' : x < n + 1 := hx\n    show x ≠ n + 1\n    omega\n  parent := n\n  parent_live := by show n < n + 1; omega\n  live_embed := fun x hx => by\n    have hx' : x < n + 1 := hx\n    show x < n + 2\n    omega\n  zero_preserved := fun x y _ _ => Iff.rfl\n  retained_embed := fun x y ⟨hx, hy⟩ =>\n    ⟨by show x < n + 2; omega, by show y < n + 2; omega⟩\n  guarded_embed := fun x y ⟨hx, hy, hne⟩ =>\n    ⟨by show x < n + 2; omega, by show y < n + 2; omega, hne⟩\n  pair_retained :=\n    ⟨by show n < n + 2; omega, by show n + 1 < n + 2; omega⟩\n  pair_guarded :=\n    ⟨by show n < n + 2; omega, by show n + 1 < n + 2; omega,\n     by show n ≠ n + 1; omega⟩\n  pair_zero := by\n    show min n n = min (n + 1) n\n    omega\n\n/-- The tower's certificate instantiates the abstract theorem: an\nactive obstruction on a parent/new pair outside the old live image. -/\ntheorem tower_obstruction (n : Nat) :\n    (n : Nat) ≠ n + 1 ∧ ActiveObstruction (mkStage (n + 2) n) n (n + 1) :=\n  bare_reflection_certifies_active_obstruction (towerReflection n)\n\n/-- A declared relation-preserving map of the pre-closure stage.  On\nthe live region it exchanges the two rank-collided top points. -/\ndef swapTop (n x : Nat) : Nat := if x < n then x else 2 * n + 1 - x\n\ntheorem swapTop_view (n x : Nat) (hx : x < n + 2) :\n    cview n (swapTop n x) = cview n x := by\n  unfold swapTop cview\n  split <;> omega\n\ntheorem swapTop_live_inj (n x y : Nat) (hx : x < n + 2) (hy : y < n + 2)\n    (h : swapTop n x = swapTop n y) : x = y := by\n  unfold swapTop at h\n  split at h <;> split at h <;> omega\n\ndef towerMaps (n : Nat) : StageMaps (mkStage (n + 2) n) where\n  maps := [fun x => x, swapTop n]\n  id_mem := List.mem_cons_self\n  live_pres := by\n    intro g hg x hx\n    rcases List.mem_cons.mp hg with rfl | hg'\n    · exact hx\n    · rcases List.mem_cons.mp hg' with rfl | h0\n      · have : x < n + 2 := hx\n        show swapTop n x < n + 2\n        unfold swapTop\n        split <;> omega\n      · cases h0\n  retained_pres := by\n    intro g hg x y hxy\n    obtain ⟨hx, hy⟩ := hxy\n    rcases List.mem_cons.mp hg with rfl | hg'\n    · exact ⟨hx, hy⟩\n    · rcases List.mem_cons.mp hg' with rfl | h0\n      · constructor <;> (unfold swapTop; split <;> omega)\n      · cases h0\n  guarded_pres := by\n    intro g hg x y hxy\n    obtain ⟨hx, hy, hne⟩ := hxy\n    rcases List.mem_cons.mp hg with rfl | hg'\n    · exact ⟨hx, hy, hne⟩\n    · rcases List.mem_cons.mp hg' with rfl | h0\n      · refine ⟨?_, ?_, ?_⟩\n        · unfold swapTop; split <;> omega\n        · unfold swapTop; split <;> omega\n        · intro he\n          exact hne (swapTop_live_inj n x y hx hy he)\n      · cases h0\n  zero_pres := by\n    intro g hg x y hx hy hz\n    rcases List.mem_cons.mp hg with rfl | hg'\n    · exact hz\n    · rcases List.mem_cons.mp hg' with rfl | h0\n      · have hx' : x < n + 2 := hx\n        have hy' : y < n + 2 := hy\n        show cview n (swapTop n x) = cview n (swapTop n y)\n        rw [swapTop_view n x hx', swapTop_view n y hy']\n        exact hz\n      · cases h0\n\n/-- The map-saturated demand predicate for the tower's obstruction:\nboth orientations of the collided pair. -/\ndef towerDemand (n : Nat) (x y : Nat) : Prop :=\n  (x = n ∧ y = n + 1) ∨ (x = n + 1 ∧ y = n)\n\n/-- The closure step of the tower: refine the observer to the new\nhorizon uniformly over the full demand predicate. -/\ndef towerClosure (n : Nat) :\n    ClosureStep (mkStage (n + 2) n) (towerMaps n) where\n  D := towerDemand n\n  demands_active := by\n    intro x y hD\n    rcases hD with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]\n    · exact ⟨⟨by omega, by omega⟩,\n        by show min n n = min (n+1) n; omega,\n        by omega, by omega, by omega⟩\n    · exact ⟨⟨by omega, by omega⟩,\n        by show min (n+1) n = min n n; omega,\n        by omega, by omega, by omega⟩\n  demand_offdiag := by\n    intro x y hD\n    rcases hD with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega\n  map_saturated := by\n    constructor\n    · intro x y hD\n      rcases hD with ⟨hx, hy⟩ | ⟨hx, hy⟩\n      · exact Or.inr ⟨hy, hx⟩\n      · exact Or.inl ⟨hy, hx⟩\n    · intro g hg x y hD\n      rcases List.mem_cons.mp hg with rfl | hg'\n      · exact hD\n      · rcases List.mem_cons.mp hg' with rfl | h0\n        · rcases hD with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]\n          · right\n            constructor <;> (unfold swapTop; split <;> omega)\n          · left\n            constructor <;> (unfold swapTop; split <;> omega)\n        · cases h0\n  obs' := kernelObs (cview (n + 1))\n  refines := by\n    intro x y hz\n    show min x n = min y n\n    have h' : min x (n + 1) = min y (n + 1) := hz\n    omega\n  discharges := by\n    intro x y hD _ hz\n    have h' : min x (n + 1) = min y (n + 1) := hz\n    rcases hD with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega\n\n/-- The successor step composes exactly: applying the closure step to\nthe reflected stage is the next closed stage, definitionally. -/\ntheorem tower_step_composes (n : Nat) :\n    (towerClosure n).apply = mkStage (n + 2) (n + 1) := rfl\n\n/-- A uniform successor-step witness: for every index there is a bare\nreflection and a map-saturated closure step whose application is the\nnext closed stage.  This theorem is pointwise; it does not construct a\ntrace object or prove a separate finite-prefix induction theorem. -/\ntheorem tower_successor_step (n : Nat) :\n    ∃ (_ : BareReflection (mkStage (n + 1) n) (mkStage (n + 2) n))\n      (C : ClosureStep (mkStage (n + 2) n) (towerMaps n)),\n      C.apply = mkStage (n + 2) (n + 1) :=\n  ⟨towerReflection n, towerClosure n, rfl⟩\n\n/-! ## The declared finite measure and fuel termination, concretely -/\n\ndef activePairs (s h : Nat) : List (Nat × Nat) :=\n  (List.range s).flatMap fun i =>\n    ((List.range s).filter fun j =>\n      i != j && (min i h == min j h)).map fun j => (i, j)\n\ntheorem mem_activePairs {s h i j : Nat} :\n    (i, j) ∈ activePairs s h ↔\n      i < s ∧ j < s ∧ i ≠ j ∧ min i h = min j h := by\n  constructor\n  · intro hm\n    simp only [activePairs, List.mem_flatMap, List.mem_map,\n               List.mem_filter, List.mem_range] at hm\n    obtain ⟨a, ha, b, ⟨hb, hab⟩, heq⟩ := hm\n    injection heq with h1 h2\n    subst h1; subst h2\n    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hab\n    exact ⟨ha, hb, hab.1, hab.2⟩\n  · intro ⟨hi, hj, hne, hv⟩\n    simp only [activePairs, List.mem_flatMap, List.mem_map,\n               List.mem_filter, List.mem_range]\n    refine ⟨i, hi, j, ⟨hj, ?_⟩, rfl⟩\n    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]\n    exact ⟨hne, hv⟩\n\n/-- The declared measure: the number of retained, protected,\nobserver-zero ordered pairs on the live region. -/\ndef measureC (s h : Nat) : Nat := (activePairs s h).length\n\n/-- The measure characterizes activity in the concrete stages. -/\ntheorem mem_activePairs_iff_active {s h i j : Nat} (hne : i ≠ j) :\n    (i, j) ∈ activePairs s h ↔\n      ActiveObstruction (mkStage s h) i j := by\n  rw [mem_activePairs]\n  constructor\n  · intro ⟨hi, hj, hne', hv⟩\n    exact ⟨⟨hi, hj⟩, hv, hi, hj, hne'⟩\n  · intro ⟨⟨hi, hj⟩, hz, _⟩\n    exact ⟨hi, hj, hne, hz⟩\n\n/-- A stage at full horizon is measure-zero (closed). -/\ntheorem closed_measure_zero (s : Nat) : measureC s (s - 1) = 0 := by\n  unfold measureC\n  have hnil : activePairs s (s - 1) = [] := by\n    cases hp : activePairs s (s - 1) with\n    | nil => rfl\n    | cons p l =>\n        exfalso\n        have hm : p ∈ activePairs s (s - 1) := by\n          rw [hp]; exact List.mem_cons_self\n        obtain ⟨i, j⟩ := p\n        rw [mem_activePairs] at hm\n        obtain ⟨hi, hj, hne, hv⟩ := hm\n        omega\n  rw [hnil]\n  rfl\n\n/-- The pre-closure stage has positive measure: the reflected pair is\nin it. -/\ntheorem preclose_measure_pos (n : Nat) : 0 < measureC (n + 2) n := by\n  have hm : (n, n + 1) ∈ activePairs (n + 2) n :=\n    mem_activePairs.mpr ⟨by omega, by omega, by omega, by omega⟩\n  have hne := List.ne_nil_of_mem hm\n  unfold measureC\n  cases hp : activePairs (n + 2) n with\n  | nil => exact absurd hp hne\n  | cons a l => simp\n\n/-- Concrete finite evidence for the tower demand predicate.  Unlike\nthe abstract predicate interface, this enumerator is a list so its\ncardinality can be checked. -/\ndef towerDemandList (n : Nat) : List (Nat × Nat) :=\n  [(n, n + 1), (n + 1, n)]\n\ntheorem tower_demand_characterized (n x y : Nat) :\n    towerDemand n x y ↔ (x, y) ∈ towerDemandList n := by\n  unfold towerDemand towerDemandList\n  constructor\n  · intro h\n    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]\n    · exact List.mem_cons_self\n    · exact List.mem_cons_of_mem _ List.mem_cons_self\n  · intro h\n    rcases List.mem_cons.mp h with heq | h'\n    · injection heq with h1 h2\n      exact Or.inl ⟨h1, h2⟩\n    · rcases List.mem_cons.mp h' with heq | h0\n      · injection heq with h1 h2\n        exact Or.inr ⟨h1, h2⟩\n      · cases h0\n\ntheorem tower_demand_bound (n : Nat) : (towerDemandList n).length = 2 :=\n  rfl\n\n/-- The concrete driver: close if no active pair remains, else one\nsame-carrier re-synchronization.  (This family never needs an\nextension — its result type has room at every horizon; the family that\nhas no closed view in its declared grammar is below.) -/\ndef towerNext (st : Nat × Nat) :\n    Option ((Nat × Nat) ⊕ ExtensionProposal Nat (Nat × Nat)) :=\n  if activePairs st.1 st.2 = [] then none\n  else some (.inl (st.1, st.1 - 1))\n\ntheorem towerNext_decrease (st st' : Nat × Nat)\n    (h : towerNext st = some (.inl st')) :\n    measureC st'.1 st'.2 < measureC st.1 st.2 := by\n  unfold towerNext at h\n  split at h\n  · cases h\n  · rename_i hne\n    cases h\n    show measureC st.1 (st.1 - 1) < measureC st.1 st.2\n    rw [closed_measure_zero]\n    unfold measureC\n    cases hp : activePairs st.1 st.2 with\n    | nil => exact absurd hp hne\n    | cons a l => simp\n\n/-- **Fuel termination, concretely**: with fuel exceeding the declared\nmeasure, the tower driver reaches `closed` or `proposal` — via the\nstrict decrease and the generic driver theorem. -/\ntheorem tower_fuel_terminates (s h fuel : Nat)\n    (hfuel : measureC s h < fuel) :\n    (∃ st, drive towerNext fuel (s, h) = .closed st) ∨\n      (∃ st p, drive towerNext fuel (s, h) = .proposal st p) :=\n  drive_terminates towerNext (fun st => measureC st.1 st.2)\n    towerNext_decrease fuel (s, h) hfuel\n\n/-! ## A bounded observer grammar with no closed view\n\nThree protected points, observers drawn from the Boolean-view grammar.\nWhatever view is chosen — including any refinement chosen later — two\npoints collide, so no view in this grammar closes the stage.  A proposal\nrequesting new observer structure is defined below as available data;\nno theorem here derives a decision procedure that must select it. -/\n\ntheorem bool_view_pigeonhole (view : Nat → Bool) :\n    view 0 = view 1 ∨ view 0 = view 2 ∨ view 1 = view 2 := by\n  cases h0 : view 0 <;> cases h1 : view 1 <;> cases h2 : view 2 <;>\n    decide\n\ndef bStage (view : Nat → Bool) : Stage Nat (Bool × Bool) where\n  live i := i < 3\n  retained i j := i < 3 ∧ j < 3\n  guarded i j := i < 3 ∧ j < 3 ∧ i ≠ j\n  obs := kernelObs view\n\n/-- Every Boolean-view observer leaves an active obstruction among\nthree protected points. -/\ntheorem bool_grammar_obstruction (view : Nat → Bool) :\n    ∃ x y, x ≠ y ∧ ActiveObstruction (bStage view) x y := by\n  rcases bool_view_pigeonhole view with h | h | h\n  · exact ⟨0, 1, by omega,\n      ⟨by omega, by omega⟩, h, by omega, by omega, by omega⟩\n  · exact ⟨0, 2, by omega,\n      ⟨by omega, by omega⟩, h, by omega, by omega, by omega⟩\n  · exact ⟨1, 2, by omega,\n      ⟨by omega, by omega⟩, h, by omega, by omega, by omega⟩\n\n/-- No Boolean view in the declared grammar closes the family. -/\ntheorem no_bool_view_is_closed (view : Nat → Bool) :\n    ∃ x y, x ≠ y ∧ ActiveObstruction (bStage view) x y :=\n  bool_grammar_obstruction view\n\n/-- An available proposal for this family: a request for new observer\nstructure carrying the undischarged demand set.  Data only — no stage\nis constructed from it here, and no decision theorem forces its use. -/\ndef boolProposal (view' : Nat → Bool) :\n    ExtensionProposal Nat (Bool × Bool) :=\n  { kind := .observerStructure\n    demanded := fun x y =>\n      x < 3 ∧ y < 3 ∧ x ≠ y ∧ ZeroRel (kernelObs view') x y }\n\n/-! ## Countermodels\n\nEach names a feature that does **not**, by itself, produce\nobserver-visible difference.  Each accompanying stage is unprotected,\nand the theorem explicitly verifies that its displayed pair is not an\nactive obstruction.  All are concrete finite instances. -/\n\n/-- **Freshness alone.**  The tower's new point `1` (outside the live\nimage of the size-1 stage) is observer-zero with its parent under the stale\nhorizon; with protection removed, it is not an active obstruction\neither. -/\ndef freshUnguarded : Stage Nat (Nat × Nat) :=\n  { mkStage 2 0 with guarded := fun _ _ => False }\n\ntheorem cm_freshness :\n    ((0 : Nat) ≠ 1) ∧ ZeroRel (mkStage 2 0).obs 0 1 ∧\n      ¬ ActiveObstruction freshUnguarded 0 1 :=\n  ⟨by decide, by show cview 0 0 = cview 0 1; decide,\n   no_guard_no_obstruction _ (fun _ _ h => h) 0 1⟩\n\n/-- **Tagging alone.**  A presence tag carried by both points: the\nkernel observer of the tag bit sees zero, and without protection there\nis no obstruction. -/\ndef tagView (i : Nat) : Bool := decide (0 < i)\n\ndef tagStage : Stage Nat (Bool × Bool) :=\n  { live := fun i => i < 3\n    retained := fun i j => i < 3 ∧ j < 3\n    guarded := fun _ _ => False\n    obs := kernelObs tagView }\n\ntheorem cm_tagging :\n    tagView 1 = true ∧ tagView 2 = true ∧ ((1 : Nat) ≠ 2) ∧\n      ZeroRel tagStage.obs 1 2 ∧ ¬ ActiveObstruction tagStage 1 2 :=\n  ⟨by decide, by decide, by decide,\n   by show tagView 1 = tagView 2; decide,\n   no_guard_no_obstruction _ (fun _ _ h => h) 1 2⟩\n\n/-- **An edge alone.**  Under a symmetric incidence view, both\nendpoints of the single edge look identical: an admitted relation\ninstance does not by itself separate (or orient) its endpoints. -/\ndef edgeView (i : Nat) : Bool :=\n  [((0 : Nat), (1 : Nat))].any fun e => e.1 == i || e.2 == i\n\ndef edgeStage : Stage Nat (Bool × Bool) where\n  live i := i < 2\n  retained i j := i < 2 ∧ j < 2\n  guarded := fun _ _ => False\n  obs := kernelObs edgeView\n\ntheorem cm_edge :\n    edgeView 0 = true ∧ edgeView 1 = true ∧ ((0 : Nat) ≠ 1) ∧\n      ZeroRel edgeStage.obs 0 1 ∧ ¬ ActiveObstruction edgeStage 0 1 := by\n  refine ⟨by decide, by decide, by decide, ?_,\n    no_guard_no_obstruction _ (fun _ _ h => h) 0 1⟩\n  show edgeView 0 = edgeView 1\n  decide\n\n/-- **A new hash alone.**  An injective label external to the observer (here\nthe identity) that the observer does not read: distinct hashes, zero\ndifference. -/\ndef hashStage : Stage Nat (Unit × Unit) where\n  live i := i < 2\n  retained i j := i < 2 ∧ j < 2\n  guarded := fun _ _ => False\n  obs := kernelObs (fun _ : Nat => ())\n\ntheorem cm_hash :\n    (∀ i j : Nat, (fun x => x) i = (fun x => x) j → i = j) ∧\n      ((0 : Nat) ≠ 1) ∧\n      ZeroRel hashStage.obs 0 1 ∧ ¬ ActiveObstruction hashStage 0 1 :=\n  ⟨fun _ _ h => h, by decide, rfl,\n   no_guard_no_obstruction _ (fun _ _ h => h) 0 1⟩\n\n/-- **Repetition alone.**  Two occurrence indices presenting one token:\nthe token view collapses them; occurrence multiplicity is invisible to\na presence-grade observer. -/\ndef tokenOf : Nat → Unit := fun _ => ()\n\ndef repetitionStage : Stage Nat (Unit × Unit) where\n  live i := i < 2\n  retained i j := i < 2 ∧ j < 2\n  guarded := fun _ _ => False\n  obs := kernelObs tokenOf\n\ntheorem cm_repetition :\n    tokenOf 0 = tokenOf 1 ∧ ((0 : Nat) ≠ 1) ∧\n      ZeroRel repetitionStage.obs 0 1 ∧\n      ¬ ActiveObstruction repetitionStage 0 1 :=\n  ⟨rfl, by decide, rfl,\n   no_guard_no_obstruction _ (fun _ _ h => h) 0 1⟩\n\nend DiffInterface\n\n```\n\n### `lean4/Derivation/ObsDescent.lean`\n\n```lean\nimport Derivation.DiffInterface\nimport Derivation.Compression\n\n/-!\n# Observer descent: the quotient-descent layer over the native observer\n\nThe native `DiffInterface.DiffObs` already carries the typed difference\noperation, the zero relation, its equivalence proof, and the quotient\n(`ObsQuotient`) with the soundness half (`obsQuotient_eq_of_zero`).\nThis module completes that layer with the descent theory the quotient\nearns, and nothing more:\n\n1. **Exactness**: the quotient identifies *exactly* the zero-pairs\n   (`obsQuotient_exact`, `obsQuotient_mk_eq_iff`), and every class is\n   the class of a point (`obsQuotient_mk_surjective`) — the projection\n   is epi by quotient induction, which is why every uniqueness\n   statement below is global rather than image-scoped.\n2. **Unary descent**: a view `f : X → Y` factors through the quotient\n   iff it is constant on zero-classes (`ClassConstant`,\n   `descend_exists_iff`), uniquely (`descend_unique`); a zero-pair on\n   which the view disagrees blocks descent\n   (`descend_blocked_of_witness`).\n3. **Binary descent of the difference map itself** (`DeltaConstant`,\n   `deltaDescend_exists_iff`, `deltaDescend_unique`,\n   `deltaDescend_blocked_of_witness`).\n4. **Pairing**: a pair view is compatible exactly componentwise\n   (`classConstant_pair_iff`, `pair_descend_exists_iff`); a\n   compatible view paired with a component that disagrees on a\n   zero-pair descends alone and is blocked jointly\n   (`view_descends_pair_blocked`).\n5. **The mod-setoid layer, collapsed**: descent into a further\n   quotient of the value side reduces to the equality layer at\n   `Quotient.mk S ∘ f` (`classConstant_comp_mk_iff`), with the\n   existence forms (`descendMod_exists_iff`,\n   `deltaDescendMod_exists_iff`), coarsening transport (`coarsenMap`,\n   `descendMod_exists_of_coarsen`), and the product setoid\n   (`pairSetoid`, `pairSetoid_mk_eq_iff`).\n6. **Tag realization**: a tag-augmented view observer is the native\n   `kernelObs` of the view composed with the second projection\n   (`tag_view_zeroRel`) — the tag component adds no observational\n   content, definitionally.\n7. **The integer tail**: the subtraction observer on `Int`\n   (`intDiffObs`) with the one-line arithmetic lemmas that subsume\n   value-difference reasoning, and the record that difference values\n   carry orientation while the zero relation cannot\n   (`value_orientation_survives`).\n8. **The all-zero countermodel** (`collapseAllObs`): a two-point\n   observer whose declared zero relation identifies everything while\n   its difference map still separates — the difference map is not\n   class-constant, so neither it nor the identity view descends\n   (`collapseAllObs_not_deltaConstant`,\n   `collapseAllObs_no_delta_descend`,\n   `collapseAllObs_id_not_classConstant`,\n   `collapseAllObs_no_view_descend`).  `Bool` is minimal — METATHEORY,\n   not a Lean theorem: on a subsingleton every map is class-constant\n   (`Subsingleton.elim`), so no descent obstruction can live there.\n9. **The factorization dictionary**: global quotient descent for a\n   kernel observer is exactly the native list-scoped factorization\n   quantified over *every* represented domain\n   (`classConstant_iff_fiberConstant_all`,\n   `descend_iff_factorsOn_all`); at any one fixed domain the native\n   notion is strictly weaker (`fiberConstant_fixed_D_not_classConstant`);\n   the question-family form of the pairing law is signature splitting\n   over list append (`sigEq_append_iff`).\n\nMetatheory used (declared): types, functions, propositional logic,\nthe quotient machinery of the metalanguage (`Quotient.lift`,\n`Quotient.lift₂`, `Quotient.sound`, `Quotient.exact`), function\nextensionality, and linear integer arithmetic (`omega`).  No choice,\nno excluded middle.\n-/\n\nnamespace ObsDescent\n\nopen DiffInterface\n\nvariable {X R Y Z : Type}\n\n/-! ## Exactness of the observer quotient -/\n\n/-- The quotient identifies only zero-pairs: the exactness half,\nconverse to the sealed `obsQuotient_eq_of_zero`. -/\ntheorem obsQuotient_exact (O : DiffObs X R) {x y : X}\n    (h : ObsQuotient.mk O x = ObsQuotient.mk O y) : ZeroRel O x y :=\n  Quotient.exact h\n\n/-- Classes are equal exactly on zero-pairs. -/\ntheorem obsQuotient_mk_eq_iff (O : DiffObs X R) (x y : X) :\n    ObsQuotient.mk O x = ObsQuotient.mk O y ↔ ZeroRel O x y :=\n  ⟨obsQuotient_exact O, obsQuotient_eq_of_zero O⟩\n\n/-- Every class is the class of a point: the projection is epi, by\nquotient induction.  This is the exact reason descent uniqueness in\nthis module is global where image-scoped presentation uniqueness is\nnot. -/\ntheorem obsQuotient_mk_surjective (O : DiffObs X R)\n    (q : ObsQuotient O) : ∃ x, ObsQuotient.mk O x = q :=\n  Quotient.inductionOn q fun x => ⟨x, rfl⟩\n\n/-! ## Unary descent -/\n\n/-- Compatibility of a view with the observer: constant on\nzero-classes. -/\ndef ClassConstant (O : DiffObs X R) (f : X → Y) : Prop :=\n  ∀ x y, ZeroRel O x y → f x = f y\n\n/-- The descended view on the quotient. -/\ndef descend (O : DiffObs X R) (f : X → Y)\n    (hf : ClassConstant O f) : ObsQuotient O → Y :=\n  Quotient.lift f hf\n\n/-- The descended view computes on classes. -/\ntheorem descend_mk (O : DiffObs X R) (f : X → Y)\n    (hf : ClassConstant O f) (x : X) :\n    descend O f hf (ObsQuotient.mk O x) = f x := rfl\n\n/-- **Existence iff compatibility**: a view factors through the\nquotient exactly when it is constant on zero-classes. -/\ntheorem descend_exists_iff (O : DiffObs X R) (f : X → Y) :\n    (∃ F : ObsQuotient O → Y, ∀ x, F (ObsQuotient.mk O x) = f x) ↔\n      ClassConstant O f := by\n  constructor\n  · intro h x y hxy\n    obtain ⟨F, hF⟩ := h\n    calc f x = F (ObsQuotient.mk O x) := (hF x).symm\n      _ = F (ObsQuotient.mk O y) := by\n            rw [obsQuotient_eq_of_zero O hxy]\n      _ = f y := hF y\n  · intro hf\n    exact ⟨descend O f hf, fun _ => rfl⟩\n\n/-- **Global uniqueness**: two factorizations agreeing on classes are\nequal on the whole quotient, because the projection is epi. -/\ntheorem descend_unique (O : DiffObs X R) (f : X → Y)\n    (F G : ObsQuotient O → Y)\n    (hF : ∀ x, F (ObsQuotient.mk O x) = f x)\n    (hG : ∀ x, G (ObsQuotient.mk O x) = f x) : F = G :=\n  funext fun q =>\n    Quotient.inductionOn q fun x => (hF x).trans (hG x).symm\n\n/-- A zero-pair on which the view disagrees blocks descent. -/\ntheorem descend_blocked_of_witness (O : DiffObs X R) (f : X → Y)\n    {x y : X} (hxy : ZeroRel O x y) (hne : f x ≠ f y) :\n    ¬ ∃ F : ObsQuotient O → Y, ∀ z, F (ObsQuotient.mk O z) = f z :=\n  fun h => hne ((descend_exists_iff O f).mp h x y hxy)\n\n/-! ## Binary descent of the difference map -/\n\n/-- Compatibility of the difference map with its own zero relation:\nconstant on zero-classes in both arguments. -/\ndef DeltaConstant (O : DiffObs X R) : Prop :=\n  ∀ x x' y y', ZeroRel O x x' → ZeroRel O y y' →\n    O.delta x y = O.delta x' y'\n\n/-- The descended difference map on the quotient. -/\ndef deltaDescend (O : DiffObs X R) (h : DeltaConstant O) :\n    ObsQuotient O → ObsQuotient O → R :=\n  Quotient.lift₂ O.delta fun x y x' y' hx hy => h x x' y y' hx hy\n\n/-- The descended difference map computes on classes. -/\ntheorem deltaDescend_mk (O : DiffObs X R) (h : DeltaConstant O)\n    (x y : X) :\n    deltaDescend O h (ObsQuotient.mk O x) (ObsQuotient.mk O y) =\n      O.delta x y := rfl\n\n/-- **Existence iff compatibility, binary form**: the difference map\nfactors through the quotient in both arguments exactly when it is\nconstant on zero-classes in both. -/\ntheorem deltaDescend_exists_iff (O : DiffObs X R) :\n    (∃ F : ObsQuotient O → ObsQuotient O → R,\n        ∀ x y, F (ObsQuotient.mk O x) (ObsQuotient.mk O y) =\n          O.delta x y) ↔\n      DeltaConstant O := by\n  constructor\n  · intro h x x' y y' hx hy\n    obtain ⟨F, hF⟩ := h\n    calc O.delta x y\n        = F (ObsQuotient.mk O x) (ObsQuotient.mk O y) :=\n          (hF x y).symm\n      _ = F (ObsQuotient.mk O x') (ObsQuotient.mk O y') := by\n            rw [obsQuotient_eq_of_zero O hx,\n                obsQuotient_eq_of_zero O hy]\n      _ = O.delta x' y' := hF x' y'\n  · intro h\n    exact ⟨deltaDescend O h, fun _ _ => rfl⟩\n\n/-- Symmetric two-map uniqueness for the descended difference map. -/\ntheorem deltaDescend_unique (O : DiffObs X R)\n    (F G : ObsQuotient O → ObsQuotient O → R)\n    (hF : ∀ x y, F (ObsQuotient.mk O x) (ObsQuotient.mk O y) =\n      O.delta x y)\n    (hG : ∀ x y, G (ObsQuotient.mk O x) (ObsQuotient.mk O y) =\n      O.delta x y) : F = G :=\n  funext fun q₁ => funext fun q₂ =>\n    Quotient.inductionOn₂ q₁ q₂ fun x y =>\n      (hF x y).trans (hG x y).symm\n\n/-- A pair of zero-pairs on which the difference values disagree\nblocks descent of the difference map. -/\ntheorem deltaDescend_blocked_of_witness (O : DiffObs X R)\n    {x x' y y' : X} (hx : ZeroRel O x x') (hy : ZeroRel O y y')\n    (hne : O.delta x y ≠ O.delta x' y') :\n    ¬ ∃ F : ObsQuotient O → ObsQuotient O → R,\n        ∀ x y, F (ObsQuotient.mk O x) (ObsQuotient.mk O y) =\n          O.delta x y :=\n  fun h => hne ((deltaDescend_exists_iff O).mp h x x' y y' hx hy)\n\n/-! ## Pairing and the flagship obstruction -/\n\n/-- A pair view is class-constant exactly when both components\nare. -/\ntheorem classConstant_pair_iff (O : DiffObs X R) (f : X → Y)\n    (g : X → Z) :\n    ClassConstant O (fun x => (f x, g x)) ↔\n      ClassConstant O f ∧ ClassConstant O g := by\n  constructor\n  · intro h\n    exact ⟨fun x y hxy => congrArg Prod.fst (h x y hxy),\n           fun x y hxy => congrArg Prod.snd (h x y hxy)⟩\n  · intro h x y hxy\n    show (f x, g x) = (f y, g y)\n    rw [h.1 x y hxy, h.2 x y hxy]\n\n/-- The pair view descends exactly when both components descend. -/\ntheorem pair_descend_exists_iff (O : DiffObs X R) (f : X → Y)\n    (g : X → Z) :\n    (∃ F : ObsQuotient O → Y × Z,\n        ∀ x, F (ObsQuotient.mk O x) = (f x, g x)) ↔\n      (∃ Fy : ObsQuotient O → Y,\n          ∀ x, Fy (ObsQuotient.mk O x) = f x) ∧\n        (∃ Fz : ObsQuotient O → Z,\n            ∀ x, Fz (ObsQuotient.mk O x) = g x) := by\n  constructor\n  · intro h\n    have hc := (classConstant_pair_iff O f g).mp\n      ((descend_exists_iff O fun x => (f x, g x)).mp h)\n    exact ⟨(descend_exists_iff O f).mpr hc.1,\n           (descend_exists_iff O g).mpr hc.2⟩\n  · intro h\n    exact (descend_exists_iff O fun x => (f x, g x)).mpr\n      ((classConstant_pair_iff O f g).mpr\n        ⟨(descend_exists_iff O f).mp h.1,\n         (descend_exists_iff O g).mp h.2⟩)\n\n/-- **The flagship obstruction, in witness form**: a class-constant\nview descends alone, while pairing it with a component that disagrees\non a zero-pair blocks the joint descent. -/\ntheorem view_descends_pair_blocked (O : DiffObs X R) (f : X → Y)\n    (g : X → Z) (hf : ClassConstant O f) {x y : X}\n    (hxy : ZeroRel O x y) (hg : g x ≠ g y) :\n    (∃ F : ObsQuotient O → Y, ∀ z, F (ObsQuotient.mk O z) = f z) ∧\n      ¬ ∃ F : ObsQuotient O → Y × Z,\n          ∀ z, F (ObsQuotient.mk O z) = (f z, g z) :=\n  ⟨(descend_exists_iff O f).mpr hf,\n   descend_blocked_of_witness O (fun z => (f z, g z)) hxy\n     fun he => hg (congrArg Prod.snd he)⟩\n\n/-! ## The mod-setoid layer, collapsed to the equality layer -/\n\n/-- Transport along a coarsening of setoids on the value side. -/\ndef coarsenMap (S T : Setoid Y)\n    (h : ∀ a b, S.r a b → T.r a b) : Quotient S → Quotient T :=\n  Quotient.lift (fun a => Quotient.mk T a)\n    fun a b hab => Quotient.sound (h a b hab)\n\n/-- The coarsening transport computes on classes. -/\ntheorem coarsenMap_mk (S T : Setoid Y)\n    (h : ∀ a b, S.r a b → T.r a b) (a : Y) :\n    coarsenMap S T h (Quotient.mk S a) = Quotient.mk T a := rfl\n\n/-- **The key reduction**: a view into a value quotient is\nclass-constant exactly when the underlying view is compatible up to\nthe value setoid.  Every mod-setoid descent statement is the\ncorresponding equality-layer statement at `Quotient.mk S ∘ f`,\nthrough this lemma. -/\ntheorem classConstant_comp_mk_iff (O : DiffObs X R) (f : X → Y)\n    (S : Setoid Y) :\n    ClassConstant O (fun x => Quotient.mk S (f x)) ↔\n      ∀ x y, ZeroRel O x y → S.r (f x) (f y) :=\n  ⟨fun h x y hxy => Quotient.exact (h x y hxy),\n   fun h x y hxy => Quotient.sound (h x y hxy)⟩\n\n/-- Existence form of mod-setoid descent for views. -/\ntheorem descendMod_exists_iff (O : DiffObs X R) (f : X → Y)\n    (S : Setoid Y) :\n    (∃ F : ObsQuotient O → Quotient S,\n        ∀ x, F (ObsQuotient.mk O x) = Quotient.mk S (f x)) ↔\n      ∀ x y, ZeroRel O x y → S.r (f x) (f y) :=\n  (descend_exists_iff O fun x => Quotient.mk S (f x)).trans\n    (classConstant_comp_mk_iff O f S)\n\n/-- Existence form of mod-setoid descent for the difference map. -/\ntheorem deltaDescendMod_exists_iff (O : DiffObs X R) (S : Setoid R) :\n    (∃ F : ObsQuotient O → ObsQuotient O → Quotient S,\n        ∀ x y, F (ObsQuotient.mk O x) (ObsQuotient.mk O y) =\n          Quotient.mk S (O.delta x y)) ↔\n      ∀ x x' y y', ZeroRel O x x' → ZeroRel O y y' →\n        S.r (O.delta x y) (O.delta x' y') := by\n  constructor\n  · intro h x x' y y' hx hy\n    obtain ⟨F, hF⟩ := h\n    have he : Quotient.mk S (O.delta x y) =\n        Quotient.mk S (O.delta x' y') := by\n      calc Quotient.mk S (O.delta x y)\n          = F (ObsQuotient.mk O x) (ObsQuotient.mk O y) :=\n            (hF x y).symm\n        _ = F (ObsQuotient.mk O x') (ObsQuotient.mk O y') := by\n              rw [obsQuotient_eq_of_zero O hx,\n                  obsQuotient_eq_of_zero O hy]\n        _ = Quotient.mk S (O.delta x' y') := hF x' y'\n    exact Quotient.exact he\n  · intro h\n    exact ⟨Quotient.lift₂ (fun x y => Quotient.mk S (O.delta x y))\n        (fun x y x' y' hx hy => Quotient.sound (h x x' y y' hx hy)),\n      fun _ _ => rfl⟩\n\n/-- The product setoid on a pair of value types. -/\ndef pairSetoid (S : Setoid Y) (T : Setoid Z) : Setoid (Y × Z) where\n  r p q := S.r p.1 q.1 ∧ T.r p.2 q.2\n  iseqv :=\n    { refl := fun p => ⟨S.iseqv.refl p.1, T.iseqv.refl p.2⟩\n      symm := fun h => ⟨S.iseqv.symm h.1, T.iseqv.symm h.2⟩\n      trans := fun h1 h2 =>\n        ⟨S.iseqv.trans h1.1 h2.1, T.iseqv.trans h1.2 h2.2⟩ }\n\n/-- Product-setoid classes are equal exactly componentwise. -/\ntheorem pairSetoid_mk_eq_iff (S : Setoid Y) (T : Setoid Z)\n    (p q : Y × Z) :\n    Quotient.mk (pairSetoid S T) p = Quotient.mk (pairSetoid S T) q ↔\n      S.r p.1 q.1 ∧ T.r p.2 q.2 :=\n  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩\n\n/-- Mod-setoid descent transports along value-side coarsening. -/\ntheorem descendMod_exists_of_coarsen (O : DiffObs X R) (f : X → Y)\n    (S T : Setoid Y) (h : ∀ a b, S.r a b → T.r a b) :\n    (∃ F : ObsQuotient O → Quotient S,\n        ∀ x, F (ObsQuotient.mk O x) = Quotient.mk S (f x)) →\n      ∃ F : ObsQuotient O → Quotient T,\n        ∀ x, F (ObsQuotient.mk O x) = Quotient.mk T (f x) :=\n  fun ⟨F, hF⟩ =>\n    ⟨fun q => coarsenMap S T h (F q),\n     fun x => (congrArg (coarsenMap S T h) (hF x)).trans\n       (coarsenMap_mk S T h (f x))⟩\n\n/-! ## Tag-augmented views are kernel observers -/\n\n/-- A tag-augmented view observer is the native `kernelObs` of the\nview composed with the second projection: the tag component adds no\nobservational content, definitionally. -/\ntheorem tag_view_zeroRel {K X G : Type} (φ : X → G) (s t : K × X) :\n    ZeroRel (kernelObs fun p : K × X => φ p.2) s t ↔\n      φ s.2 = φ t.2 := Iff.rfl\n\n/-! ## The integer subtraction observer and its tail -/\n\n/-- The subtraction observer on the integers: difference is\nsubtraction, zero is the literal zero, and the three law fields are\nproved (not admitted) by linear arithmetic. -/\ndef intDiffObs : DiffObs Int Int where\n  delta a b := a - b\n  Zero v := v = 0\n  zero_refl x := by show x - x = 0; omega\n  zero_symm := fun {x y} h => by\n    have h' : x - y = 0 := h\n    show y - x = 0\n    omega\n  zero_trans := fun {x y z} h1 h2 => by\n    have h1' : x - y = 0 := h1\n    have h2' : y - z = 0 := h2\n    show x - z = 0\n    omega\n\n/-- Its zero relation is equality. -/\ntheorem intDiffObs_zeroRel (a b : Int) :\n    ZeroRel intDiffObs a b ↔ a = b := by\n  show a - b = 0 ↔ a = b\n  constructor\n  · intro h\n    omega\n  · intro h\n    omega\n\n/-- Nonzero subtraction is exactly value inequality: the one-line\nsubsumption lemma for inequality tails on the integers. -/\ntheorem int_sub_ne_zero_iff (a b : Int) : a - b ≠ 0 ↔ a ≠ b := by\n  constructor\n  · intro h he\n    omega\n  · intro h he\n    omega\n\n/-- Strict order gives nonzero subtraction. -/\ntheorem int_sub_ne_zero_of_gt (a b : Int) (h : b < a) : a - b ≠ 0 := by\n  omega\n\n/-- Shift cancellation: a common summand drops out of the\ndifference. -/\ntheorem int_shift_cancel (a c b : Int) :\n    (a + c + 2 * b) - (a + c) = 2 * b := by\n  omega\n\n/-- Doubling detects zero on the integers. -/\ntheorem int_two_mul_eq_zero_iff (b : Int) : 2 * b = 0 ↔ b = 0 := by\n  constructor\n  · intro h\n    omega\n  · intro h\n    omega\n\n/-- Additive cancellation of a declared shift. -/\ntheorem int_add_sub_cancel (s d : Int) : (s + d) - s = d := by\n  omega\n\n/-- Difference values carry orientation; the zero relation cannot:\nthe two ordered difference values at a distinct pair differ, while\nthe zero relation holds of neither order and so agrees on both. -/\ntheorem value_orientation_survives :\n    intDiffObs.delta 0 1 ≠ intDiffObs.delta 1 0 ∧\n      (ZeroRel intDiffObs 0 1 ↔ ZeroRel intDiffObs 1 0) := by\n  constructor\n  · show (0 : Int) - 1 ≠ 1 - 0\n    omega\n  · show ((0 : Int) - 1 = 0) ↔ ((1 : Int) - 0 = 0)\n    constructor\n    · intro h\n      omega\n    · intro h\n      omega\n\n/-! ## The all-zero countermodel -/\n\n/-- The all-zero observer on `Bool`: the difference map is the first\nprojection — it still separates the two points — while the declared\nzero predicate accepts every value.  This is the observer incarnation\nof the native quotient barrier: total collapse with surviving\nvalue-level difference. -/\ndef collapseAllObs : DiffObs Bool Bool where\n  delta x _ := x\n  Zero _ := True\n  zero_refl _ := trivial\n  zero_symm _ := trivial\n  zero_trans _ _ := trivial\n\n/-- Every pair is a zero-pair: the quotient has a single class. -/\ntheorem collapseAllObs_all_zero :\n    ∀ a b : Bool, ZeroRel collapseAllObs a b :=\n  fun _ _ => trivial\n\n/-- The difference map is not constant on zero-classes: the declared\nzero relation destroys the compatibility of its own difference\nmap. -/\ntheorem collapseAllObs_not_deltaConstant :\n    ¬ DeltaConstant collapseAllObs :=\n  fun h => Bool.noConfusion (h true false true false trivial trivial)\n\n/-- Hence the difference map does not descend to the quotient: the\nvalue-level structure survives no total collapse. -/\ntheorem collapseAllObs_no_delta_descend :\n    ¬ ∃ F : ObsQuotient collapseAllObs →\n        ObsQuotient collapseAllObs → Bool,\n        ∀ x y, F (ObsQuotient.mk collapseAllObs x)\n          (ObsQuotient.mk collapseAllObs y) =\n            collapseAllObs.delta x y :=\n  fun h => collapseAllObs_not_deltaConstant\n    ((deltaDescend_exists_iff collapseAllObs).mp h)\n\n/-- The identity view is not class-constant over the total\ncollapse. -/\ntheorem collapseAllObs_id_not_classConstant :\n    ¬ ClassConstant collapseAllObs (fun x => x) :=\n  fun h => Bool.noConfusion (h true false trivial)\n\n/-- Hence no factorization of the identity view exists: nothing on\nthe one-class quotient recovers the two points.  The carrier is\nminimal — on a subsingleton carrier every view is class-constant. -/\ntheorem collapseAllObs_no_view_descend :\n    ¬ ∃ F : ObsQuotient collapseAllObs → Bool,\n        ∀ x, F (ObsQuotient.mk collapseAllObs x) = x :=\n  fun h => collapseAllObs_id_not_classConstant\n    ((descend_exists_iff collapseAllObs fun x => x).mp h)\n\n/-! ## The factorization dictionary with target-relative compression\n\nThe native `Compression` layer factors questions through\npresentations on a *represented* finite domain `D : List Nat`; the\nquotient-descent layer above factors views through the observer\nquotient *globally*.  The dictionary: for a kernel observer, global\ndescent is exactly factorization over every represented domain — the\nsame third notion, priced once by `Quot.sound` gluing and once by\nrepresentedness with first-match selection. -/\n\n/-- Class-constancy for a kernel observer is fiber-constancy over\nevery represented domain. -/\ntheorem classConstant_iff_fiberConstant_all (p q : Nat → Nat) :\n    ClassConstant (kernelObs p) q ↔\n      ∀ D : List Nat, Compression.FiberConstant D p q := by\n  constructor\n  · intro h D x _ x' _ hp\n    exact h x x' hp\n  · intro h x y hp\n    exact h [x, y] x List.mem_cons_self y\n      (List.mem_cons_of_mem x List.mem_cons_self) hp\n\n/-- **The dictionary headline**: a view descends to the observer\nquotient of a kernel observer exactly when it factors through the\npresentation on every represented domain. -/\ntheorem descend_iff_factorsOn_all (p q : Nat → Nat) :\n    (∃ F : ObsQuotient (kernelObs p) → Nat,\n        ∀ x, F (ObsQuotient.mk (kernelObs p) x) = q x) ↔\n      ∀ D : List Nat, Compression.FactorsOn D p q :=\n  (descend_exists_iff (kernelObs p) q).trans\n    ((classConstant_iff_fiberConstant_all p q).trans\n      ⟨fun h D => (Compression.factors_iff_fiberConstant D p q).mpr\n          (h D),\n       fun h D => (Compression.factors_iff_fiberConstant D p q).mp\n          (h D)⟩)\n\n/-- At a fixed represented domain the native notion is strictly\nweaker: over the empty domain every question is vacuously\nfiber-constant, while the identity view over the constant\npresentation is not class-constant.  The `∀ D` quantifier in the\ndictionary is not removable. -/\ntheorem fiberConstant_fixed_D_not_classConstant :\n    Compression.FiberConstant [] (fun _ => 0) (fun x => x) ∧\n      ¬ ClassConstant (kernelObs fun _ : Nat => 0) (fun x => x) :=\n  ⟨fun _ hx => (nomatch hx),\n   fun h => absurd (h 0 1 rfl) (by decide)⟩\n\n/-- The question-family form of the pairing law: signature equality\nover an appended family splits componentwise, exactly as pair descent\nsplits into component descents. -/\ntheorem sigEq_append_iff (Q₁ Q₂ : List (Nat → Nat)) (x x' : Nat) :\n    Compression.SigEq (Q₁ ++ Q₂) x x' ↔\n      Compression.SigEq Q₁ x x' ∧ Compression.SigEq Q₂ x x' :=\n  ⟨fun h => ⟨fun s hs => h s (List.mem_append.mpr (Or.inl hs)),\n     fun s hs => h s (List.mem_append.mpr (Or.inr hs))⟩,\n   fun h s hs => (List.mem_append.mp hs).elim (h.1 s) (h.2 s)⟩\n\nend ObsDescent\n\n```\n\n### Additional definitions from `lean4/Derivation/Compression.lean` (lines 1-215, needed for `ObsDescent` dictionary theorems)\n\n```lean\nimport Derivation.PrimitiveCore\n\n/-!\n# Target-relative presentation compression\n\nA represented finite domain `D : List Nat` (membership is the domain),\na declared question family `Q : List (Nat → Nat)` (the family is\nrepresented data — a list, not a view from nowhere), and presentations\n`p : Nat → Nat`.\n\nResults, each scoped exactly:\n\n* **A — factorization.**  A question factors through a presentation on\n  `D` iff the presentation's fibers over `D` are question-constant\n  (`factors_iff_fiberConstant`).  The factoring map is unique on the\n  image of `D` (`factor_unique_on_image`) and provably not unique off\n  it (`factor_not_unique_off_image`).\n* **B — the signature quotient.**  `pQ D Q` sends each point to the\n  first element of `D` carrying the same `Q`-signature.  Its fibers\n  over `D` are exactly the signature classes (`pQ_exact`); it is\n  `Q`-adequate (`pQ_adequate`); it factors through every `Q`-adequate\n  presentation (`pQ_coarsest`), uniquely on that presentation's image\n  over `D` (`pQ_unique_on_image`).  Nothing is claimed off-image or\n  for undeclared question families.\n* **C — descent failure.**  If a presentation merges two points that\n  some declared question separates, a witnessing question is\n  constructed (list recursion, no choice principle):\n  `descent_witness`.\n* **D — enlargement.**  Enlarging the family only refines agreement\n  (`enlarge_refines`); a class splits exactly when the enlarged family\n  carries a new separator across an old agreement\n  (`splits_iff_new_separator`).\n* **E — no absolute adequacy.**  A presentation is adequate for\n  *every* family iff it is injective on `D`\n  (`absolute_adequacy_iff_injective`): absolute adequacy is exactly\n  no-compression.  Every genuine compression is adequate only\n  *relative to* a declared, represented question family — the family,\n  its source, and its revisions are represented data, never a view\n  from nowhere.\n* **F — repetition and digests add no questions.**  Duplicating the\n  family (`dup_no_refine`) or appending a digest of existing answers\n  (`postcompose_no_refine`) separates nothing new; a genuine split\n  requires a question that is not signature-determined\n  (`refine_requires_separator`).  Replay is evidential only when it\n  carries a new represented separator.\n* **Countermodels.**  Refinement is not unique\n  (`refinement_not_unique`) and equal-cost refinements tie\n  (`refinement_tie`): both recorded on `D = [0,1,2]`.\n* **Bound.**  The class count never exceeds `D.length`\n  (`refine_bounded`); a strict split strictly increases it\n  (`strict_split_increases`); hence any chain of strictly-refining\n  families over a nonempty `D` has length at most `D.length`\n  (`chain_bounded`, `strict_steps_lt`).\n\nMetatheory used (declared): types, functions, lists, propositional\nlogic, structural recursion, and the decidability apparatus of the\nmetalanguage (`Decidable`, `decide`).  No choice principles.\n-/\n\nnamespace Compression\n\n/-! ## Signatures and agreement -/\n\n/-- The answer signature of `x` under the declared family `Q`: the\nlist of answers, in family order.  The family is represented data. -/\ndef sigList (Q : List (Nat → Nat)) (x : Nat) : List Nat :=\n  Q.map (fun q => q x)\n\n/-- Agreement of `x` and `x'` on every question of the declared\nfamily. -/\ndef SigEq (Q : List (Nat → Nat)) (x x' : Nat) : Prop :=\n  ∀ q, q ∈ Q → q x = q x'\n\n/-- Family agreement is exactly signature equality. -/\ntheorem sigEq_iff_sigList (Q : List (Nat → Nat)) (x x' : Nat) :\n    SigEq Q x x' ↔ sigList Q x = sigList Q x' := by\n  induction Q with\n  | nil => exact ⟨fun _ => rfl, fun _ q hq => by cases hq⟩\n  | cons q T ih =>\n    constructor\n    · intro h\n      show q x :: sigList T x = q x' :: sigList T x'\n      rw [h q List.mem_cons_self,\n        ih.mp (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]\n    · intro h q' hq'\n      have hh : q x :: sigList T x = q x' :: sigList T x' := h\n      injection hh with h1 h2\n      cases hq' with\n      | head => exact h1\n      | tail _ hm => exact ih.mpr h2 q' hm\n\n/-- `p` is adequate for the declared family on `D`: points merged by\n`p` agree on every declared question.  Adequacy is target-relative by\nconstruction. -/\ndef Adequate (D : List Nat) (Q : List (Nat → Nat))\n    (p : Nat → Nat) : Prop :=\n  ∀ x, x ∈ D → ∀ x', x' ∈ D → p x = p x' → SigEq Q x x'\n\n/-- The fibers of `p` over `D` are `q`-constant. -/\ndef FiberConstant (D : List Nat) (p q : Nat → Nat) : Prop :=\n  ∀ x, x ∈ D → ∀ x', x' ∈ D → p x = p x' → q x = q x'\n\n/-- `q` factors through `p` on `D`. -/\ndef FactorsOn (D : List Nat) (p q : Nat → Nat) : Prop :=\n  ∃ g : Nat → Nat, ∀ x, x ∈ D → g (p x) = q x\n\n/-! ## First-match selection (replaces any library search) -/\n\n/-- First element of `D` satisfying the boolean test, if any. -/\ndef pick (D : List Nat) (P : Nat → Bool) : Option Nat :=\n  match D with\n  | [] => none\n  | a :: t => if P a then some a else pick t P\n\ntheorem pick_cons (a : Nat) (t : List Nat) (P : Nat → Bool) :\n    pick (a :: t) P = if P a then some a else pick t P := rfl\n\ntheorem pick_mem (D : List Nat) (P : Nat → Bool) :\n    ∀ r, pick D P = some r → r ∈ D := by\n  induction D with\n  | nil =>\n    intro r h\n    have h' : (none : Option Nat) = some r := h\n    cases h'\n  | cons a t ih =>\n    intro r h\n    rw [pick_cons] at h\n    split at h\n    · injection h with h1\n      subst h1\n      exact List.mem_cons_self\n    · exact List.mem_cons_of_mem _ (ih r h)\n\ntheorem pick_holds (D : List Nat) (P : Nat → Bool) :\n    ∀ r, pick D P = some r → P r = true := by\n  induction D with\n  | nil =>\n    intro r h\n    have h' : (none : Option Nat) = some r := h\n    cases h'\n  | cons a t ih =>\n    intro r h\n    rw [pick_cons] at h\n    split at h\n    · rename_i hp\n      injection h with h1\n      subst h1\n      exact hp\n    · exact ih r h\n\ntheorem pick_some_of_mem (D : List Nat) (P : Nat → Bool) :\n    ∀ x, x ∈ D → P x = true → ∃ r, pick D P = some r := by\n  induction D with\n  | nil => intro x hx; cases hx\n  | cons a t ih =>\n    intro x hx hP\n    rw [pick_cons]\n    split\n    · exact ⟨a, rfl⟩\n    · rename_i hpa\n      cases hx with\n      | head => exact absurd hP hpa\n      | tail _ hm => exact ih x hm hP\n\n/-! ## A — factorization -/\n\n/-- A question factors through a presentation on `D` exactly when the\npresentation's fibers over `D` are question-constant.  The factoring\nmap is built by first-match selection over the represented `D`; no\nchoice principle. -/\ntheorem factors_iff_fiberConstant (D : List Nat) (p q : Nat → Nat) :\n    FactorsOn D p q ↔ FiberConstant D p q := by\n  constructor\n  · intro hf x hx x' hx' hp\n    obtain ⟨g, hg⟩ := hf\n    rw [← hg x hx, ← hg x' hx', hp]\n  · intro hfc\n    refine ⟨fun y => q ((pick D (fun z => decide (p z = y))).getD 0),\n      ?_⟩\n    intro x hx\n    obtain ⟨r, hr⟩ :=\n      pick_some_of_mem D (fun z => decide (p z = p x)) x hx\n        (decide_eq_true rfl)\n    have hrD := pick_mem D (fun z => decide (p z = p x)) r hr\n    have hpr : p r = p x :=\n      of_decide_eq_true (pick_holds D _ r hr)\n    show q ((pick D (fun z => decide (p z = p x))).getD 0) = q x\n    rw [hr]\n    exact hfc r hrD x hx hpr\n\n/-- On the image of `D`, any two factoring maps agree. -/\ntheorem factor_unique_on_image (D : List Nat) (p q g g' : Nat → Nat)\n    (h : ∀ x, x ∈ D → g (p x) = q x)\n    (h' : ∀ x, x ∈ D → g' (p x) = q x) :\n    ∀ x, x ∈ D → g (p x) = g' (p x) :=\n  fun x hx => (h x hx).trans (h' x hx).symm\n\n/-- Off the image of `D`, factoring maps are not unique: a concrete\nwitness. -/\ntheorem factor_not_unique_off_image :\n    ∃ (D : List Nat) (p q g g' : Nat → Nat),\n      (∀ x, x ∈ D → g (p x) = q x) ∧\n      (∀ x, x ∈ D → g' (p x) = q x) ∧ g ≠ g' := by\n  refine ⟨[0], id, id, id, fun n => if n = 5 then 6 else n,\n    fun x _ => rfl, ?_, ?_⟩\n  · intro x hx\n    cases hx with\n    | head => decide\n    | tail _ hm => cases hm\n  · intro h\n    exact absurd (congrFun h 5) (by decide)\n\n/-! ## B — the signature quotient -/\n\n/-- The signature quotient presentation: each point goes to the first\n```\n",
    "response_schema": null
  },
  "response": {
    "status": "completed",
    "markdown": "Write \\(Q_O=X/{\\sim_O}\\) and \\(\\pi_O(x)=[x]_O\\). `DiffInterface.zeroRel_equivalence` packages the three `DiffObs` law fields into the equivalence used by `obsSetoid`. In `ObsDescent`, `obsQuotient_mk_eq_iff` gives \\([x]_O=[y]_O\\iff x\\sim_O y\\), and `obsQuotient_mk_surjective` says every class has a representative. Thus a rule on representatives, if well-defined, determines a unique function on the whole quotient.\n\n**1. A question descends exactly when its answer is independent of the representative.**\n\\[\n\\bigl(\\exists!\\,\\bar q:Q_O\\to A,\\quad \\bar q\\circ\\pi_O=q\\bigr)\n\\iff\n\\forall x,y,\\quad x\\sim_O y\\ \\Longrightarrow\\ q(x)=q(y).\n\\]\nThe rule is \\(\\bar q([x]_O)=q(x)\\). This is `ObsDescent.ClassConstant`, `descend_exists_iff`, `descend_mk`, and `descend_unique`. The scope matters: for natural-number kernel presentations, `descend_iff_factorsOn_all` relates global descent to `Compression.FactorsOn` on **every** represented list, not just one test domain.\n\n**2. A transition descends exactly when its output *class* is independent of the representative.**\n\\[\n\\bigl(\\exists!\\,\\bar T:Q_O\\to Q_O,\\quad \\bar T\\circ\\pi_O=\\pi_O\\circ T\\bigr)\n\\iff\n\\forall x,y,\\quad x\\sim_O y\\ \\Longrightarrow\\ Tx\\sim_O Ty.\n\\]\nApply (1) to \\(\\pi_O\\circ T\\), not to the \\(X\\)-valued function \\(T\\): the forced rule is \\(\\bar T([x]_O)=[Tx]_O\\), which does not require \\(Tx=Ty\\). The existence criterion is already `ObsDescent.descendMod_exists_iff` at `T` and `obsSetoid O`. For an update **from \\(Q_O\\) to \\(Q_{O'}\\)**, the same theorem gives the test \\(x\\sim_O y\\Rightarrow Tx\\sim_{O'}Ty\\).\n\nFor specified families, check (1) per question and (2) per transition. Then \\(q\\circ T=\\bar q\\circ\\bar T\\circ\\pi_O\\), and the lifts compose for successive updates. To predict *only* the next answers, test each \\(q\\circ T\\) by (1). This tests the whole next class if joint question agreement characterizes \\(\\sim_O\\); mere question adequacy does not say that.\n\n**3. Refinement induces a comparison in the fine-to-coarse direction.** `DiffInterface.Refines O' O` requires the same \\(X,R\\) and means \\(\\sim_{O'}\\subseteq\\sim_O\\), not necessarily strictly. `refines_preserves_distinctions` deduces \\(\\neg(x\\sim_O y)\\Rightarrow\\neg(x\\sim_{O'}y)\\); the positive inclusion is the definition, not an inference from double negation.\n\nApplying the mixed-observer test to the identity gives\n\\[\n\\sim_{O'}\\subseteq\\sim_O\n\\iff\n\\exists!\\,p:Q_{O'}\\to Q_O,\\quad p\\circ\\pi_{O'}=\\pi_O.\n\\]\n`ObsDescent.coarsenMap` and `coarsenMap_mk` implement \\(p([x]_{O'})=[x]_O\\) on the two observer setoids. It is onto because \\(\\pi_O\\) is onto. Every old descended answer remains available as \\(\\bar q\\circ p\\). If \\(T\\) descends at both observers, \\(p\\circ\\bar T'=\\bar T\\circ p\\) by evaluation on representatives.\n\nThe reverse rule \\([x]_O\\mapsto[x]_{O'}\\) exists **iff** \\(\\sim_O\\subseteq\\sim_{O'}\\). Under refinement this means equality of the zero relations, and the two rules are then inverse on every class. A witnessed split instead gives two distinct fine classes with the same \\(p\\)-image. Choosing one fine class per coarse class would give a section, not a two-sided inverse.\n\n**What the stage structures supply.** `DiffInterface.StageMaps` takes declared maps with preservation proofs. `live_pres` and `zero_pres` suffice on the live subtype; `zero_pres` does not cover arbitrary inputs of \\(X\\). `ClosureStep` supplies a refined observer and discharges its off-diagonal active demands; `closure_preserves_old_distinctions` uses its `refines` field. `MapSaturated` closes the *demands* under exchange and declared maps, not the refined zero relation. The transition and inversion tests above are corollaries of existing quotient lemmas. A theorem that particular maps still act after closure must establish preservation for the **new** relation, globally if the full quotient is intended.\n\n**One finite example.** Take two hearts, a diamond, and a spade. For the kernel views color and suit, attained labels name the classes (`DiffInterface.kernel_zeroRel`).\n\n```python\ncolor = {\"H1\": \"red\", \"H2\": \"red\", \"D\": \"red\", \"S\": \"black\"}\nsuit  = {\"H1\": \"H\",   \"H2\": \"H\",   \"D\": \"D\",   \"S\": \"S\"}\n\ndef factor(view, values):\n    \"\"\"Return the map on class labels, or None for conflicting answers.\"\"\"\n    g = {}\n    for x, label in view.items():\n        if label in g and g[label] != values[x]:\n            return None\n        g[label] = values[x]\n    return g\n\ndef step(view, changes):\n    # Unlisted cards stay put.\n    return factor(view, {x: view[changes.get(x, x)] for x in view})\n\nred = {x: color[x] == \"red\" for x in color}\nassert factor(color, red) == {\"red\": True, \"black\": False}\nassert factor(suit, color) == {\"H\": \"red\", \"D\": \"red\", \"S\": \"black\"}\nassert factor(color, suit) is None\n\nT = {\"D\": \"S\", \"S\": \"D\"}\nU = {\"H2\": \"D\", \"D\": \"H2\"}\nassert step(color, T) is None and step(suit, T) is not None\nassert step(color, U) is not None and step(suit, U) is None\n```\n\n**In card terms:** “Red” answers the color question. But when the diamond trades places with the spade, a red heart stays red and the red diamond goes to black. There is no single next color for “red.” A suit label tells you the color; a color label cannot tell you which red suit you had.\n\n**Our cosmological question:** If two boundary states agree on the retained relations but differ by a discarded rescaling, does a proposed continuation give them identical answers to every specified later relational question?"
  },
  "receipt": {
    "provider": "openai",
    "response_id": "resp_0a7c33072249edb7006b0a22d8691087d2a906e03cf9f03629",
    "model": "gpt-6.2-astra",
    "requested_model": "gpt-6.2-astra",
    "reasoning_effort": "max",
    "max_output_tokens": 64000,
    "elapsed_seconds": 507.428,
    "elapsed_ms": 507427.79,
    "status": "completed",
    "input_tokens": 19719,
    "output_tokens": 26535,
    "total_tokens": 46254,
    "input_tokens_details": {
      "cached_tokens": 0,
      "cache_write_tokens": 19716,
      "cache_write_tokens_details": {
        "ttl_12h_tokens": 0,
        "ttl_30m_tokens": 19716
      }
    },
    "output_tokens_details": {
      "reasoning_tokens": 24984
    },
    "usage": {
      "input_tokens": 19719,
      "input_tokens_details": {
        "cached_tokens": 0,
        "cache_write_tokens": 19716,
        "cache_write_tokens_details": {
          "ttl_12h_tokens": 0,
          "ttl_30m_tokens": 19716
        }
      },
      "output_tokens": 26535,
      "output_tokens_details": {
        "reasoning_tokens": 24984
      },
      "total_tokens": 46254
    }
  },
  "host_verifications": {}
}
````
<!-- PFP_RECORD_JSON_END -->
