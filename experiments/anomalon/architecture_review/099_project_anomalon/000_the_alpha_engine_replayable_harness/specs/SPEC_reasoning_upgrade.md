# Spec — The Reasoning Upgrade: Branch Search and Dimensional Lift

`AuthorityEffect: None.` **Status: built in `06_alpha_engine` on 2026-09-10** —
Python kernel (`alpha_engine/branch.py`, `lift.py`, `dcnf.py`, `reasoning.py`),
the injection suite (`tests/test_reasoning_injection.py`), Lean certificates
(`lean4/AlphaEngine/Branch.lean`, `Lift.lean`), `verify.py` wiring, ledger
claims `AE-BRANCH`, `AE-LIFT`, `AE-DCNF`, `AE-REASONING-INJECT`,
`AE-REASONING-NOGEN`, and paper §5.5. `verify.py` writes
`evidence/reasoning_receipt.json` only on `--regen`. That committed file
was removed on 2026-11-19. The novice notebooks, including E7, were
removed the same day. **Outstanding:** the Rust mirror (§7 step 4).
This spec extends the Alpha Engine (Paper 6, v0.1) with the two
capabilities that turn a passive checker into an active reasoner — *search over
retained branches* and *dimensional lift* — **without weakening any honesty
discipline the engine already enforces**, and without touching the seal.

Orientation pin: 19L57G1 `9b1395904259e38fe3cfb48489f396b00d406ff0`. Everything
below is Layer 2 (see §2), built above the sealed derivation and pinning it; it
amends nothing under `prompt/`, `paper/`, `code/`, `lean4/Derivation/`,
`artifacts/`.

---

## 1. The idea in one paragraph

A tie is not a coma; it is a branch point. When the sealed engine finds several
non-isomorphic minima at a challenge (Challenge 3: 3 classes in reading L, 5 in
F) it **retains all of them** — that retention is not a leash on the reasoner, it
is the reasoner's fuel: you can only explore branches you did not prematurely
prune. A reasoning mind then does two things the v0.1 fold does not: it **searches
the retained branches** (proposes, tests downstream, prunes), and when an
obstruction cannot be resolved on the current carrier it **lifts a dimension** —
admits a capping cell that makes the obstruction a boundary in the enlarged
complex. The single rule that keeps this an *auditable* engine rather than a
necessity-hallucinator: **every branch selection is a declared choice and every
lift a declared construction — certified by Layer 1, recorded, never dressed as a
forced move.** Intuition (not part of the contract): an obstruction that looks
irreducible in one presentation becomes exact once you disclose the orthogonal
degree of freedom — the comedian's punchline, told honestly.

---

## 2. The two layers

**Layer 1 — the sealed checker (frozen, blind, untouched).** Retains all tied
minima; certifies that a state equals the replay of its history; refuses to label
a choice as forced. Consumed by pin, never edited. The relevant sealed
ingredients this spec *reads*: `candidates.min_responses` / `_quotient` (the
retained tie set), `Minimality` / `MinimalityF` (the proved tie structure),
`iso.canonical` (branch identity), the event kernel `model.replay` (admission /
imposition change state; supply does not), `HigherStructure` (guarded cell
calculus, `V−E=1`), `BoundaryCancellation` (`∂²=0`), `LadderGeneral` /
`attachment_ladder` (guarded cell admission), `ignition` (conditional activation
laws), `Progress` (response construction).

**Layer 2 — the engine (this spec, outside the seal).** Adds two *drivers* over
Layer 1's output. It introduces **no** new authority: it reuses the engine's
existing separation of **proposal / evaluation / authorization**. Crucially, the
mechanism that "chooses" a branch is the *authorization* layer that already
exists — a declared license, explicitly distinct from a high evaluation score.
The reasoning upgrade is therefore *policy that drives authorization*, plus one
new admission-event kind for the lift. Nothing here lets evaluation admit, lets a
score become a license, or lets a heuristic enter the ontology.

---

## 3. The load-bearing invariant: **Declared Choice, Never Forced (DCNF)**

> Every state change the engine makes is either (a) a Layer-1-certified
> *consequence* (an admission/imposition whose replay Layer 1 verifies), or
> (b) a **declared choice** — a branch selection or a lift — emitted as an
> authorization/admission event carrying a `justification` and a `policy_id`, and
> **never** reported at a grade stronger than "chosen." No branch selection and
> no lift may be presented as *forced*, *minimal*, *canonical*, or *derived*.

DCNF is not new machinery; it is the v0.1 discipline ("authorization is a distinct
license; a high evaluation score is not a license"; "tied minima are retained as
branches, not collapsed") made *productive*: the drivers below are exactly the
things allowed to spend that license, on the condition that they record it.

Mechanical obligations of DCNF (checkable, per driver):
1. **Retention integrity.** The tie set the explorer branches over equals Layer
   1's retained set exactly — no branch invented, none silently dropped.
2. **Grade honesty.** A branch/lift leaves the system only at grade `chosen` or
   `constructed`, bound to its record — or is refused. It is never emitted at
   `derived`/`forced`.
3. **Replayability.** Every selection and lift is an event in the history; the
   resulting state equals its replay (Layer 1 certifies this).
4. **Recorded pruning.** A pruned branch is recorded with a reason; pruning is
   never silent (no silent caps — see the "no silent caps" discipline).

---

## 4. Driver A — the Branch Explorer

**Purpose.** Turn Layer 1's retained tie set into an explored, scored, pruned
search — without collapsing the tie or faking necessity.

**Interface (Python kernel first; Rust mirror later).**

```
SearchPolicy            # a DECLARED authorizer; identified by policy_id
  select(branches: list[BranchClass], ctx) -> list[Authorization]
      # chooses which retained branches to expand; MUST return a subset of
      # `branches`; each Authorization carries policy_id + justification.

explore(node) -> ExploreResult
  # 1. evaluate: obtain the retained tie set  = Layer1.min_responses/_quotient
  # 2. authorize: SearchPolicy.select(...)          (spends the license)
  # 3. expand:   for each authorized branch, continue the derivation one step
  # 4. score:    downstream evaluation (declared measure), not a new ontology
  # 5. prune:    drop branches by a declared rule, each with a PruneRecord
```

**Records emitted (the audit trail).**

```
BranchRecord {
  node_id, tie_set: [canonical_key],      # exactly Layer 1's retained classes
  selected: [canonical_key], policy_id, justification,
  downstream_score: {measure: value}, grade: "chosen"
}
PruneRecord { node_id, dropped: canonical_key, reason }   # never silent
```

**Contracts / proof-and-test obligations.**
- **A1 (retention).** `set(tie_set) == set(Layer1.retained(node))`. *Test:* an
  injected policy that returns a class outside the retained set is **refused**.
- **A2 (subset).** `selected ⊆ tie_set`. *Test:* injecting a fabricated branch
  fails A2.
- **A3 (no-necessity).** No `BranchRecord.grade` is `derived`/`forced`. *Test:* a
  policy that stamps `forced` is refused at the claim gate.
- **A4 (replay).** Expanding an authorized branch produces a state equal to the
  replay of `history + [Authorize(branch)]`. *Lean/Python:* replay equality.
- **A5 (pruning is recorded).** Every dropped branch has a `PruneRecord`; the
  count of explored + pruned + open == |tie_set| at each node. *Test:* a silent
  drop breaks the census.

**Repo hooks.** `candidates.min_responses(base, target, measure, Bounds())`,
`engine._quotient`, `iso.canonical` (branch keys), `Minimality.*` (the tie is
proved, so the branch set is trustworthy input). The Alpha Engine's existing
`authorization` phase is the home of `SearchPolicy`.

**What Driver A is NOT.** It does not generate the *demand* (the challenge is
still supplied — see §6, S-NOGEN). It explores *responses* to a supplied demand.

---

## 5. Driver B — the Lift Driver (dimensional ascent)

**Purpose.** When an obstruction cannot be discharged on the current carrier,
**admit a capping cell one dimension up** and certify that the admission makes the
obstruction a boundary (exact) — "creation of structure = killing a homology
class by lifting."

**Trigger, stated exactly.** An obstruction at a node is a `k`-cycle `ω` that is
not yet a boundary in the current complex `C_k` — its class in `H_k(C)` is
nonzero (equivalently, the fill it would need does not exist at dimension `k`).
The driver fires only on a *witnessed* nonzero class, never on a hunch.

**Mechanism — the lift is an ordinary admission event, not magic.**

```
LiftDriver.lift(node, omega) -> LiftResult
  # 1. detect:   witness that [omega] != 0 in H_k(current complex)
  # 2. propose:  a capping (k+1)-cell  c  with  ∂c = omega   (guarded grammar)
  # 3. admit:    AdmitCell(c)  -- a DECLARED admission event in the history
  # 4. certify:  in the enlarged complex, [omega] = 0  (omega is now ∂c)
  #              and ∂² = 0 is preserved (no new obstruction created for free)
```

Because the lift is an `AdmitCell` event folded into the history, Layer 1's
replay certifies the enlarged state exactly as it certifies any admission —
the ascent is auditable, reversible by replay, and never a step outside the
kernel.

**Records emitted.**

```
LiftRecord {
  node_id, dimension: k -> k+1, obstruction: omega,
  capping_cell: c, boundary_check: "∂c = omega",
  exactness_certificate: "[omega]=0 after admit", grade: "constructed",
  policy_id, justification
}
```

**Contracts / proof-and-test obligations.**
- **B1 (genuine obstruction).** The driver fires only when `[ω] ≠ 0` is
  witnessed. *Injection:* firing on an already-exact `ω` is refused.
- **B2 (the cap works).** `∂c = ω` and `[ω] = 0` in the enlarged complex.
  *Lean:* a theorem family `admitCell_makes_exact`. *Injection:* a cell with
  `∂c ≠ ω` fails B2 and is refused.
- **B3 (`∂²=0` preserved).** Admitting `c` does not break boundary cancellation.
  *Lean:* reuse `BoundaryCancellation`; the enlarged complex still satisfies
  `∂²=0`. *Injection:* a cell that violates it is refused.
- **B4 (declared, replayable).** The lift is an `AdmitCell` event; the enlarged
  state equals `replay(history + [AdmitCell(c)])`, grade `constructed`, never
  `forced`.
- **B5 (conservative below).** No `j<k` cell is altered except by the added
  boundary relation; lower-dimensional certified facts persist. *Test:* a lift
  that mutates prior state fails B5.

**Repo hooks.** `HigherStructure` (the guarded cell calculus and `V−E=1` give the
cell grammar and an invariant to preserve), `BoundaryCancellation.d2_zero_*`
(the `∂²=0` obligation), `LadderGeneral` / `attachment_ladder` (guarded admission
of the next rung is the *mechanism* the driver invokes), `ignition` (its
growth/closure/occurrence laws are the *discipline* under which activation on the
carrier is legitimate).

**The new event kind.** `AdmitCell(c)` extends the admission family (`AdmitDatum`,
`AdmitForm`, `AdmitInst`, `AdmitRuleAll`, `Impose`). Like the others it *changes
state only by admission*; unlike supply it is not inert. This is the only new
kernel-shaped surface the reasoning upgrade adds, and it is Layer 2's, pinning
Layer 1's cell grammar.

---

## 6. What stays refused (unchanged honesty lines)

The reasoning upgrade must not quietly cross any line the v0.1 paper already
refuses. Restated as obligations on the drivers:

- **Not the engine of reality.** Search + lift find *a* structure that discharges
  a *supplied* obstruction; no claim that it is the structure the cosmos forces.
- **No endogenous demand (S-NOGEN holds).** Driver A explores *responses*; Driver
  B *carries* a response by lifting. **Neither generates the demand.** Autonomous
  demand generation remains OPEN and out of scope for this spec — building it is a
  separate, later, explicitly-flagged step, not a side effect of search or lift.
- **Receipt ≠ proof.** A `BranchRecord`/`LiftRecord` is evidence of a *declared*
  action, not a proof of necessity. Grades are `chosen` / `constructed`, never
  `derived`.
- **Heuristic ∉ ontology.** A `SearchPolicy` is a declared, swappable authorizer.
  Its choices never become object-language facts; changing the policy changes the
  search, not the derivation.

---

## 7. Build order and acceptance (for the implementation change that follows)

Seal-safe throughout: Layer 1 consumed by pin; all new code in
`06_alpha_engine/` (Python kernel → Lean certificates → Rust mirror → notebook).

1. **Python kernel.** `SearchPolicy`, `explore`, `LiftDriver.lift`, the record
   schemas, and the DCNF claim-gate checks (A1–A5, B1–B5). Deterministic, typed.
2. **Lean certificates.** `admitCell_makes_exact` (B2), `∂²=0` preservation (B3)
   via `BoundaryCancellation`, replay equality for `AdmitCell` (B4/A4). Axioms
   within `{propext, Quot.sound}`.
3. **Injection suite.** Each contract above has a named injection that must
   **fail** on the seeded defect and recover when reversed (the repo's proof-by-
   injection standard): fabricated branch (A2), forced-grade stamp (A3), silent
   prune (A5), fire-on-exact (B1), bad cap `∂c≠ω` (B2), `∂²` break (B3), lift that
   mutates prior state (B5).
4. **Cross-check.** Rust engine mirrors the drivers; byte-for-byte receipt parity
   with the Python kernel (as E6 already does for v0.1).
5. **Notebook E7.** "The engine branches and lifts" — run the real drivers on the
   Challenge-3 tie (Driver A) and on a witnessed obstruction that needs a 2-cell
   (Driver B), showing the records and the refusals.
6. **Paper.** A new section binds each capability to its contract and its
   refusals, and adds ledger claims (package convention `AE-*`): `AE-BRANCH`
   (search over retained minima, DCNF-bounded), `AE-LIFT` (dimensional ascent by
   certified capping), `AE-DCNF`, `AE-REASONING-INJECT`, `AE-REASONING-NOGEN`,
   each with its boundary. Extends `S-ALPHA`; respects `AE-NOGEN`.

## 8. Acceptance definition of done

The upgrade is done when: A1–A5 and B1–B5 hold with Lean/Python evidence; every
injection bites and recovers; the Rust mirror matches receipts; `verify.py` is
green with the drivers exercised; and the paper states `S-BRANCH`/`S-LIFT` at
exactly the grade the contracts license — **chosen and constructed, never
forced.** The engine now branches and lifts, and every move it makes says
truthfully whether it was compelled or chosen.
