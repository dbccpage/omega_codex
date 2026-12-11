# The Alpha Engine: A Replayable Harness That Separates Proposal, Evaluation, and Authorization

*Author:* Jeremy H. Carroll
*Date:* 2026-09-10
*Version:* 0.1
*License:* CC BY 4.0

## Abstract

This paper specifies a metatheoretic harness built from the
sealed derivation's own events, observations, candidate grammar, cost
measures, isomorphism quotient, and refusal discipline — and no stronger
than those ingredients license. It does not claim to be the strongest
engine in any unscoped sense. The engine is a fold over a finite event history. Every certified state
equals the replay of that history from genesis. State changes only
through admission and imposition. Supply presents and changes nothing.
Evaluation enumerates, prices, and quotients; it does not admit.
Authorization is a distinct license; a high evaluation score is not a
license. Tied non-isomorphic minima are retained as branches, not
collapsed for convenience. An untrusted proposer, including a large
language model, may occupy only the proposal hole. Claims leave the
system only at a declared grade, bound to named evidence, or they are
refused at exact scope. The paper refuses to certify that this engine is
the engine of reality, that it invents its own demands, that a receipt
is a proof, or that a search heuristic outside the declared grammar is
part of the ontology. Those lines of development stop where the source
repository stops.

## 1. Scope, definitions, and evidence

### 1.1 What this paper is, and what it is not

This is Paper 6 of the Genesis series: the methodology paper. Papers 2–5
of the series are not finished. This paper therefore cites the sealed
source repository and Paper 1 as its evidence base, not a completed
coverage series. It is a specification plus a small independent
supplement. It is not a theorem that every trustworthy agent must use
these types. It is not a product description of any private harness.

The working name *Alpha Engine* is a publication name for a
**metatheoretic harness**. The object language remains the sealed
calculus: a regime, six event kinds, profiles, a declared candidate
space, two declared cost measures, an implemented isomorphism, and a
branch tree that retains ties. Alpha does not add an object-language
primitive. Where a private sketch (notebook 20 of this hub, labelled
there as an Omega fold) writes extra holes or extra events, this paper
either maps them onto existing events or **stops the line** and records
the deviation (Section 6).

A one-sentence thesis, at Representation grade until the supplement's
checks are named:

> An agent harness built from this repository is trustworthy exactly to
> the degree that proposal cannot change state, evaluation cannot
> authorize, authorization cannot hide, every retained branch replays,
> and every claim that cannot meet those tests is refused rather than
> decorated.

That sentence is a design contract. It is not a completeness theorem.

### 1.2 Source and pin

The source repository is [19L57G1](https://github.com/dbccpage/19L57G1),
observed at commit `9b1395904259e38fe3cfb48489f396b00d406ff0` (the same
pin Paper 1 records after merged PR #162). This directory lives in the
Genesis hub, outside the seal. It amends nothing under `prompt/`,
`paper/`, `code/`, `lean4/Derivation/`, or `artifacts/` of that
repository. The Python and Lean in `06_alpha_engine/` are written
independently of `code/derivation/`. Agreement on small finite examples
is evidence of a shared specification, not a proved equivalence, and
not a second implementation of the sealed engine's full candidate
enumerator.

Paper 1 of this hub, *An Auditable Minimal Calculus and Exchange-Hopping
Bridge*, is the public statement of the calculus and of the claim-gate
example that already refuses an `all_reality_derived` request. This
paper reuses that refusal. It does not reopen hosted CI, which the
source repository has permanently disabled.

### 1.3 Evidence categories and guarded words

Four grades, taken from the Genesis program charter and stored on every
claim in `paper_claim_ledger.md`:

| Grade | Burden |
| --- | --- |
| **Representation** | Encode states, operations, and observations without losing provenance. A run is a run. |
| **Derivation** | Establish structure from named prior assumptions. Lean theorems about explicit definitions live here. |
| **Recovery** | Match an independently specified target through a fixed interpretation. Not used for the harness itself. |
| **Prediction** | A result exposed to a prospective failure condition before data are examined. Not claimed here. |

A Python execution receipt, a hash, and a parser success are
Representation. They never, on their own, back a Derivation. The words
*forced*, *minimal*, *canonical*, *equivalent*, *exhaustive*, and
*complete* appear only with a proof or a declared scope. *Idea*,
*search*, and *engine of reality* are not object-language terms.

Source classifications used below: metatheory apparatus; supplied
object-language datum; externally imposed challenge; admitted primitive;
derived definition; proved theorem; deterministic computation;
countermodel; optional realization; conjecture; open obstruction;
refuted claim.

### 1.4 What this paper refuses to certify

The following requests are **refused**, not postponed:

1. That all physical reality runs on this engine, or that the seed
   forces a physical model (Paper 1, `claim_gate_example.py`, request
   `uncheckable_physical_claim`; ledger `S-NOGEN`).
2. That the object language contains an endogenous demand generator
   (source `engine.py` comment; research tree `endogenous_demand`;
   genesis-continuation GC-9 / OB-1).
3. That a bare primitive difference, without the complete intermediate
   regime, is a legal restart of the driver (`research/local_reuse`).
4. That an arbitrary native stage compels a replayable tower
   (`research/primitive_difference_tower`: explicitly no).
5. That evaluation may persistently apply a response or commit an event
   to the declared base (`research/partial_decide`:
   `NO_AUTHORIZED_OR_PERSISTENT_RESPONSE_APPLICATION`,
   `NO_EVENT_COMMITTED_TO_DECLARED_BASE`).
6. That a panel, host oracle, or language model may become a decision
   input to `decide()` (`NO_PANEL_DERIVED_INPUT`).
7. That selecting one tied class is an evaluation step. Selection is
   authorization-adjacent, or it is a declared external policy. The
   sealed engine's default is to retain every class.
8. That visit counts, upper-confidence bounds, stochastic rollouts, or
   any other search heuristic outside the declared finite grammar are
   part of the ontology. The user analogy “used like MCTS” is accepted
   only as **multi-branch retention from a difference**. The heuristic
   apparatus is a stopped line (Section 6.2).

### 1.5 What "finite" means here (added 2026-09-23)

The word *finite* is used in four senses. They are not interchangeable.

| Tag | Meaning | Where it holds in this paper |
| --- | --- | --- |
| **F-carrier** | The object is a finite set or list: finitely many tokens, forms, instances, events or cells. | A regime; a delta; an event history; the GF(2) chain complex of §5.5. |
| **F-run** | A computation terminates because an explicit resource bound is declared: fuel, `max_arity`, round bounds, the isomorphism bound (n ≤ 6, m ≤ 4). | `evaluate`, `explore`, the demonstration run, the fuel budget of §7. |
| **F-states** | The state *type* has finitely many inhabitants. | Not claimed for any type in this paper. The Lean `SubstrateState` (§8) and `CarrierState` (§7) have unbounded `Nat` fields (`clock`, `active`, `fuel`, `l1`, `l2`, `m`, `r1`, `r2`) and unbounded lists (`rules`, `reqs`). `isViableBool` bounds only the data count, the form count and arities, the instance count and, in `VerticalIntegration`, the tape length. |
| **F-check** | A verification enumerates every element of a declared finite space, or `decide` evaluates one concrete instance. | Candidate enumeration inside declared bounds (§2.3, §3.3); `decide`-proved Lean lemmas on concrete data. |

Unqualified *finite* below means F-carrier. *Exhaustive* means F-check inside the declared
bounds, never over an unbounded state type. *Bounded agency* (§7) means F-run on the bounded
fields only; it does not make the state space finite in the F-states sense.

## 2. The process already in the record

Nothing in this section is new mathematics. It restates the sealed
kernel so the harness cannot quietly grow a different object language.

### 2.1 Regime and the six events

A **regime** is a finite admitted state: presentation tokens in
admission order, form arities, instances, uniform rules, and persistent
separation requirements. Internal identity of a datum is its index.
Presentation-token equality is visible to the metatheory; the object
language sees it only if an admitted judgment supplies a distinction.

Six events:

| Event | Effect on state |
| --- | --- |
| `Supply(token)` | None. Presentation only. |
| `AdmitDatum(token)` | Append, or designate an already-admitted token. |
| `AdmitForm(arity)` | Append a form of arity ≥ 1; refuse otherwise. |
| `AdmitInst(form, args)` | Add one instance; refuse if the form or arguments are unavailable. |
| `AdmitRuleAll(form)` | Add the uniform all-tuples rule for a form. |
| `Impose(i, j)` | Add a persistent requirement that data `i < j` be internally separable. |

`step` is deterministic. `replay` is a left fold of `step` from genesis
(the empty regime). Sealed `certify(history, claimed)` is equality of
`replay` with the claimed regime from EMPTY. This package also accepts
`certify(history, claimed, base)` with a non-EMPTY `base`; that extra
predicate is this kernel's, not sealed certify-from-EMPTY. These are the
source functions `code/derivation/model.py` in the sealed repository.
Lean: `supply_no_op` and the corresponding admission lemmas in the sealed
`Derivation` package. This supplement re-derives the supply identity on
its own copy of the types (`lean4/AlphaEngine/Kernel.lean`). Those Lean
theorems are about this package's types; they do not model
`alpha_engine/engine.py` and they are not a proved equivalent of sealed
`Derivation`.

### 2.2 Observation

A **context** is a form together with a slot tuple containing at least
one hole. The **profile** of a datum is the set of contexts whose
plugging is derivable. Two data are **collapsed** when their profiles
are equal and **internally separable**, in the declared sense, when the
profiles differ. Glyph identity, string equality, and index inequality
are not that sense. Challenge 2 of the source is the countermodel:
externally distinct retained tokens remain internally collapsed until a
judgment structure is admitted.

### 2.3 Candidates, prices, and ties

A **delta** is a finite list of items drawn from a **declared** grammar:
new datum, new form, new instance, new uniform rule. Two declared cost
measures:

\[
\mu_1(\delta)=|\delta|,\qquad
\mu_2(\delta)=\bigl(|\delta|,\sum_{\text{new forms}}\mathrm{arity}\bigr)
\]

with lexicographic order on the second. A delta is a **valid response**
to a requirement when the augmented regime satisfies every standing
requirement including the new one. `min_responses` returns every minimum
valid delta inside declared bounds, or reports that none was found.

The first separability requirement on the Challenge-3 bases costs
exactly two items in both admission readings (Paper 1, Proposition 1;
sealed `cost1_insufficient`, `deltaU0_valid` and the F copies). Under
\(\mu_1\) the minimum is not unique: reading L has an infinite
arity-indexed family of pairwise non-isomorphic two-item marks (Paper 1,
Proposition 2). Under \(\mu_2\) with new-form arity sum at most one, the
outcome is isomorphic to the designated unary mark in both readings
(Proposition 3). The engine's job at a tie is to **retain** the classes,
not to pick a favourite.

Isomorphism is the implemented relation that forgets presentation tokens
and preserves arities, instances, rules, and requirements. It is the
only sanctioned quotient. It is not observational collapse.

### 2.4 The reusable loop, called P only as an abbreviation

The source already contains a reusable finite process. The
genesis-continuation packet records it as observation GC-1, not as a
global initiality property (GC-12 refuses initiality). In native order:

```text
history
  -> regime by replay
  -> challenges (imposed requirement, else declared pair-separation
     closure, else declared external supply)
  -> minimum valid responses per challenge (declared measure, declared bounds)
  -> quotient by the implemented isomorphism
  -> one branch per class, all retained
  -> certify each node by replay
  -> stop at a terminal, a refusal, or a declared bound
```

Four declarations this loop does not derive: the candidate space, the
cost measure, the isomorphism relation, and the challenge source. The
fourth is OB-1. Closed-system runs (`supply=False`) use only the
pair-separation closure policy and terminate when every pair is
separated. That policy is declared metatheory. A collapsed pair is not,
by itself, an active demand.

### 2.5 Primitive difference as a branch root

*Primitive difference* in the source is not a regime and not an engine.
`paper/primitive_difference.md` studies pointed relations before
contexts exist. Two two-element carriers are retained as branches: the
oriented `D2` and the symmetric `S2`. Asserted difference and
metatheoretic distinctness are orthogonal; irreflexivity is the axiom
that ties them. This paper uses “start from a primitive difference” in
the only sense the engine actually supports:

- either as Challenge 3 on a collapsed retained pair, which is a
  **requirement** plus a **base regime**, not a bare `D2`;
- or as a restart of P from a complete intermediate regime whose
  history prefixes the original, which `research/local_reuse` shows
  for replay and for finite valid-response paths.

A restart that keeps only the observed difference and drops
requirements, budget, or history is a different machine. That line
stops (Section 6.3).

## 3. The Alpha harness

### 3.1 Three phases, not one act

Every round of Alpha is three records, in order. None may be inferred
from another.

**Proposal.** An untrusted offering. It may be a delta the enumerator
already produced, a token offered for supply, a prose claim, or an
external string. Proposal is `Supply`-shaped: recording it does not
change the regime. A language model's continuation is a proposal. So is
a human sketch. So is a candidate the enumerator emitted — until
authorization, the emission is still only a proposal, even though
evaluation already knows it is a minimum.

**Evaluation.** A pure function of the current node (regime and
requirement), the declared local grammar, the declared measure, and the
declared bounds. `evaluate` returns an `EvalResult` (measure, cost,
retained iso classes, unsatisfied pairs, note) on a copy of the node.
It does **not** emit `Tie`, `UniqueClass`, `UniqueDelta`, or `None`;
those names belong to a research tree this package does not run. It
does **not** run ledger, gate, custody, or claim-schema checks. Those
modules exist beside the engine and are invoked by tests and `run.py`,
not by `evaluate`. Validity and the isomorphism quotient are computed
by `apply_delta`, which replays `Impose` plus the delta into a computed
child used only for those checks; those children are discarded. The
declared base is untouched.

**Authorization.** An explicit `License` naming `granted`, `granter`,
`scope`, and `target_class`. Only after a true license may a proposed
delta be applied to the declared base. A license is not an
object-language `Event` and is not recorded as `LicenseGranted` in the
six-event history. `target_class < 0` is a refusal; a non-negative
index is not a selector among tied classes. Lean `applyAuthorized`
licenses one `Event` and is not a certification of Python
`apply_authorized`, which applies a delta. A false license or
`target_class < 0` returns `None` and does not write `node.license`.
So does a blank granter or scope, a `target_class` outside the
evaluated classes, a delta in no evaluated class, and an evaluation
that `evaluate` does not reproduce for the node under its recorded
measure and bounds: authorization applies only to an evaluation the
engine itself produced.
This package has no revoke API. Silence is not consent.

The user's requirement that proposal, evaluation, and authorization
remain separate is therefore not a new ontology. It is the source
kernel's `Supply` / `min_responses` / `Admit*`·`Impose` split, named as
an interface so a language model cannot occupy the third hole by
writing as if it were the second.

### 3.2 Holes, classified

A private teaching notebook in this hub draws four external holes
around an Omega fold: present, demand, choose, authorize. Alpha accepts
that drawing only after classification:

| Hole | Alpha status | Source mapping |
| --- | --- | --- |
| Presentation | Declared metatheory. Returns a token. | `Supply`. Does not admit. |
| Demand | Declared metatheory. The object language has no generator. | `Impose`, or the declared closure policy. |
| Evaluation | Internal. | `observe`, `candidates`, `iso`, checkers. |
| Selection among ties | Authorization-adjacent external policy. Default: retain all. | Engine tree; not `min_responses`. |
| Authorization / budget | Declared metatheory. | No sealed event; this supplement records a license. |

One deviation in the notebook must not be copied: treating `present()`
as `AdmitToken`. That would collapse supply into admission and break
`CL-0-INERTIA`. Alpha stops that line. Presentation yields a token;
`AdmitDatum` is a later, licensed event.

Budget as discrete fuel is an optional realization of a resource bound.
The sealed engine already stops at declared item/arity/round bounds.
Alpha may record a remaining-round counter on the harness. It must not
pretend the object language contains fuel.

### 3.3 Multi-branch from a difference

The user asked for an engine that can be used the way a multi-branch
search is used, starting from a primitive difference. Inside this
repository that object already exists: the Challenge-3 expansion tree.

Given a complete base (a regime plus its history) and a requirement:

1. Evaluate minima under each declared measure.
2. Quotient. Do not pick.
3. Attach one child node per class. Each child's proposal slot holds
   a representative delta; its regime is still the parent's until
   authorization.
4. On license, apply that child's delta, certify by replay, and
   recurse under the closure policy or stop.
5. On no valid response, record a scoped terminal. Do not invent a
   cheaper grammar.
6. On a declared round bound, export the frontier. Completeness is
   claimed only inside the bound.

This is exhaustive enumeration of a declared finite space, then
retention of ties. It is not a heuristic search. It does not use visit
counts. It does not treat a language model's ranking as a price.
\(\mu_1\) and \(\mu_2\) are the prices. A third measure (REACH / \(\mu_3\))
exists in a research tree and is not part of this supplement's runner.

Local reuse: if the prefix `p` reaches state `s`, the suffix `q` from
`s` equals the original replay of `p ++ q`. Finite families of valid
suffixes may share a prefix. The complete state travels. That is the
licensed “start here and try several alternatives for a finite number
of rounds.” A bare `D2` does not supply those inputs.

### 3.4 Replay, independence, and receipts

Every node the harness emits carries its history. `certify` must hold.
Artifact JSON is written with sorted keys and no timestamps. A receipt
attests that a command printed those bytes. It does not attest the
mathematical payload. Paper 1 already says this; Alpha enforces it by
refusing to store a `CERTIFIED` label on a conjecture schema.

Independence: flagship numerical claims in the sealed repository have,
or are supposed to have, a second implementation. This supplement is
not that second implementation of the sealed enumerator. It is a small
independent kernel for the harness types. Equivalence to
`code/derivation/` is **not proved**. Tests here check this kernel
against this paper's examples.

### 3.5 Grades and the ledger

Every claim the harness is willing to emit is a `Claim`: stable id,
grade, statement, source classification, evidence names, falsifier.
The evidence gate checks that names **resolve** (a test, an artifact
key, a theorem name). It does not check that prose matches a proof.
A claim whose grade exceeds what its evidence kind can support is
rejected as category inflation. A Python receipt cannot back a
Derivation. A Lean theorem about this kernel cannot back a Recovery of
physics.

### 3.6 Gates and the injection standard

A gate is a checker that fails closed. It is not trusted because it has
been green. It is trusted when an **injection record** exists: seed the
exact defect, observe a named failure, revert, observe recovery. Green
before and after, with nothing in between, shows only that the gate is
quiet. The source `CLAUDE.md` table is the model. This supplement's
`alpha_engine/gates.py` refuses to certify a run whose gates lack injections.

`tests/test_injection.py` seeds these defects, names the object, and
recovers: grade inflation; a missing ledger evidence name; custody pin
drift; unauthorized apply; `all_reality_derived`; `AdmitForm(0)`;
`Impose` out of range; the iso search bound; `closure_pairs` with
`supply_enabled=True`; a conjecture schema that must not become
`CERTIFIED`; a quiet `FunctionGate` whose injection does not bite.

The twelve source gate families remain the verification contract of
19L57G1 and are run locally there. This supplement runs a smaller
family over its own tree. A pass of `verify.py` is a local receipt for
this directory, not a pass of those twelve families, and not a proof of
an unverified mathematical payload.

### 3.7 Custody

Consumed sources are pinned by SHA-256. Drift fails closed. A
legitimate change is a deliberate repin. A pin establishes byte equality at
the named path. It demonstrates nothing about intervening history and nothing
about meaning. This paper's `SOURCE_PIN.json` records the 19L57G1
commit used as the read-only orientation pin. It does not vendor the
sealed tree.

### 3.8 Refusal

When evidence runs out, the harness records an `Obstruction` at exact
scope (`needed`, `not_this`) and stops that line. It does not widen the
comparison class, guess, or promote a conjecture by relabelling it.
Guarded words without proof or scope are themselves a refuse-and-record
event. An honest obstruction is a result.

## 4. Untrusted proposers, including language models

### 4.1 The industry failure, named without a benchmark

Agentic systems fail in this repository's vocabulary as follows.

- **Category inflation.** A run is reported as a law. Representation
  sold as Derivation or Recovery.
- **Receipt-as-proof.** A hash or a test pass is treated as the
  payload.
- **Proposal-as-admission.** Generated text is applied to state
  because it sounded like a plan.
- **Tie-breaking by vibe.** One of several minima is kept because it
  read well; the others vanish from the record.
- **Silent scope drift.** A checker that used to name a defect is
  regenerated under the defect and the defect becomes the baseline.
- **Endogenous-demand theatre.** The model is asked to invent the next
  goal and the invention is treated as internally forced.

Capability does not fix these. A more fluent proposer occupying the
authorization hole is a worse engine.

### 4.2 Where a language model may sit

A language model is a **proposal device**. It may:

- suggest a token for `Supply`;
- suggest a delta already inside the declared grammar, which
  evaluation will accept or reject by enumeration, not by style;
- suggest a prose claim, which the claim schema will grade, certify
  inside a tiny finite theory, mark as conjecture, or refuse;
- suggest a next challenge *kind*, which remains an external
  imposition unless it is exactly the declared closure policy.

It may not:

- change the regime;
- add a grammar item the enumerator does not have;
- break a tie;
- write `CERTIFIED` on its own output;
- serve as `decide()` input;
- close OB-1.

If a deployment needs ranking among retained branches for *display*,
the ranking is a view. The record still holds every class. Discarding
a tied class because a model scored it low is a harness defect.

### 4.3 What “generate its own next ideas” is allowed to mean

Inside the object language, the next **responses** are `min_responses`
and the next **challenges** are the declared closure policy (and,
optionally, one external supply). That is the entire licensed generator
of “what to try next.” It is deterministic, finite, and replayable. It
is not creative. It is not endogenous demand.

Outside the object language, a proposer may emit strings. Those strings
become proposals. Evaluation may show that a string is already a named
minimum, or that it is ill-formed, or that it is uncheckable. None of
that is the engine thinking. It is the engine refusing to confuse
mention with admission.

A future object-language generator would be a new derivation, with its
own candidate space and its own falsifier. This paper does not supply
one. Claiming that Alpha “solves OB-1” is itself refused.

### 4.4 What this can still do for language-model systems

Used as a harness around existing models, Alpha gives a small, harsh
API:

1. Models propose.
2. Machines evaluate against a declared grammar, a declared measure,
   tests, and, where claimed, Lean.
3. A named authority licenses application, or the step does not
   happen.
4. Ties fan out as recorded branches.
5. Uncheckable claims, including cosmic ones, return `REFUSED`.
6. Every accepted state replays.

That is not a new foundation model. It is a way to make vacuity
expensive. It will not make a model honest. It will make dishonesty
visible at the phase boundary, which is the most this ontology can
offer the industry without lying about OB-1.

## 5. The implemented supplement

### 5.1 Python

`code/` is a typed, deterministic package:

| Module | Role |
| --- | --- |
| `kernel.py` | Regime, six events, `step`, `replay`, `certify`. |
| `observe.py` | Contexts, profiles, separability. |
| `candidates.py` | Declared two-item form+instance grammar, \(\mu_1\), \(\mu_2\), minima. |
| `iso.py` | Datum/form bijections on small regimes; class keys. |
| `engine.py` | Nodes, three phases, retain-all branching, license application. |
| `grades.py` | Four grades; `supports`. |
| `ledger.py` | Claims; name resolution; grade inflation check. |
| `gates.py` | Checkers plus required injection records. |
| `custody.py` | SHA-256 pins. |
| `refusal.py` | Obstructions; guarded words. |
| `claim_gate.py` | Finite claim schemas, including the reality-claim refusal. |
| `run.py` | Deterministic demonstration; writes `evidence/alpha_engine_receipt.json`. |

The candidate grammar in this supplement is **narrower** than the
sealed enumerator: it searches two-item responses that declare one form
and assert one instance on a required datum, with arity up to a bound.
That is enough to replay Paper 1's unary mark and the \(\mu_1\) arity
tie inside the bound. It is not the sealed cost-2 space (no fresh
data, no rules, no instances on mixed tuples). Completeness claims
stop at this grammar (Section 6.5).

### 5.2 Lean

`lean4/` is a Lake package on Lean 4.33.0, no mathlib, no `sorry`,
`admit`, `unsafe`, `partial`, or user `axiom`. Theorems are about this
supplement's Kernel, Phases, and Grades types. They do not model Python
`engine.py` and they are not a proved equivalent of sealed `Derivation`.
Printed `#print axioms` reports are the census in `lean4/AlphaEngine.lean`
(thirty lines) and are tabulated in `lean4/MANIFEST.md`. The ledger cites
`Grades.representation_cannot_support_derivation`, `Kernel.supply_no_op`,
`Kernel.replay_nil`, `Phases.proposal_record_leaves_regime`,
`Phases.unauthorized_apply_eq_none`, and
`Phases.granted_applyAuthorized_eq_step?` among them.
`Grades.equal_grade_supports` is printed. Grades reports are empty of
library axioms. Kernel and Phases reports currently use `propext`. All
tabulated reports lie in `{propext} ⊂ {propext, Quot.sound}`. They are
not a census of the sealed `Derivation` package.

`lean4/BoundedAgency.lean` and `lean4/VerticalIntegration.lean` (§§7–8) are separate Lean
models; their scope is stated in §8.4 and in `lean4/MANIFEST.md`.

Lean `applyAuthorized` licenses one `Event`, not a Python delta.
`recordProposal` is identity on the regime; the proposal argument is
unused, so `proposal_record_leaves_regime` is not a proposal-log
theorem. Granted `applyAuthorized` is `step?` on the supplied Event;
there is no uniqueness check.

### 5.3 Worked examples the runner must emit

The demonstration in `alpha_engine/run.py` is a finite computation (F-run, §1.5), grade
Representation unless a named Lean theorem is cited beside it:

1. **Inertia.** `Supply("<>")` on genesis leaves the empty regime.
2. **Collapse.** After reading-L genesis (`<a>`, `<ab>` admitted), the
   pair `(0,1)` is collapsed.
3. **Evaluation does not admit.** Computing minima leaves the base
   unchanged.
4. **Unauthorized apply fails.** The unary-mark delta does not change
   the declared base without a license.
5. **Licensed unary mark separates.** After license, profiles differ.
6. **Replay.** The resulting regime equals `replay` of the recorded
   history.
7. **Ties retained.** Under \(\mu_1\) and `max_arity=2`, more than one
   class is attached as children. Under \(\mu_2\), one class remains
   inside the arity-sum-≤1 slice.
8. **Reality claim refused.** Schema `all_reality_derived` returns
   `REFUSED`.
9. **Conjecture stays a conjecture.** Schema `conjecture` does not
   become `CERTIFIED`.
10. **Reading F, local grammar.** After F genesis the three pairs are
    collapsed. Under this enumerator's two-item form+instance grammar,
    μ1 and μ2 class counts are this package's counts, not sealed 3/L or
    5/F. A separately granted licensed unary on requirement `(1, 2)`
    separates that pair; leftover collapsed pairs need not be empty and
    are not imposed as a next demand. UniqueDelta is not auto-applied.

### 5.4 An independent Rust cross-check

`engine/` is a second implementation of the harness, in Rust, written
against the same specification and sharing no code with the Python
package. Its `cargo run -- run` reproduces the demonstration receipt
`evidence/alpha_engine_receipt.json` field for field; `cargo run --
verify` asserts that equality, and the test
`rust_receipt_matches_python_byte_for_byte` pins it. This is the
`AE-INDEP-RUST` claim: two independent implementations agree on every
recorded value, which is stronger than one implementation checked
against itself. It is not a proof that either matches the sealed
`Derivation`; the Rust code, like the Lean, is about this supplement
only. Since 2026-11-12 the Rust harness has no kernel of its own: its
events, regime, replay, separability and isomorphism are the estate's
shared kernel, `omega_wdp::primitives`, so it no longer builds with zero
registry dependencies. It still shares no code with the Python package. A `propose`
command and an optional `web` view drive the same phase boundary for a
language-model proposer — refusing a cosmic claim, a tie break, and an
out-of-grammar suggestion, and applying an in-grammar minimum only under
a named license — so the boundary the paper describes is exercised, not
just asserted.

### 5.5 The reasoning upgrade: branch search and dimensional lift

The v0.1 harness retains tied classes and refuses to collapse them. This
supplement now adds the two moves that make the harness a reasoner, without
adding authority, under one invariant — **Declared Choice, Never Forced
(DCNF)**: every branch selection and every lift is a declared choice (kind
`chosen`) or a declared construction (kind `constructed`), emitted at
Representation grade, never at Derivation, and never described with a guarded
word without a declared scope (`AE-DCNF`). The specification is
`specs/SPEC_reasoning_upgrade.md`.

**Driver A — branch search (`alpha_engine/branch.py`).** The tie is a branch
point, not a halt. `evaluate` and `attach_branches` are unchanged: they retain
every class. A declared `SearchPolicy` then spends the harness's *existing*
authorization: for each retained class it chooses to expand it issues a
`License` whose granter is the policy's id, and expansion goes through
`apply_authorized`, so every expansion is replay-certified (A4). A policy may
authorize only retained classes (A2 — a fabricated index is refused by name);
pruning is by a declared rule and is recorded; and the census
explored + pruned + open equals the tie size (A5): nothing is dropped silently.
The downstream score is the declared separation measure — whether the required
pair separates and how many collapsed pairs remain — not a heuristic price; the
stopped line in §6.2 stands (`AE-MCTS-STOP`). On reading L at μ1 and arity 2 the
local grammar's tie has two classes; `ExploreAll` expands both, both separate,
and both records leave at Representation as `chosen` (`AE-BRANCH`). Lean, on
this package's types: a checked selection is a sublist of the retained set
(`selected_sub_ties`, `fabricated_never_selected`), a branch record's grade
cannot support a Derivation claim (`branch_cannot_support_derivation`), and
recording a choice is identity on the regime (`recordChoice_leaves_regime`).

**Driver B — dimensional lift (`alpha_engine/lift.py`).** When an obstruction
cannot be discharged on the current carrier, the harness goes up a dimension.
The model is a finite chain complex over GF(2) (the coefficients are a
declaration). An obstruction is a k-cycle that is not a boundary — a witnessed
nonzero class. The lift admits a capping (k+1)-cell c with ∂c = ω through a
guarded `AdmitCell` event, the one new event kind, and certifies: [ω] = 0
afterwards (B2), ∂² = 0 in the enlarged complex (B3), prior cells untouched
(B5), and the enlarged complex equals the replay of the event (B4). It fires
only on a witnessed obstruction (B1): on the already-filled triangle it refuses
by name, and on a non-cycle it refuses by name. The canonical case is the hollow
triangle, whose edge cycle is capped by one face (`AE-LIFT`). Lean, on this
package's chain-complex model: the cap's boundary is exactly ω, so ω is a
boundary afterwards (`attach_bd_self`, `omega_is_boundary_after_attach`); no
other cell changes (`attach_bd_other`); and if ω was a cycle the attached
complex keeps ∂(∂c) = ∂ω = 0 (`d2_zero_new_cell`). The enlarged complex is the
replay of the single event (`replay_single`).

**What the upgrade does not do.** Neither driver generates a demand: Driver A
explores responses to the supplied requirement and Driver B carries a response
by lifting; §6.4 stands (`AE-REASONING-NOGEN`). A record is evidence of a
declared action, not a proof of necessity. A policy is a swappable declared
authorizer; changing it changes the search, not the derivation. Every contract
is proved by injection — fabricated branch, forced wording, grade inflation,
silent prune, fire-on-exact, bad cap, non-cycle boundary, tampered prior cell —
each failing by name and recovering (`AE-REASONING-INJECT`). The runner writes a
separate receipt, `evidence/reasoning_receipt.json`, so the Rust-mirrored v0.1
receipt (§5.4) is untouched; a Rust mirror of the drivers and a notebook (E7)
are not yet built.

## 6. Deviations and stopped lines

Each row is a place where a tempting engine would go further than the
source. Alpha records the temptation and **stops**.

### 6.1 Present as admit

**Temptation.** Wrap `present()` as `AdmitToken` so the outside world
“just adds tokens.”
**Source.** `step(r, Supply t) = r`.
**Stop.** Presentation and admission stay two events. LLM output is
presentation until a license admits a token.

### 6.2 Heuristic multi-branch search

**Temptation.** Use visit counts, an exploration bonus, random
rollouts, or a model's score to grow a tree from a difference, “like
MCTS.”
**Source.** Exhaustive `min_responses` inside bounds; retain all
quotient classes; declared round bounds.
**Stop.** Multi-branch means the engine tree. A heuristic may be
studied as an optional view over that tree. The moment it deletes a
tied class, picks a representative as canonical, or treats a model
score as \(\mu\), it is a different algorithm and is not Alpha.

### 6.3 Bare-difference restart

**Temptation.** Keep only `D2` or `S2` and restart P.
**Source.** `research/local_reuse`: replay and path splitting need the
complete intermediate regime; unrestricted reuse from a bare difference
is not a driver property.
**Stop.** Restart carries history, requirements, and bounds.

### 6.4 Endogenous demand and self-ideation

**Temptation.** The engine invents the next goal; the model is the
inventor; this is called autonomous.
**Source.** No object-language generator; closure policy declared;
`S-NOGEN`; OB-1.
**Stop.** Next challenges are imposed or taken from the declared
policy. Model-invented goals are proposals.

### 6.5 This enumerator is the sealed enumerator

**Temptation.** Cite sealed class counts (3/L, 5/F at arity two) as
this package's output.
**Source.** Sealed `candidates.py` has a larger item grammar and
pruning lemmas.
**Stop.** This supplement reports only what `alpha_engine/candidates.py` here
enumerates. Sealed numbers remain Paper 1's, under Paper 1's grammar.

### 6.6 Evaluation as authorization

**Temptation.** If `decide()` returns `UniqueDelta`, apply it.
**Source.** partial-Decide: no authorized or persistent application; no
event committed to the declared base.
**Stop.** Unique minimum is still a proposal. License is separate. Auto
-apply on uniqueness is a stopped line, even though it is the most
tempting heuristic shortcut.

### 6.7 Panel-derived or model-derived `decide` input

**Temptation.** Ask several agents which pair to separate, then call
that the request.
**Source.** `NO_PANEL_DERIVED_INPUT`.
**Stop.** The request is part of the declared input. Agents may propose
a request; the harness must record who imposed it.

### 6.8 Tower from an arbitrary stage

**Temptation.** Any native stage starts a replayable tower; the engine
is fractal; magnification is a law.
**Source.** primitive-difference tower: an arbitrary stage does not
compel a tower; magnification reduces to a declared constant map on
the sealed exports.
**Stop.** Branching is by running P on a complete state, not by a
forced lift.

### 6.9 Reality, Omega, and Cosmic authority

**Temptation.** Publish Alpha as the engine all reality runs on, or as
the public half of a private Omega that has already been shown to be
that engine.
**Source.** Paper 1 refuses `all_reality_derived`. The sealed
derivation does not recover a physical law from the seed. A private
harness is not evidence in this paper.
**Stop.** Alpha is a harness specification. Claims about nature are
Recovery or Prediction of a separately specified target, with
prospective falsifiers, in later papers — or they are refused.

### 6.10 Classical shortcuts

**Temptation.** Use `Classical.choice`, mathlib, or nonconstructive
existence to “finish” authorization or search.
**Source.** Axiom boundary `{propext, Quot.sound}` on the sealed core;
no mathlib in core.
**Stop.** This package follows the same boundary. If a proof needs
more, the extra axiom is priced and segregated, or the claim is
downgraded.

## 7. Limits

- A perfect pin of the wrong set is still the wrong set.
- Injection shows a gate bites a seeded defect. It does not show the
  population is the right mathematical object.
- Name resolution is not semantic certification of prose.
- This kernel's Lean theorems are about this kernel.
- Papers 2–5 of the series are not available as finished evidence.
  Headline censuses of the sealed estate (module counts, claim counts)
  must be re-read from `main` at publication time; this draft does not
  freeze them.
- Human review remains responsible for scope and for the judgment
  clauses the source already marks as operator claims (source
  classification of every notion; strongest defensible terminal
  result).
- AuthorityEffect remains None. This paper cannot authorize a merge,
  a physical interpretation, or a deployment.

## 8. Reproduction

From `06_alpha_engine/`:

```text
python verify.py
```

Python 3.11 or later. Optional: `python verify.py --lake lake` to build
`lean4/` with Lean 4.33.0. No network. Standard library only for the
package. `verify.py` runs the unit tests, compares demonstration bytes
to `evidence/alpha_engine_receipt.json`, and writes
`evidence/verification.json`. It writes the demonstration receipt only
on `python verify.py --regen` (or the deliberate `alpha_engine/run.py` entry
point). The committed `evidence/` tree was removed on 2026-11-19, so a
default run fails closed until that deliberate write. When a clone of 19L57G1 is present, it may compare
`SOURCE_PIN.json` to `git rev-parse`; when the clone is absent, that
check is skipped. A pass is a local receipt for this directory. It is
not a pass of 19L57G1's twelve gate families, and not a proof of an
unverified mathematical payload.


---

## 7. Target X303: Bounded Operational Agency, Viability Envelopes & Licensing Firewalls

In Cohort 11 (PR #180), the Alpha Engine architecture is extended from passive evaluation to bounded operational agency. Bounded agency models an active agent interacting with an environment under hard thermodynamic and computational constraints, preventing unconstrained optimization and catastrophic drift.

> **Evidence status (2026-09-23).** The Python for this section is `code/agency.py`. Its test
> suite `code/test_agency.py` does not import against the 19L57G1 commits this program pins or
> records (`9b13959`, `89fc568`) or against `cf48da0`: the tests put upstream
> `research/x303_bounded_agency/` ahead of `code/` on `sys.path`, and `code/__init__.py` imports
> `code/pipeline.py`, which needs `OperationalChannel`, absent from upstream
> `research/x300_observer_information/information.py` at all three commits. So the Python claims
> of §§7–8 have no runnable test receipt in this directory (ledger AE-CODE-EVIDENCE). "Hard
> thermodynamic constraints" is a modelling analogy for the declared fuel and resource bounds
> (F-run, §1.5); no thermodynamic quantity is modelled.

### 7.1 Mathematical Specification of Bounded Operational Agency

A bounded operational agent is formalized as a sextuple:
$$\mathcal{M} = \langle \mathcal{S}, \mathcal{A}, \mathcal{V}, \mathcal{U}, \mathcal{E}, \mathcal{L} \rangle,$$
where:
1. **Carrier State Space ($\mathcal{S}$)**: The set of discrete relational carrier configurations $s \in \mathcal{S}$ (each configuration is F-carrier; $\mathcal{S}$ itself is not finite, §1.5), partitioned into an invariant core carrier $s_{\text{core}}$ and mutable peripheral components $s_{\text{periph}}$ (`StableSubsystem`).
2. **Action Repertoire ($\mathcal{A}$)**: A finitary (F-carrier, §1.5) set of discrete operational interventions (`AbilitySet`) available to the agent, such as `add_instance_action`, `remove_instance_action`, `toggle_rule_action`, and `add_requirement_action`.
3. **Viability Envelope ($\mathcal{V} \subseteq \mathcal{S}$)**: The survivable operational domain defined by exact rational linear bounding hyperplanes:
   $$\mathcal{V} = \left\{ s \in \mathcal{S} \;\middle|\; H_i(s) \ge 0, \quad i = 1, \dots, M, \quad H_i(s) \in \mathbb{Q} \right\}.$$
   State transitions that exit $\mathcal{V}$ constitute fatal boundary crossings (such as resource exhaustion or carrier structural collapse).
4. **Multicriteria Utility Vector Space ($\mathcal{U} = \mathbb{Q}^K$)**: Actions are evaluated across $K$ distinct operational criteria (`UtilityVector`), including cost efficiency, requirement resolution, and observational distinctness, avoiding reduction to an arbitrary scalar objective.
5. **Causal Evaluator ($\mathcal{E}$)**: Computes counterfactual forward state projections $s' = \operatorname{apply}(s, a)$ and verifies whether $s' \in \mathcal{V}$.
6. **Licensing Firewall ($\mathcal{L}$)**: A gate separating proposal generation from state mutation in `LicensedDriver`: an action is applied only if its canonical key is listed in the supplied `License`. Untrusted proposals (such as stochastic next-token completions from an external language model) cannot mutate the carrier state through `LicensedDriver` without such a listing.
   **WITHDRAWN (2026-09-23)** in this item: "An inviolable gate" and "Mutation requires an explicit cryptographic authorization token (`License`)." Reason: `License` in `code/agency.py` is an unsigned prototype record (granter, scope, authorized keys) with no signature, issuer check, nonce, pre-state or evaluation binding, and any caller can construct one; the gate blocks an unlisted key, not a caller who writes its own license. Replacement: the two sentences above; see *Authorization contract* in §7.2.

### 7.2 The Licensing Protocol and Typed Refusal

The operational step of the agent controller proceeds as follows:
1. An action candidate $a \in \mathcal{A}$ is proposed (`ActionProposal`).
2. The `CausalEvaluator` computes the prospective forward state $s' = \operatorname{apply}(s, a)$ and evaluates viability $s' \in \mathcal{V}$ and multicriteria utility $\mathbf{u}(a) \in \mathbb{Q}^K$.
3. If $s' \notin \mathcal{V}$ or if the action violates structural invariants, the `ActionAuthorizer` issues a typed refusal:
   $$\operatorname{StepResult.refusal}(\text{RefusalReason.ViabilityViolation}, \text{RefusalReceipt}),$$
   and the carrier state remains strictly unmutated ($s_{t+1} = s_t$).
   (Names corrected 2026-09-23: in `code/agency.py` the reason is `RefusalReason.VIABILITY_BOUNDARY_EXCEEDED`, returned in an `AgentStepResult` refusal by the controller; `ActionAuthorizer.authorize_evaluation` returns no license for a non-viable evaluation. There is no `RefusalReason.ViabilityViolation` or `RefusalReceipt`.)
4. If $s' \in \mathcal{V}$ and all constraints pass, `ActionAuthorizer` issues a `License` listing the action's canonical key.
   **WITHDRAWN (2026-09-23):** "the authorizer grants an explicit `License` bound to the SHA-256 digest of $(s, a, s')$". Reason: `License` has no digest field, and nothing binds it to $s$, $a$ or $s'$ beyond the listed key. Replacement: the sentence above.
5. The `LicensedDriver` checks key membership (it does not verify the license); an action whose key is not listed raises `UnlicensedActionError` and the model is not changed.

**Authorization contract (2026-09-23).** This program has one authorization contract: GAP-007's
`BridgeLicense` (`007_fully_governed_and_auditable_agentic_ai_systems/code/governed_alpha/pipeline.py`).
It is an HMAC-SHA256 over granter, evaluation digest, scope and nonce; the evaluation digest
covers the run nonce; each (granter, nonce) pair is single-use; and the granter must be registered
with a key. `alpha_engine.engine.License` (§3), `code/agency.py` `License` (this section), and the
Lean `X303BoundedAgency.License` and `X310VerticalIntegration.PipelineLicense` are models or
prototypes of the proposal/evaluation/license separation. None of them is an authorization.

**Lean scope for this section (2026-09-23).** In `lean4/BoundedAgency.lean`, `isLicensed` is
*defined* as action match, empirical grounding and viability of the projected state, so
`licensed_action_preserves_viability` and `causal_action_selection_soundness` are projections of
that definition, and the Lean `License` has no granter check. `viability_preservation`,
`state_preservation_on_refusal` and `fuel_monotonicity` are properties of the Lean
`stepExecution` function's runtime checks. None of these is a theorem about `code/agency.py`.

---

## 8. Target X310: Vertical Integration 6-Stage Pipeline & Grand Receipts Schema

Target X310 composes six stages in Python (`code/pipeline.py`), with commutation audits evaluated at run time and SHA-256-digested receipts. A digest is integrity evidence for bytes; it is not a signature.

**WITHDRAWN (2026-09-23):** "unifies the discrete mathematical foundations established across Cohorts 1 through 11 into a complete 6-stage end-to-end execution pipeline with machine-verified diagrammatic commutation audits and cryptographic receipts." Reason: no completeness is proved; the audits are Python run-time checks, not machine-verified proofs; the receipts are digests, not signatures; and the Lean file `lean4/VerticalIntegration.lean` proves properties of a simplified model with declared-constant receipts, not of the Python system (§8.4). Replacement: the paragraph above.

### 8.1 The 6 Pipeline Stages

The vertical pipeline coordinates six sequentially composed operational stages:

1. **Stage 1: Primitive Substrate Carrier**:
   Initializes the relational carrier substrate, manages memory record allocations, and validates roundtrip encoding/decoding between abstract substrate structures and relational graphs (`encode_substrate_to_relational`, `decode_relational_to_substrate`).
2. **Stage 2: Operational Valuation & Commutator Evaluation**:
   Evaluates discrete state preparations and measurement effects in exact rational arithmetic $\mathbb{Q}$, checking normalization $\langle u, s \rangle = 1$ and computing commutator traces $\operatorname{Tr}([A, B]) = 0$ to verify multi-locus microcausality on composite carrier networks.
3. **Stage 3: Formal Semantic Grounding & Grounding Firewall**:
   Evaluates operational formulas within the $[0, 1] \cap \mathbb{Q}$ Substrate Heyting poset, grounds empirical assertions via counterfactual interventions ($I: S \to S$), and activates the Grounding Firewall to detect and refuse multi-observer panel consensus illusions (`PanelIllusionReceipt`).
4. **Stage 4: Convex Dual Solver & State Space**:
   Formulates primal-dual convex optimization over the discrete state space, certifying exact rational duality gaps and verifying face poset boundaries on non-simplex polytopes.
5. **Stage 5: Truth Maintenance & AGM Belief Revision**:
   Maintains the dependency-directed DAG, separating firm structural invariants ($\mathcal{A}$) from contingent hypotheses ($\mathcal{H}$), detecting direct and valuation conflicts, and executing hitting-set retractions of contingent hypotheses.
   **WITHDRAWN (2026-09-23):** "minimal hitting set retractions that satisfy the classical AGM belief revision postulates". Reason: no AGM postulate is proved for this retraction, and the upstream Lean that GAP-005 cited for AGM does not exist at the pin (GAP-005 Theorem 7, retyped 2026-09-23; AGM correspondence OPEN). Replacement: the sentence above.
6. **Stage 6: Bounded Operational Agency & Licensing**:
   Generates admissible action candidates, evaluates forward projections against the viability envelope $\mathcal{V}$, enforces Pareto multicriteria selection, and issues unsigned prototype licenses (§7.2).
   **WITHDRAWN (2026-09-23):** "issues cryptographically-signed mutation licenses". Reason: the licenses are unsigned (§7.2). Replacement: the sentence above.

### 8.2 Diagrammatic Commutation Audits and Exact Rational Residuals

A central design requirement of the vertical architecture is categorical naturality across scale transitions. The pipeline executes five formal diagrammatic commutation audits:
1. **Codec Roundtrip Commutation**: Substrate encoding and decoding commutes with carrier identity: $\operatorname{decode} \circ \operatorname{encode} = \operatorname{id}$.
2. **Readout-Step Commutation**: Observation readouts commute with localized non-interfering operational steps: $\pi \circ \operatorname{step} = \operatorname{step}_O \circ \pi$.
3. **Sheaf Descent Commutation**: Multi-locus local valuation restriction commutes with global composite gluing.
4. **Refusal State Preservation**: Refusal transitions commute with carrier identity: on any refusal, $s' = s$ with commutation residual $\epsilon = 0$.
5. **Composite Pipeline Commutation**: The composition of all 6 stages commutes with the certified reference model.

For each audit, the exact rational commutation residual is measured:
$$\epsilon = \| \Phi_1 \circ \Phi_2 - \Phi_2' \circ \Phi_1' \| = 0 \in \mathbb{Q}.$$

Scope (2026-09-23): these are Python run-time measurements on the executed instances; $\epsilon = 0$
is a measured value on those instances, not a theorem about all inputs. "Categorical naturality" is
the design intent, not a proved property. The Lean lemma `end_to_end_commutation` proves that two
record updates on disjoint fields commute (by `rfl`); it models none of the five audits.

### 8.3 The Grand Receipts Schema `x310-vertical-integration-v1`

The terminal output of the 6-stage pipeline is a SHA-256-digested grand receipt conforming to the `x310-vertical-integration-v1` JSON schema (**WITHDRAWN 2026-09-23:** "immutable cryptographic grand receipt"; reason: a digest detects byte changes but is not a signature and does not make the receipt immutable). The grand receipt records:
- Pipeline execution configuration and parameters.
- Stage 1 through Stage 6 individual execution hashes and status receipts.
- Commutation audit results certifying $\epsilon = 0$ across all five diagrams.
- SHA-256 state chain hash pinning every intermediate carrier transition.
- Explicit non-claims: `AuthorityEffect: None`, bounding the receipt to local verifiable evidence without unverified extrapolations.

### 8.4 Lean model scope (added 2026-09-23)

`lean4/VerticalIntegration.lean` proves properties of a simplified Lean model. It does not model
or verify the Python six-stage system of §8.1. In `runVerticalPipeline`:

- Stage 1 checks fuel and well-formedness. Well-formedness now includes instance arity
  (repaired 2026-09-23; regression lemma `arity_mismatch_not_wellFormed`).
- Stage 2 performs no measurement. Its receipt's `observerCount` is computed; the non-signaling
  and commutation fields are declared constants.
- Stage 3's firewall reads a panel *quorum* (`panelQuorumBool`, a size check; renamed from
  `panelConsensusBool`, which ignored its formula). It does not read any observer's opinion of the
  formula, so it does not model consensus on the formula.
- Stage 4's solver now reads `isLe`. It reports feasibility only for a witness it has checked
  (`solve_primal_sound`) and infeasibility only for a `≥` row with all-zero coefficients and
  positive right-hand side (`solve_dual_sound`); everything else is `solverRefusal`. Before the
  repair it reported `0·x ≥ 5` feasible. `farkas_duality_soundness` is the arithmetic fact
  `¬ 0 ≥ rhs` for a natural number `rhs > 0`; it is not Farkas' lemma.
- Stage 5 performs no revision; its receipt is declared constants. (Until 2026-09-23 the model
  called `tmsRevise` with an empty conflict set and discarded the result.)
- Stage 6 checks the license's action and the projected state's well-formedness and viability.
  `candidateCount` and `utilityScore` are declared constants. `PipelineLicense` is an unsigned
  record (§7.2).
- `verifyReceiptChain` re-reads the fields `runVerticalPipeline` assigned, so
  `pipeline_preservation` shows that the model's success branch assigns them; it is not an
  inter-stage validity check.

`end_to_end_commutation`, `spacelike_non_signaling_preservation`, `readout1_readout2_comm` and
`codec_roundtrip_identity` hold by `rfl` on disjoint record fields or identity functions.
`refusal_pipeline_preservation` is a genuine property of the model: every refusal branch returns
the input state.

## References (internal)

- 19L57G1 `code/derivation/{model,observe,candidates,iso,engine,export}.py`
- 19L57G1 `paper/paper.md`, `paper/paper_claim_ledger.md`,
  `paper/primitive_difference.md`
- 19L57G1 `research/{partial_decide,local_reuse,primitive_difference_tower,genesis_continuation,endogenous_demand}/`
- Genesis Paper 1, `01_paper/paper.md` and `01_paper/code/claim_gate_example.py`
- Genesis program charter, `01_paper/next_research_steps.md` §1
- This directory, `paper_claim_ledger.md`
