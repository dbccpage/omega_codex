# OWE-200 — Host status of the pricing principles: bounded advance

AuthorityEffect: None. Research packet only. Node: `OWE-200`
(`SPINE-R12-PRICING-PRINCIPLES-HOST-STATUS`, R2 main line), read in full from
`~/workspace/derivations_next3/owe-200.json`. **This does not close OWE-200
and does not claim DERIVED.** It formalizes, kernel-checked and axiom-free,
the fork-diagram verdicts that the repository README carries as prose,
prices the fork's unique-choice verdicts exactly, adds one pricing rung
(weak Boolean comprehension), and records the discharge table per principle
with the exact missing Term for the intended host.

## Statement (node, compressed)

Whether EM, WLEM, BoolComp, UniqueChoice, UniqueChoiceBool are provable,
refutable, or independent in Lean core without `Classical.choice`
(`propext`/`Quot.sound` permitted). Discharge = a recorded model or cited
metatheorem per principle, with the host it applies to; until then "priced"
means "equivalent to the named principle" only. Full soundness for the
intended (corrected Lean 4.33.1) host remains open in the node statement.

## holds_on Terms

- `S0_lean_core_host` (node's sole `holds_on`): meta principles as
  `Prop`-schemas over `Type` (universe zero), matching DER-400/DER-402
  statements; fork semantics = diagrams over the two-leaf fork
  (root, left, right), propositions = monotone truth families, data types =
  diagrams of `Type`s with root→leaf restrictions, relations = stable
  subdiagrams, Boolean classifier = constant map to `Bool`.
- External semantic reasoning may use ambient choice only where it preserves
  the model's internal functions (repository README's own condition). The
  new Lean file uses **no axioms at all**, so no such spending occurs there;
  §3 prices exactly where the prose diagram argument spends it.

## Owners recovered before building (no duplicates)

Fetched sequentially via `/opt/hatch/bin/github call-read-tool
get_file_contents` / `search_code` from `dbccpage/omega_codex` (search
results pinned at ref `778b1fcd1f203a5f35a0fa3a834fa84a943d1d49`):

| Source | Git blob SHA | sha256 of fetched text |
|---|---|---|
| `dag/derivations/01_pregenesis/owe_200/README.md` | `2a270f9d4271eda123c3f40b7db1c22f84f73cf3` | `93e2eddd04ffec3d251c38c3e0f90f590ab82ac0779437b53427e27049dab8e8` (= node artifact hash) |
| `…/owe_200/corrected_host/README.md` | `477919ae031d0a8530ed5b2bd7fe1042a6405690` | `99971d5b8aed41f3914d466325efde8d9c586a508f87c87ebec3514a7369fcaf` (= node artifact hash) |
| `…/owe_200/fork_soundness/README.md` | `5fd711ff756dc3485fece509ed7db29509f46c6a` | `593851a23916d2e268adf2e7d0f652cc3f41caef72eddb179824fabf1871d9ff` (= node artifact hash) |
| `…/owe_200/core_soundness/README.md` | `ab24ad87f31bc688612fb32f0faafb7b083cecb4` | `e2485a91f900efaa99dcfccd766834642dc1f2a3243ebd251b5fc29c6c20a83d` (= node artifact hash) |
| `dag/v2/nodes/32/der-16120.json` | `91856f3a4df8b302dbb528d404ce2eac742a48dd` | — |
| `dag/v2/nodes/b2/der-400.json` | `4be48e133eed12022146404a71ff3a4f72b3a8b0` | — |
| `dag/v2/nodes/aa/der-402.json` | `ab75c926da2d6018ae5d96cb4c9670334a83098f` | — |
| `dag/v2/nodes/b1/der-800.json` | `98f11efc25bb28c0ba29293667fd1f926a54fdb5` | — |
| `dag/v2/nodes/6b/der-14102.json` | `358cacd0c1f8e77d9b70c644b999d943f291a9d4` (from search) | **not fetched: HTTP 429** |

Already owned, therefore not re-proved here: DER-400 (`BoolComp ↔ EM ∧
UniqueChoiceBool`, four cells ↔ BoolComp, located schema ↔ WLEM ∧
UniqueChoiceBool), DER-402 (pointing extraction ↔ UniqueChoice,
UniqueChoice → UniqueChoiceBool), DER-800 (BinarySelection →
UniqueChoice), DER-16120 (finite selection, finite BoolComp ↔ EM,
propositional fork census, tracked diagonal census), fork_soundness
(EM and WLEM **independent in the Lean4Lean reference environment**, with
both permitted object axioms, persistent under checked ordinary
extensions), corrected_host/core_soundness (sort translation; soundness
induction over all 13 `IsDefEq` constructors on explicit terms; remaining
native→reference completeness open), README prose (all five schemata on
fork diagrams; Jech second Cohen model separating UniqueChoice from
BinarySelection in Carneiro's Lean 3 set interpretation; 4.33.0 kernel
defect making blanket soundness under `{propext, Quot.sound}` false for
that executable; 4.33.1 replay of 86 declarations).

**Fences / gaps.** GitHub returned HTTP 429 on the DER-14102 fetch: hard
stop, no further GitHub calls were made. DER-14102's statement was therefore
not read in the original run. During PR review its pinned shard was recovered
(blob as above): it records pricing equivalences and explicitly leaves
external host non-derivability transfer open in OWE-200. Its Lean source
was not replayed by the reviewer. The atlas
guide tooling (`omega_engine_applications/omega_codex_apps/codex_search/atlas/`) is not present locally and could
not be fetched remotely under the 429 fence; atlas packet unobtained,
recorded as a gap, nothing exploratory substituted.

## New artifact

`Owe200ForkPricing.lean` (sha256
`d3fe216a6fca4a97d987951fdcf82db17ac3277074acdcfac10a9cfda5d5e4c1`),
Lean core only, no imports, no Mathlib/`sorry`/`admit`/`axiom`/
`native_decide`/Float. Unique existence is spelled out
(`∃ y, R x y ∧ ∀ z, R x z → z = y`) since `∃!` notation is not available
unscoped in core here.

### 1. Weak Boolean comprehension rung

`WeakBoolComp` := every predicate `p : α → Prop` has `f : α → Bool` with
`f x = true ↔ ¬¬p x`.

- `weakBoolComp_iff : WeakBoolComp ↔ WLEM ∧ UniqueChoiceBool`.
  Forward WLEM: `α = Unit`, constant predicate. Forward UniqueChoiceBool:
  classify `R · true`; if the test says true, `¬¬R x true` plus totality
  and single-valuedness force `R x true`; if false, `¬R x true` and
  totality force `R x false`. Reverse: the relation
  `true ↦ ¬¬p x`, `false ↦ ¬p x` is total exactly by the WLEM instance
  and single-valued since `¬¬p x ∧ ¬p x` is contradictory;
  UniqueChoiceBool extracts its graph.
- `boolComp_of_em_weakBoolComp : EM → WeakBoolComp → BoolComp`
  (boundary consistency check against DER-400's
  `BoolComp ↔ EM ∧ UniqueChoiceBool`: EM ∧ WeakBoolComp and
  EM ∧ WLEM ∧ UniqueChoiceBool price the same).
- `not_not_em_instance : ¬¬(P ∨ ¬P)` — each instance is
  double-negation provable; the schema is not thereby decided.

This rung is distinct from DER-400's locatedness schema (observer
apartnesses), though both are priced `WLEM ∧ UniqueChoiceBool`; no
identification of the two left-hand sides is claimed.

### 2. Fork refutations, kernel-checked

Fork propositions are monotone families over {root, left, right};
negation is Kripke negation; the atom `leftAtom` holds only at the left
leaf. The README's diagram prose refutes EM/WLEM/BoolComp on this fork and
DER-16120 censuses it; `fork_soundness` proves EM/WLEM independence in the
reference environment. What was not a general Lean theorem in the fetched
owners is the diagram-level verdict itself, in particular for BoolComp:

- `not_emFork : ¬EMFork`, `not_wlemFork : ¬WLEMFork`,
  `not_boolCompFork : ¬BoolCompFork`, where `BoolCompFork` asks for a
  constant Boolean classifying a fork proposition at **every** world.
  For `leftAtom` the classifier is forced `true` at the left leaf and
  `¬(b = true)` at the right leaf — smallest counterexample, one atom,
  three worlds.

### 3. The fork's unique-choice verdicts, priced exactly

- `uniqueChoiceFork_iff : UniqueChoiceFork ↔ UniqueChoice`
- `uniqueChoiceBoolFork_iff : UniqueChoiceBoolFork ↔ UniqueChoiceBool`

where the fork forms quantify over all diagram types and stable
subdiagram relations that are fibrewise total and single-valued, and ask
for a natural diagram map graphing the relation. Forward: constant
diagrams. Reverse: meta unique choice extracts each fibrewise function
from its graph; naturality is then forced by stability plus
single-valuedness at the leaves.

This is the sharp point the prose spends silently: "at each world `R_w`
is already the graph of a function `f_w`" is free in a set model, where a
function **is** its graph, but formalized inside Lean the extraction
`∀ x, ∃! y, R x y ↝ ∃ f, ∀ x, R x (f x)` is unique choice itself, at the
meta level. So the fork verdict "UniqueChoice holds" is not an
axiom-free Lean theorem about diagrams; it is exactly as strong as meta
UniqueChoice. The set-model discharge remains valid as external semantics
(ambient choice preserving internal functions, per the README condition),
but its price is now named.
- `fork_separation_of_uniqueChoice : UniqueChoice → UniqueChoiceFork ∧
  ¬EMFork ∧ ¬WLEMFork ∧ ¬BoolCompFork` — conditional separation stated
  without smuggling: in any host sound for this diagram semantics,
  UniqueChoice does not imply EM, WLEM, or BoolComp.

## Discharge table per principle (host applicability)

Hosts: **H1** corrected Lean 4.33.1 choice-free calculus (the intended
host; `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` per corrected_host);
**H2** Lean4Lean reference environment (`67f63b0c…`, 4.33.0-rc2 judgment);
**H3** fork diagram semantics; **H4** classical set interpretation
(Carneiro Lean 3 theory; Jech symmetric model `N`); **H5** classical
predicates with computably tracked data maps; **H6** historical Lean
4.33.0 executable.

| Principle | Holds | Fails | H1 status |
|---|---|---|---|
| EM | H4; H5 | H3 (PROVED here, `not_emFork`); independent in H2 (owned) | OPEN: unprovability needs H1→H2/H3 soundness transfer; irrefutability needs H1→H4 soundness |
| WLEM | H4; H5 | H3 (PROVED here); independent in H2 (owned) | OPEN, same two transfers |
| BoolComp | H4 (EM ∧ UniqueChoiceBool) | H3 (PROVED here, terminal classifier); H5 on `Nat` (owned) | OPEN: no H2 independence result owned for BoolComp; transfer also open |
| UniqueChoiceBool | H4; H3 as external set semantics, priced = meta UniqueChoiceBool (PROVED here) | H5 on `Nat` (owned) | OPEN: unprovability needs H1→H5 tracked soundness; irrefutability needs H1→H4 (or H3) soundness |
| UniqueChoice | H4 (graph is a set; separates from BinarySelection there, owned); H3 priced = meta UniqueChoice (PROVED here) | H5 (owned, Bool codomain already) | OPEN, same transfers as UniqueChoiceBool |

H6 discharges nothing: blanket soundness under `{propext, Quot.sound}` is
**refuted** for the 4.33.0 executable (closed proof of `False` reporting
only `propext`, per README/release notes — SUPPLIED citation, not
recomputed here). Any verdict quoted for "Lean core" must name 4.33.1+
corrected kernel or an abstract calculus, not 4.33.0.

## Atomized claims and evidence classes

| # | Claim | Class |
|---|---|---|
| 1 | `WeakBoolComp ↔ WLEM ∧ UniqueChoiceBool` | PROVED (kernel, axiom-free, both toolchains) |
| 2 | `EM → WeakBoolComp → BoolComp` | PROVED (axiom-free) |
| 3 | `¬EMFork`, `¬WLEMFork`, `¬BoolCompFork` for diagram semantics as defined | PROVED (axiom-free) |
| 4 | `UniqueChoiceFork ↔ UniqueChoice`; `UniqueChoiceBoolFork ↔ UniqueChoiceBool` | PROVED (axiom-free) |
| 5 | Conditional fork separation of UniqueChoice from EM/WLEM/BoolComp | PROVED (axiom-free, conditional as stated) |
| 6 | EM/WLEM independent in Lean4Lean reference environment with both object axioms | SUPPLIED (fork_soundness README, pinned above; not replayed here) |
| 7 | BoolComp/UniqueChoiceBool/UniqueChoice fail in tracked model on `Nat`; EM/WLEM hold there | SUPPLIED (README table + DER-16120 statement) |
| 8 | All five hold in classical set interpretation; UniqueChoice true, BinarySelection false in Jech symmetric model under Carneiro Lean 3 semantics | SUPPLIED (README; Jech §5.4/Thm 5.20 and Carneiro §6 as cited there) |
| 9 | 4.33.0 blanket soundness under permitted axiom policy is false; 4.33.1 replay checks 86 declarations | SUPPLIED (README) |
| 10 | Any of the five is unprovable/refutable/independent in H1 (corrected 4.33.1 choice-free calculus) | OPEN — exact missing Term below |
| 11 | DER-14102 source replay; atlas packet | OPEN/unobtained (original 429 fence; atlas tooling absent locally); node statement recovered in review |

No FINITELY CHECKED claim is made by the new artifact (DER-16120's census
is the finite check, SUPPLIED). No claim is REFUTED except the fork-internal
forms in #3 and H6 blanket soundness in #9 (SUPPLIED refutation).

## Boundary check

The weak-rung relation `true ↦ ¬¬p x`, `false ↦ ¬p x` is total at `x`
iff `¬p x ∨ ¬¬p x` — a WLEM instance, not less. Smallest failure:
`p = leftAtom` at the root, where neither `¬p` nor `¬¬p` is forced, so
the relation has no value at the root and UniqueChoiceBool cannot be
applied. This is exactly why the rung costs WLEM and why it stops short
of BoolComp (which would need `p ∨ ¬p` at the root, refuted by the same
atom). In the external classical truth-table interpretation, either terminal
leaf has a decided proposition and a Boolean classifier. This is not an
unconditional Lean proof of arbitrary predicate decidability or unique
choice at a leaf: the fibrewise graph-to-function extraction still has
the meta-level price identified in §3.

## What this does not establish

- Not DERIVED for OWE-200. No verdict for H1.
- The fork formalization is the diagram semantics, not the Lean4Lean
  reference judgment and not H1 syntax; `not_boolCompFork` does not give
  BoolComp independence in H2, where the published BoolComp formula would
  need its own environment/soundness argument (fork_soundness explicitly
  leaves BoolComp and both unique-choice schemata to "their respective
  full soundness arguments").
- `uniqueChoiceFork_iff` does not show meta UniqueChoice is provable or
  unprovable; it prices the diagram verdict. In particular it does not
  refute the README's set-semantic claim that UniqueChoice holds on fork
  diagrams — it identifies the ambient graph-to-function identification
  that claim spends.
- WeakBoolComp is not identified with DER-400's locatedness schema.
- Universe scope is `Type` (level zero) for meta principles and diagram
  carriers, matching the input statements; no claim at higher universes
  or for `Sort`-valued variants.

## Exact missing Term for full discharge

A soundness transfer for H1: every permitted corrected-4.33.1 derivation
(typed definitional equality, arbitrary permitted declaration streams
including generated recursors for arbitrary/nested inductives, structure
η, projections, quotient conversions; dependencies excluding
`Classical.choice`, admitting `propext`/`Quot.sound`) interpreted in the
separating model for the principle in question — fork (EM/WLEM/BoolComp
unprovability), tracked model (UniqueChoiceBool/UniqueChoice
unprovability), classical set model (irrefutability of all five). Owned
fragments (sort translation, 13-constructor `IsDefEq` induction on
explicit terms, record/telescope fragments, list/indexed/nested recursor
interpretations, constructor-rule transport) narrow but do not close the
native→reference completeness gap; corrected_host states the remaining
obligation as completeness of the translation for arbitrary permitted
native declarations, projections and conversions. Until that Term is
supplied, "priced" still means "equivalent to the named principle" for H1,
now with the weak rung and the fork unique-choice price added to the
ledger.

## Run receipt (verbatim, `receipt.txt`)

```
$ ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --version
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
$ ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean Owe200ForkPricing.lean
'Owe200Fork.weakBoolComp_iff' does not depend on any axioms
'Owe200Fork.boolComp_of_em_weakBoolComp' does not depend on any axioms
'Owe200Fork.not_emFork' does not depend on any axioms
'Owe200Fork.not_wlemFork' does not depend on any axioms
'Owe200Fork.not_boolCompFork' does not depend on any axioms
'Owe200Fork.uniqueChoiceFork_iff' does not depend on any axioms
'Owe200Fork.uniqueChoiceBoolFork_iff' does not depend on any axioms
'Owe200Fork.fork_separation_of_uniqueChoice' does not depend on any axioms
exit:0
$ ~/.elan/toolchains/leanprover--lean4---v4.33.0/bin/lean --version
Lean (version 4.33.0, x86_64-unknown-linux-gnu, commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)
$ ~/.elan/toolchains/leanprover--lean4---v4.33.0/bin/lean Owe200ForkPricing.lean
'Owe200Fork.weakBoolComp_iff' does not depend on any axioms
'Owe200Fork.boolComp_of_em_weakBoolComp' does not depend on any axioms
'Owe200Fork.not_emFork' does not depend on any axioms
'Owe200Fork.not_wlemFork' does not depend on any axioms
'Owe200Fork.not_boolCompFork' does not depend on any axioms
'Owe200Fork.uniqueChoiceFork_iff' does not depend on any axioms
'Owe200Fork.uniqueChoiceBoolFork_iff' does not depend on any axioms
'Owe200Fork.fork_separation_of_uniqueChoice' does not depend on any axioms
exit:0
```

Note: the 4.33.0 run checks these concrete declarations only; per #9 it
is not evidence of blanket 4.33.0 soundness. The 4.33.1 toolchain was not
present locally (`~/.elan` has 4.10.0, 4.33.0, 4.35.0).
