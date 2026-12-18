# DDC Reconstruction Zero — Discrete Deformation Calculus from Distinctions

**Status:** reconstruction draft, Slice C (paper/ledger). Not pushed.
**AuthorityEffect:** None.
**Intended destination:** `reconstruction/paper.md` inside the ANA-080-DDC
directory — see §0.1. This file does **not** overwrite the historical
`paper.md`.
**Companions:** `paper_claim_ledger.md` (claims `DDC-001`…),
`paper_change_log.md`, `check_repair_erasure.py` (finite control for
Theorem 1).

## 0. What this reconstruction is, and is not

This paper rebuilds the Discrete Deformation Calculus (DDC) **from zero**:
from distinctions between reports, with no other structure assumed. Three
things the historical ANA-080-DDC paper takes as starting furniture are
here **destinations, not primitives**:

1. **No container primitive.** There is no ambient space, carrier set, or
   manifold in which reports live. A finite presentation (a finite list of
   named reports and declared comparisons) is bookkeeping for stating
   claims, not a semantic container; nothing may be inferred from
   "membership" in it.
2. **No metric primitive.** There is no distance, norm, or magnitude.
   Stage 2 recovers only zero/nonzero verdicts for the two diagnostics
   `Φ1`, `Γ2`. Any number attached to them (`Φ1 = 3`, `Φ1 > 0` as a
   magnitude, monotonicity in a norm) is priced as a later Term
   (Stage 6), never read off the finite core.
3. **No cochain primitive.** There are no `C^0, C^1, C^2`, no `d0, d1`, no
   Hodge split at the start. Stage 5 must *construct* them from declared
   comparisons and declared faces and prove `d1 ∘ d0 = 0`; until then,
   cochain language is a destination label, not machinery available for
   proofs.

What is constructed here: **Stages 0–2** and one theorem (repair–erasure,
§3). What is not: **Stages 3–10** are stated as recovery obligations with
entry conditions, deliverables, and falsifiers (§7). A stage is recovered
only when its deliverable exists with its own witness; naming a stage
recovers nothing.

Nonclaims. This reconstruction does not prove that reality is discrete,
does not derive quantum mechanics, continuum physics, consciousness, or
semantic truth, and confers no authority: a tape is replay evidence, a
receipt is bounded verification data, `AuthorityEffect` remains `None`
at every stage. [SUPPLIED-HISTORICAL: these nonclaims are carried over
from the historical paper §0 and are retained verbatim in intent.]

### 0.1 Rename-trio note (custody)

At verified head `3deaf5d7` the historical ANA-080-DDC files had NOT
been renamed: only `discrete_deformation_calculus.md`,
`dda_trace_calculus_claim_ledger.md`, `dda_trace_calculus_change_log.md`
existed. This PR stages byte-identical renamed copies as
`paper.md` / `paper_claim_ledger.md` / `paper_change_log.md`
(SHA-256 verified against fetched historical bytes; see
RESERVOIR_INVENTORY.md). Old-name deletions and repo-wide inbound
search remain Jeremy's landing step (connector cannot delete); until
then both names coexist and neither is a shim. This trio is a
**reconstruction version** under `reconstruction/`:

```
atlas/papers/000_anomalon_cosmos/ANA-080-DDC/
  paper.md                  <- historical, untouched by this draft
  paper_claim_ledger.md     <- historical, untouched
  paper_change_log.md       <- historical, untouched
  reconstruction/
    paper.md                <- this file
    paper_claim_ledger.md
    paper_change_log.md
```

Overwriting the historical trio with this reconstruction would be removal
of its previous content, not a rename and not lossless compression: the
historical paper carries constructions (§§18–23 adapters, spectral
sequence, operads, FSM) that this draft deliberately does not reproduce,
only re-obligates. Retirement of any historical file is a separate
decision, gated on declaration-level coverage this draft does not claim.

### 0.2 Epistemic labels

Every substantive statement carries one label. A compound claim takes the
weakest label of its parts.

| Label | Meaning |
|---|---|
| `[DEFINITION]` | A term fixed by this paper. True by stipulation; refutable only as useless or inconsistent with later stages. |
| `[DERIVED-FINITE]` | Proved here, on finite presentations, exact arithmetic. Proof given or finite exhaustive control named. |
| `[DESTINATION]` | A target statement/shape the reconstruction must reach (e.g. the `Φ1`/`Γ2` trichotomy, the eight-letter alphabet). Stated so recovery can be checked against it; **not** yet constructed. |
| `[OBLIGATION]` | Work owed by a named stage, with a falsifier. Open until its deliverable exists. |
| `[TERM]` | A priced assumption needed for a lift beyond the finite core. Named, never smuggled. |
| `[SUPPLIED-HISTORICAL]` | Carried from the historical ANA-080-DDC paper/ledger or the Rust tape-rule owner. Asserted there; not re-verified here. |
| `[REFUTED-AS-STATED]` | A claim form shown false here, with the counterexample or proof. Retained so it is not re-asserted. |

Evidence classes are kept distinct: arithmetic sanity check, executable
construction witness, finite exhaustive verification, kernel-checked
theorem. This draft contains the first three at most; it contains **no**
kernel-checked theorem, and no claim below should be read as one.

## 1. Stage 0 — Distinctions, reports, demands

**Primitive data** `[DEFINITION]`. Stage 0 admits exactly:

- **Reports.** Named tokens. A report is whatever answers a demand; its
  internal nature is not specified and may not be used.
- **Demands.** Named questions a report can answer. A report is only ever
  evaluated against a declared demand; there is no demand-free equality
  of reports.
- **Verdicts.** For a declared demand `q` and two reports `x, y`, a
  verdict `q(x) = q(y)` or `q(x) ≠ q(y)`. A **distinction** is a pair
  `(x, y)` with verdict `≠` under some declared demand; a **collision**
  is a pair with verdict `=` under a report map while some demand
  separates them (below).

Finite presentations list finitely many reports, demands, and verdicts so
that claims can be stated and checked. The list is not a container: two
presentations that declare the same verdicts are the same Stage-0 object
however their lists are ordered or padded, and no report acquires
properties by sitting next to another in a list.

**Report maps and demand maps** `[DEFINITION]`. On a finite presentation,
a report map `p` assigns each presented report a value (itself a report
token); a demand map `q` assigns each presented report its answer to
demand `q`. Writing `p : X → V` is notation for the finite assignment
table, not an appeal to a function space or a containing set `X` with
structure. The only structure ever used is the kernel relation
`x ~p y ⟺ p(x) = p(y)`.

**The two-reports obstruction** `[DERIVED-FINITE, as a definition chase]`.
If `p(x) = p(y)` but `q(x) ≠ q(y)`, the pair `(p, q)` is obstructed at
`(x, y)`: the report says "same", the demand says "different". There are
exactly two shapes of resolution, and Stage 1 proves there is no third
within post-processing:

- **Refine the report** — replace `p` by a report that separates `x, y`
  (repair, §2); or
- **Change the world** — change the demand, the reports, or the declared
  comparisons so the difference no longer matters or is carried
  elsewhere (structure creation; priced, never free, §7 Stage 7).

Boundary check: if `q` separates no pair that `p` collapses, there is no
obstruction and nothing to repair; Stage 0 must not manufacture one.
What Stage 0 does not establish: any notion of distance between reports,
any topology, any probability, any semantics for the demand. Equality of
answers is a verdict, not a measurement.

## 2. Stage 1 — Repair versus erasure

**Erasure** `[DEFINITION]`. An erasure of `p` is any post-processing
`g ∘ p`: a new report computed from `p`'s output alone. Erasure can only
grow the kernel: `x ~p y` implies `x ~(g∘p) y`. Descent `D` in the
historical alphabet is erasure with a declared loss ledger (Stage 7);
bare erasure without a ledger is what the ledger requirement exists to
refuse.

**Repair** `[DEFINITION]`. A repair of `p` relative to demand `q` is a
report `p'` that (i) separates at least one `q`-separated pair `p`
collapsed, and (ii) is obtained from new distinctions (new verdicts, new
declared comparisons), not from `p`'s output alone. Clause (ii) is not
decorative: Theorem 1 shows a "repair" computed from `p`'s output alone
cannot exist, so any purported one is either erasure mislabelled or
smuggled new information that must be declared as context (`C`) or lift
(`Λ`) instead.

**`q`-compatibility** `[DEFINITION]`. `p` is `q`-compatible when
`p(x) = p(y)` implies `q(x) = q(y)` for all presented `x, y` — the
report collapses nothing the demand separates.

**Decoder** `[DEFINITION]`. A decoder for `(p, q)` is an assignment `d`
on `p`'s values with `q = d ∘ p` on the presentation: the demand is
recoverable from the report alone.

## 3. The repair–erasure theorem

**Theorem 1 (repair–erasure)** `[DERIVED-FINITE]`.
Let `p, q` be report and demand maps on a finite presentation.

1. **(No decoder through a collision.)** If `p(x) = p(y)` and
   `q(x) ≠ q(y)` for some presented `x, y`, no decoder for `(p, q)`
   exists.
2. **(Erasure cannot repair.)** For every post-processing `g`, no
   decoder for `(g ∘ p, q)` exists either. Post-processing an obstructed
   report — relabelling, thresholding, averaging, projecting, hashing —
   never repairs it.
3. **(Compatibility is exact.)** A decoder for `(p, q)` exists if and
   only if `p` is `q`-compatible. Hence a repair succeeds exactly when
   the refined report is `q`-compatible, and every successful repair
   separates every `q`-separated pair the original collapsed (it may
   separate more; separating more is context or lift, priced as such).

*Proof.* (1) If `q = d ∘ p` then `q(x) = d(p(x)) = d(p(y)) = q(y)`,
contradicting `q(x) ≠ q(y)`. (2) `g ∘ p` still collapses `x, y`:
`(g∘p)(x) = g(p(x)) = g(p(y)) = (g∘p)(y)`; apply (1). (3) Necessity is
(1) contraposed. Sufficiency: if `p` is `q`-compatible, define `d` on
each value `v` in the image of `p` by `d(v) = q(x)` for any presented
`x` with `p(x) = v`; compatibility makes the choice of `x` irrelevant,
and finiteness makes the table explicit. Values outside the image are
never queried; `d` there is arbitrary and carries no claim. ∎

*Boundary checks.* (a) Empty presentation: vacuously `q`-compatible,
decoder vacuous; Stage 1 asserts nothing about a bare empty *tape*
(that is a Stage-4 parser/typing question, §7, and historically a
Rust-owner rule, not paper semantics `[SUPPLIED-HISTORICAL]`).
(b) Singleton presentation: always compatible; no obstruction can be
manufactured from one report. (c) `q` constant: every `p` is
`q`-compatible; repair is never owed against a demand that separates
nothing. (d) Positive detection: `p = (0,0,1)`, `q = (0,1,1)` on three
reports is obstructed at the first pair and admits no decoder, while the
refinement `p' = (0,1,2)` is compatible and decodes — the theorem fires
in both directions.

*Finite control.* `check_repair_erasure.py` verifies (1)–(3) exhaustively
for all `729` pairs `(p, q)` of maps on a 3-report presentation with
3 values, including all `10,692` erasure cases `g ∘ p` over obstructed
pairs, plus the two boundary controls of (d). Exact integer arithmetic;
no floats. This is finite exhaustive verification of the instances at
`n = 3`, supporting — not replacing — the proof above.

*What Theorem 1 does not establish.* It does not say repair is always
possible (new distinctions may not exist or may cost more than budget —
that is refusal `M` territory), does not price repair, does not choose
among compatible refinements, and does not extend to infinite
presentations or approximate decoding. Approximate/statistical decoding
is a `[TERM]` (a declared error model), not a corollary: with an error
model the exact verdicts of Stage 0 are replaced, and the theorem must
be re-stated, not assumed to survive.

**Corollary (mislabelled repair is refutable)** `[REFUTED-AS-STATED]`.
The claim form "the obstruction was repaired by transforming the report
output" is false whenever the transform's input is only the obstructed
report. Any system exhibiting such a repair has either changed the
demand, added undeclared distinctions, or mislabelled erasure as repair.
This is the Stage-1 falsifier for the whole reconstruction: exhibit a
decoder through a genuine collision and Stages 0–1 fall.

## 4. Stage 2 — Declared comparisons; the two diagnostics as verdicts

Stage 2 adds exactly one piece of declared structure: **comparisons**.

**Declared comparison** `[DEFINITION]`. A comparison is a declared ordered
pair of reports `(x, y)` together with a declared **edge value**
`ω(x→y)` in an exact abelian group fixed by the presentation (default
`ℤ`; `ℚ` when rational values are declared). Edge values are exact;
floating-point edge values are refused at this stage. A **declared face**
is a declared cycle of comparisons `x₀→x₁→…→xₙ=x₀` whose closure is
demanded. Comparisons and faces exist only where declared: Stage 2 has
no complete graph, no ambient complex, and no face that nobody declared.
(This is the point at which a container would traditionally be smuggled
in as "the graph/complex"; the reconstruction refuses it — the declared
list *is* the structure, and undeclared pairs have no edge value, not a
zero edge value.)

**Exact repair of an edge assignment** `[DEFINITION]`. A potential is an
assignment `f` of exact values to presented reports. Its edge correction
is `f(y) − f(x)` on comparison `x→y`. An edge assignment `ω` is
**exactly repairable** when `ω(x→y) = f(y) − f(x)` for some potential
`f` on every declared comparison. This is Stage 1's repair notion one
level up: the potential is the new distinction data, the correction is
what repair can remove, and what remains is residual.

**The two diagnostics, as verdicts** `[DEFINITION]`:

- **`Γ2` verdict (closure).** For each declared face, the signed sum of
  `ω` around the face. `Γ2 = 0` means every declared face sum is `0`;
  `Γ2 ≠ 0` means some declared face fails to close. `Γ2` is a
  *local* defect: it is witnessed by a single declared face.
- **`Φ1` verdict (survivor).** `Φ1 = 0` means `ω` is exactly repairable
  (some potential removes all of it); `Φ1 ≠ 0` means no potential does —
  a residual survives every exact repair at this level. `Φ1` is a
  *global* verdict over the declared comparisons, witnessed by
  non-existence of a potential, equivalently (finite case) by a cycle
  sum that no potential can produce. [The equivalence "no potential ⟺
  some cycle sum ≠ 0" on a finite declared comparison set is
  `[DERIVED-FINITE]` by propagation along declared comparisons from a
  chosen root per connected piece; the propagation argument must be
  written out in the Stage-5 cochain recovery, where it becomes
  `ker d1 / im d0` bookkeeping. Until written, the cycle-sum form is
  `[DESTINATION]`, the potential form is the definition.]

Note what is absent: magnitudes. `Φ1` and `Γ2` here are zero/nonzero
verdicts. The historical paper's `Φ1 > 0`, `Γ2 > 0`, and norm-dependent
values (e.g. `ω=(1,1)` giving `Φ=2` in `ℓ¹` vs `√2` in `ℓ²`)
`[SUPPLIED-HISTORICAL]` require a declared observer/norm and belong to
Stage 6 as `[TERM]`-priced quantities. Any Stage-2 claim of the form
"`Φ1` decreased" is ill-typed; the Stage-2 form is "`Φ1 ≠ 0` became
`Φ1 = 0`", or it is refused.

**Relation between the verdicts** `[DERIVED-FINITE]`. If `ω` is exactly
repairable (`Φ1 = 0`), every face sum telescopes to `0`, so `Γ2 = 0`.
Contrapositive: `Γ2 ≠ 0` implies `Φ1 ≠ 0`. The converse fails: on a
declared 3-cycle with edge values `(1,1,1)` and no declared face, every
face sum (there are none) is `0`, so `Γ2 = 0`, but no potential exists
(the cycle sum is `3 ≠ 0`), so `Φ1 ≠ 0`. This is the finite core of the
historical "local-green/global-red" demo and of the exact
`(Φ1, Γ2)` licensing example `(3, 0)` `[SUPPLIED-HISTORICAL]` — with the
magnitude `3` demoted to a Stage-6 quantity and the verdict pair
`(≠0, 0)` retained at Stage 2. Declaring the 3-cycle as a face changes
the verdicts to `(≠0, ≠0)`: face declaration is context exposure (`C`),
and it can move a survivor into active closure failure. Verdicts are
relative to declared structure, always; an undeclared face witnesses
nothing.

## 5. Destination: the `Φ1`/`Γ2` trichotomy

`[DESTINATION]` The reconstruction must recover the historical diagnostic
trichotomy, in verdict form:

| Class | Verdicts | Routing destination |
|---|---|---|
| `ExactClass` | `Φ1 = 0`, `Γ2 = 0` | eligible for integration/terminalization within declared scope (`I`, then `T`) |
| `ActiveClosureFailure` | `Γ2 ≠ 0` (hence `Φ1 ≠ 0`) | exact repair at this level if a repairing potential for the failing face exists (`E`), else typed refusal (`M`) |
| `ClosedResidual` | `Φ1 ≠ 0`, `Γ2 = 0` | carry the residual explicitly (`R`), or request licensed context extension / lift (`Λ`); never silently integrate |

Three fences on the destination:

1. **Trichotomy by precedence.** The pair `(Φ1 ≠ 0, Γ2 ≠ 0)` is not a
   fourth class; it is `ActiveClosureFailure`, because closure must be
   repaired or refused before any survivor claim is meaningful. The
   trichotomy is exhaustive over verdict pairs only under this
   precedence rule, which is therefore part of the destination, not an
   afterthought. `[DEFINITION]` at Stage 2; that the historical routing
   respects it is `[SUPPLIED-HISTORICAL]`.
2. **Historical coordinate swap.** The historical paper §6 defines
   `ActiveClosureFailure: Γ2 > 0` and `ClosedResidual: Φ1 > 0, Γ2 = 0`,
   while its §23.1 FSM table swaps which coordinate is positive
   `[SUPPLIED-HISTORICAL]`. This reconstruction adopts the §6
   assignment (closure defect is `Γ2`, survivor is `Φ1`), consistent
   with §4 above. The §23.1 table must not be coded literally; Stage 4
   owes the corrected FSM.
3. **Axis split.** `DiagnosticClass ≠ RoutingTerminal ≠ ExtensionStatus
   ≠ AuthorityStatus` `[SUPPLIED-HISTORICAL]`, retained as a Stage-2
   invariant `[DEFINITION]`: a diagnostic class licenses at most a
   routing *request*; it is not a terminal, not an extension grant, and
   never an authority grant. `ExactClass` means "no defect witnessed
   within declared scope", not "true", not "globally correct".

What the trichotomy does not establish: that routing by it terminates,
that `E` can always close an active failure, that `Λ` is ever licensed,
or that the classes are stable under adding comparisons/faces (they are
not — §4's face-declaration example moves classes; stability claims need
Stage-6 detector adequacy).

## 6. Destination: the eight-letter alphabet

`[DESTINATION]` The historical alphabet `A = {E, R, C, I, Λ, D, M, T}`
`[SUPPLIED-HISTORICAL]` is not primitive here. Each letter is a *role*
that a stage must force into existence; the reconstruction is complete
only when every letter's role is derived from the stage that needs it,
with its witness and refusal conditions. Current derivation status:

| Letter | Role (historical name) | Forced by | Status here |
|---|---|---|---|
| `C` | Context Exposure — declare demand/comparisons/faces | Stage 0–2: verdicts exist only relative to declared structure | `[DERIVED-FINITE]` as a role: declaration is an act distinct from repair (it can create obstructions, §4) |
| `E` | Exact Repair — refine/eliminate residual under declared rules | Stage 1–2: repair vs erasure; potential correction | `[DERIVED-FINITE]` as a role (Thm 1); monotonicity in magnitude is Stage 6 |
| `R` | Residual Projection — carry unrepaired residual explicitly | Stage 2: `ClosedResidual` must go somewhere typed | `[DESTINATION]`: role forced, receipt form owed (Stage 3) |
| `M` | Typed Refusal — reject invalid/unwitnessed/out-of-budget | Stage 1: repair may be impossible/unaffordable; §3 corollary | `[DESTINATION]`: role forced, successor rules owed (Stage 4) |
| `Λ` | Structural Lift — extend distinction capacity under licence | Stage 2: survivor with `Γ2 = 0` cannot be repaired at this level | `[DESTINATION]`: licence conditions owed (Stage 7) |
| `D` | Descent — erasure with declared loss ledger | Stage 1: erasure defined; ledger requirement is the typing | `[DESTINATION]`: loss-ledger form owed (Stage 7) |
| `I` | Integration — append verified transition to ledger | Stage 3 receipts | `[OBLIGATION]` Stage 3/8 |
| `T` | Terminalization — close a trace under a routing terminal | Stage 3 tape composition | `[OBLIGATION]` Stage 3/4 |

Fences:

- **No ninth letter is derived, and completeness is not claimed.** That
  eight roles suffice for every transition is `[OBLIGATION]` (Stage 4/9),
  not a theorem of Stages 0–2. In particular there is no `P` letter;
  a `CP` tape is unparseable under this alphabet, and the refusal *name*
  `UnknownLetter` is a Rust-owner parser fact `[SUPPLIED-HISTORICAL]`,
  not paper semantics.
- **Letters are operation roles, not statuses.** Emitting `E` does not
  assert semantic truth; emitting `T` does not assert authority;
  `AuthorityEffect: None` attaches to every letter.
- **Successor rules are not Stage-2 facts.** "After `M` only `C, Λ, T`",
  "`T` absorbing", "empty tape refused" are, respectively, a Rust-owner
  refinement consonant with but not stated in the historical paper, a
  historical candidate law, and a Rust parser rule in tension with the
  historical identity tape `ε_s` `[SUPPLIED-HISTORICAL]`. Stage 4 must
  derive or explicitly adopt each, with provenance; none may be cited
  as derived from Stages 0–2.

## 7. Recovery stages 3–10: obligations

Each stage lists: entry condition (what must already exist), deliverable,
and falsifier (what refutes the stage's claim to be recovered). Until a
stage's deliverable exists with its witness, every claim depending on it
stays `[OBLIGATION]`/`[DESTINATION]` in the ledger. Stages are ordered
by dependency, not importance; a later stage may not borrow machinery
from an unrecovered earlier one.

### Stage 3 — Receipts, tapes, composition `[OBLIGATION]`

- *Entry:* Stages 0–2; letters as roles (§6).
- *Deliverable:* step-receipt schema (letter, before/after verdict state,
  diagnostic verdicts before/after, witness reference, refusal reason,
  `AuthorityEffect: None`); partial tape composition `τ₁ ; τ₂` defined
  iff output boundary matches input boundary and `τ₁` has not
  terminalized (archival wrapping excepted); replay checker that
  re-derives verdicts from receipts rather than trusting them.
- *Falsifier:* a receipt accepted by the checker whose verdicts do not
  re-derive; composition accepted across mismatched boundaries; a
  receipt schema field that mints authority from caller-asserted
  booleans.
- *Historical input:* receipt schema and composition rules
  `[SUPPLIED-HISTORICAL]` (historical §§5, 16); candidate normal forms
  `C·R·E·I·T`, `C·R·M·T`, `C·R·Λ·I·T`, `D·I·T` are fixtures to
  reproduce, not theorems.

### Stage 4 — Alphabet typing and the tape FSM `[OBLIGATION]`

- *Entry:* Stage 3.
- *Deliverable:* typed successor rules for all eight letters derived
  from role semantics or explicitly adopted with provenance (after-`M`
  set, `T` absorption, lift trigger, integration-requires-receipt,
  descent-requires-ledger); reconciliation of empty-tape refusal vs
  identity tape `ε_s`; corrected diagnostic FSM (fixing the historical
  §23.1 coordinate swap, §5 fence 2); intake refusals
  (`REFUSED_UNTYPED`, `REFUSED_UNGROUNDED_LOCUS`, `ADAPTER_INADEQUATE`)
  kept out of the in-tape alphabet.
- *Falsifier:* a tape accepted by the FSM that violates a role's refusal
  condition; an intake refusal appearing as an in-tape letter; successor
  rule cited as derived that was in fact adopted.
- *Historical input:* eight candidate runtime laws `[SUPPLIED-HISTORICAL]`
  (historical §7) — candidate until this stage types them.

### Stage 5 — Cochain recovery `[OBLIGATION]`

- *Entry:* Stage 2 declared comparisons/faces.
- *Deliverable:* construction of `C^0` (potentials), `C^1` (edge
  assignments), `C^2` (face assignments) *from* declared structure;
  `d0` as potential-to-correction, `d1` as face-sum; proof of
  `d1 ∘ d0 = 0` on finite declared structure; identification of `Φ1`
  verdict with `ker d1 / im d0` triviality and `Γ2` verdict with
  `d1 ω = 0`; the propagation equivalence fenced in §4. Hodge/Helmholtz
  split only with a declared inner product priced as `[TERM]` — the
  split is not finite-core free.
- *Falsifier:* a declared structure where constructed `d1 ∘ d0 ≠ 0`; a
  Hodge claim without a declared inner product; cochain objects used
  where no comparisons/faces were declared (adapter-conditionality
  violated).
- *Historical input:* cochain window and Hodge header
  `[SUPPLIED-HISTORICAL]` (historical §3, OE010-01), the latter
  `[INTERPRETIVE]` there and `[TERM]`-priced here.

### Stage 6 — Metric, observer, detector adequacy `[OBLIGATION]`

- *Entry:* Stage 5.
- *Deliverable:* declared observer/norm making `Φ1`, `Γ2` magnitudes
  well-defined exact quantities; exact-repair monotonicity (`E` does not
  increase protected magnitudes under declared detector scope, else
  `M`/`RequiresLift`); detector adequacy criteria (protected
  distinctions, positive/negative calibration, collapse tests: constant
  detector, empty carrier, acyclic collapse, shape-only verifier,
  all-green/all-open terminalizers); residual-progress guard
  (`ΔΦ > 0` or dropped structure ⇒ mandatory loss ledger, else `M`).
- *Falsifier:* a magnitude quoted without its norm; monotonicity claimed
  across a detector change; a collapse-test detector passing adequacy.
- *Historical input:* observer gauges, detector adequacy, progress guard
  `[SUPPLIED-HISTORICAL]` (historical §§15, 19, 23.3). Float magnitudes
  in historical worked examples are supplied values, to be recomputed
  exactly or fenced.

### Stage 7 — Lift, descent, deformation `[OBLIGATION]`

- *Entry:* Stages 4, 6.
- *Deliverable:* Licensed Context Extension (LCE) conditions under which
  `Λ` may fire (only from `ClosedResidual`/`DetectorInadequate`, never
  convenience); loss-ledger form for `D` and for any structure-dropping
  step; deformation admissibility for changing the comparison law
  itself (historical Maurer–Cartan form
  `d^{i+1}μ^i + μ^{i+1}d^i + μ^{i+1}μ^i = 0` `[SUPPLIED-HISTORICAL]`,
  to be re-derived against Stage-5 `d0, d1` or replaced); "change the
  world" resolutions from §1 priced here, never free.
- *Falsifier:* `Λ` fired from `ExactClass` or for convenience; `D`
  without ledger accepted; deformation executed with nonzero obstruction
  term.
- *Historical input:* LCE, loss ledger, Maurer–Cartan controller
  `[SUPPLIED-HISTORICAL]` (historical §§7, 16; OE010-05).

### Stage 8 — Integration and the authority boundary `[OBLIGATION]`

- *Entry:* Stages 3, 4.
- *Deliverable:* `I` semantics (append only with deterministic,
  machine-verifiable receipt; without one, route `M`); proof-shaped
  argument that no stage's machinery mints authority — every step and
  composed tape carries `AuthorityEffect: None`, and any external
  authority route is outside DDC and named as such; separation of
  evidence classes in receipts (shape-complete ≠ verified; verified
  requires an actual checker run on the exact payload).
- *Falsifier:* any reachable state with `AuthorityEffect ≠ None`; an `I`
  accepted on caller-asserted verification; hash equality treated as
  proof of payload equality.
- *Historical input:* authority rule and integration law
  `[SUPPLIED-HISTORICAL]` (historical §7; OE010-04).

### Stage 9 — Equivalence, normal forms, completeness `[OBLIGATION]`

- *Entry:* Stages 3, 4, 8.
- *Deliverable:* trace-equivalence definition (same terminal? same
  diagnostic effect? same receipts/loss ledger/carrier endpoint?) with
  the choice argued, not assumed; normal-form theorem or explicit
  refutation of universal normal form; alphabet-completeness argument
  (eight roles suffice) or a ninth-role counterexample; composition laws
  (associativity where defined, identity `ε_s` behaviour) proved on
  finite tapes.
- *Falsifier:* two tapes declared equivalent with different loss ledgers
  under a ledger-sensitive equivalence; a transition no letter types.
- *Historical input:* equivalence explicitly undefined, normal forms
  candidate `[SUPPLIED-HISTORICAL]` (historical §16). This stage is
  where the historical paper's own "not yet constructed" list
  (composition laws, equivalence/normal form, detector adequacy, lift
  minimality, universal completeness) is discharged or carried forward
  as open — not silently dropped.

### Stage 10 — Analytic and external lifts `[OBLIGATION]` / `[TERM]`

- *Entry:* Stages 5–9 for any lift that uses them.
- *Deliverable:* a Terms table in the finite-core style: each analytic
  or external claim (continuum limit, manifold, spectral-sequence skill
  extraction, colored operads, ZX adapter, observer-gauge physics
  readings) paired with the finite fact it lifts from and the exact
  Terms (regularity, limit, inner product, adapter laws) needed.
  Adapters remain fenced non-core until their laws are proved against
  Stage-5 machinery (e.g. ZX `d1 ∘ d0 = 0` under the type-offset `H` is
  an obligation, not an assertion).
- *Falsifier:* an analytic claim stated without its Terms row; an
  adapter result cited as core DDC; a supplied float value presented as
  recomputed.
- *Historical input:* §§18–23 constructions `[SUPPLIED-HISTORICAL]`,
  including body-only claims OE010-14…17 absent from the historical
  ledger — Stage 10 must ledger them or explicitly retire them, closing
  the historical ledger/body mismatch rather than inheriting it.

## 8. What Stages 0–2 establish, in one paragraph

From distinctions alone: obstruction is collision-versus-demand (§1);
erasure never repairs and repair is exactly `q`-compatible refinement
(Theorem 1); declared comparisons support two verdicts — closure `Γ2`
and survivor `Φ1` — with `Γ2 ≠ 0 ⇒ Φ1 ≠ 0` and a finite witness that
the converse fails (§4). The trichotomy (§5) and the alphabet (§6) are
destinations these stages force as *roles and routing shapes* but do not
complete; receipts, typing, cochains, metric, lift/descent licensing,
authority boundary, equivalence, and analytic lifts are Stages 3–10
obligations (§7). Nothing here is kernel-checked, nothing confers
authority, and every historical input is labelled supplied rather than
re-derived. The claim-by-claim record, with status per claim, is
`paper_claim_ledger.md`.

## Appendix R0 — Formalization receipt and diagnostic fence

`DDC.lean` (894 lines, 69 theorems, no imports, Lean v4.33.0 exit 0,
axioms subset of {propext, Quot.sound}, no sorryAx/Classical.choice)
and `ddc.py` (7,238 exact checks passed) formalize Stages 0–2 and
Repair–Erasure Indistinguishability: no classifier from the nullity
pair alone separates genuine repair from erasure
(`no_classifier_from_nullity_alone`, axiom-free); zero additional bits
provably insufficient, one receipt bit against the retained protected
demand sufficient (`receipt_distinguishes`). Return fidelity and
distinction preservation are separated by countermodels both ways.

Fence: the Lean/Python `phi1 = x+y+z`, `gamma2 = xy+yz+zx` triangle
diagnostics are reconstruction-local signed diagnostics, NOT the
historical `Phi1(r)=min_u ||r-d0 u||_1`, `Gamma2(r)=||d1 r||_1`.
Historical trichotomy recovery remains a Stage 5–6 obligation; the
names must be reconciled there, not identified here.
