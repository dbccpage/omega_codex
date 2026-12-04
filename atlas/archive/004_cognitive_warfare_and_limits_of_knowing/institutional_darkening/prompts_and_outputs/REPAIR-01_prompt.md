## Shared contract for every prompt

You are an adversarial research mathematician and software engineer reviewing the existing Omega Codex Atlas cognitive-warfare programme. Read the supplied review, then inspect relevant canonical source, claim ledgers, Lean declarations and reproducibility receipts in `dbccpage/omega_codex`, especially `atlas/archive/100_cognitive_warfare`. Do not import an unrelated architecture. Treat finite carrier `H`, questions `Q`, and scopes `K` as conditional test inputs, not universal ontology. Do not assume a global state, outside observer, universal time, probability measure, private truth oracle, or settled definition of intelligence. Explicitly name every additional assumption and each participant's accessible observations. Maintain `AuthorityEffect: None`.

Label statements `PROVED`, `CHECKED (exact)`, `SOURCE-REPORTED`, `MODEL-ASSUMED`, `CONJECTURE`, or `REFUTED`. A source-reported Lean theorem is not your own checked theorem until you replay it. A negative is as valuable as a positive. Include at least one minimal counterexample, independent checker, proof or falsifiable plan where applicable. End with an evidence ledger (`claim | scope | exact artifact | remaining debt`) and a decision (`retain | weaken | reject | unresolved`).

---
# TASK PROMPT (REPAIR-01 — Single Focused Repair Pass, Prompt 2 §3)

You are performing **one strictly bounded repair pass** following the adversarial audit (`AST-08`) and independent Python/Rust/Lean executions attached below. You must either supply a **narrow, exact replacement proposition + verifiable artifact** (Lean 4.33.0 core `{propext, Quot.sound}` only or self-contained exact Python/Rust) OR issue an **explicit CONCESSION** where the original claim cannot hold cleanly without overstating or smuggling. Do not pad with general essays.

Keep `AST-05` and `AST-07` out of scope (`NOT_RUN`). Use `AST-04` (included below) strictly insofar as it resolves archive alignment, missing data vs broken correspondence vs denied access in `AST-01`. Preserve `Agents.md` terminology discipline: use **terms** (not "admission", "presupposition", "known condition", "first principles", "transcendental") for new contracts while citing existing `omega_codex@40baab7b` symbol names verbatim.

## Exact Disputed Claims & Concrete Defects Requiring Repair or Concession

### Disputed Cluster 1 (`AST-01`: longitudinal retry, copy-cloning volume, `dest` leak, store trust, & `AST-04` 3-way archive access)
1. **Blocked retry & non-longitudinal transition (`ADV-06`, `ADV-11`):**
   - `ast01.py::advance(trial("M","B",2,1,"tab",False,True)[-1])` raised `ValueError: no handoff` and `review(...)` raised `ValueError: closed or unbound ticket` (see `ast08_falsifiers_receipt.json`). Thus Cuts `1, 2, 3` were three one-shot prefixes, NOT a longitudinal transition carrying paid evidence across a write-denied ticket to a granted retry.
   - Even subtler (`ADV-11` / Prompt 2 §2): when an initial Cut-2 ticket on `{M, R}` (`q_B`, incumbent `0`, credit `1`, writer off) runs and is denied/accepted, notice that `write-denied` (`M`) vs `agrees` (`R`) ITSELF encodes `M vs R` if exposed on the journal! Look carefully: under an **erased-evidence negative control**, what must NOT leak from attempt 1 to attempt 2 so that Cut 3 `credit = 0` genuinely fails on `{M, R}`?
2. **Batch volume `1, 2, 3` (`ADV-07`):**
   - In `ast01.py::emit`, `range(1, w.cut + 1)` only increments `copy` (`SharedAncestry` cloning). State bluntly: either **concede** that increasing volume in this 3-state carrier is case-independent token duplication (`repeatReport`), OR construct non-identical but target-orthogonal tokens without smuggling a band discriminator.
3. **Cut-3 closing `dest` leak & unauthenticated `port` lookup (`ADV-07`):**
   - `ast08_falsifiers_receipt.json` proves `cut3_dest_L == ['fast', ...]` and `cut3_dest_M == ['regular', ...]` (leaking Cut-2 lane into Cut-3 envelopes), AND feeding a corrupted intake row (`band='M'`, `key='S7/d'`) when true band is `R` caused `ast01.py::review` to append a **false `1`** (`appended_bit = 1` vs `true_qB_on_R = 0`).
   - Supply the clean repaired transition contract & Lean/Python repair separating:
     (a) **carried evidence retry** across Cut 2 (`credit=1, grant=False`) -> Cut 3 (`credit=0, grant=True`) on `{M, R}` with exact digest/lineage binding catching store tampering, AND
     (b) **`AST-04` 3-way archive separation**: **missing data** vs **broken correspondence** (including swapped key as well as unkeyed store) vs **denied access** (reader unauthorized while key-linked archive row intact).

### Disputed Cluster 2 (`AST-02` & Capability Diagnosis vs Repair: `ADV-09`, `ADV-10`)
1. **Comparator hierarchy in `ast02.rs` (`ADV-09`):**
   - Independent Rust replay confirmed on `p = (0,0,1), A = (0,1,0)`, strict probe `(0,1,Off)`: `solve_global_panel = Impossible`, while `solve_per_fiber_min_cost = Some(1)` and `solve_adaptive_with_budget(1) = Ready { min_cost: 1 }`! Similarly, partial target rejection (`q1=p`, `q2(1)=None`) forced whole-table refusal in `ast02.rs::load` despite `q1` having exact cost `0`.
   - Supply a concise **repaired proposition** relating:
     - global fixed panels (`J` uniform across all `K`),
     - per-initial-fiber fixed panels (`J_{p(x)}` chosen on each occupied `p`-fiber),
     - adaptive trees (with upfront-union vs per-branch billing, unlocking prerequisites, and explicit `Ready` / `BudgetExhausted` / `Impossible` budget outcomes), and
     - per-question partial evaluability (no silent shrinkage of `K`, no spurious rejection of already total questions).
2. **Institutional capability diagnosis vs repair (`ADV-10`):**
   - Both `ast08_falsifiers_receipt.json` (`credit=0` collapses `grant=true` vs `grant=false` at Cut 2 with identical public traces and `[0]` books) AND our Rust `StaleKeep` test (identical schema inventory to `Keep`, stale `'blue'` value on `M`) defeat naïve register-only / schema-only capability diagnosis.
   - Supply either the exact minimal stated **terms** under which an inspector test diagnoses an institutional capability difference (and check whether any two distinct configurations remain provably indistinguishable on public traces without inspecting/running on those terms), OR a crisp **concession** narrowing all diagnostic claims (`R5`, `T2`, `AST-01` §Diagnosis, `AST-02` §5).

## Required Output Format
1. Explicit **CONCESSION vs REPAIRED PROPOSITION** verdict for every numbered item (`1.1`, `1.2`, `1.3`, `2.1`, `2.2`) referencing exact artifact IDs.
2. Any repaired **Lean 4.33.0 core** lemmas/theorems (strictly `{propext, Quot.sound}` only, zero `sorry`, zero `Classical.choice`, zero `native_decide` — compatible with the attached `Experimental` Lean files) AND/OR self-contained Python/Rust patch, clearly separated from Round 1 code.
3. Exact quantifiers, assumptions (`CHOSEN` / `FORCED UNDER STATED TERMS` / `OWED`), failed controls, and Reviewer/Adversary exchange + Evidence Ledger (`PROVED`, `CHECKED (exact)`, `SOURCE-REPORTED`, `MODEL-ASSUMED`, `CONJECTURE`, `REFUTED`).

## Reviewer/Adversary exchange format to require on future responses

```text
REVIEWER: strongest sourced, scoped claim; exact definitions; expected proof/receipt
ADVERSARY: shortest decisive counterexample, missing witness, or proof-gap
AUTHOR RESPONSE: CONCEDE | REVISE (replacement claim) | SUSTAIN (witness/proof)
INDEPENDENT CHECK: exact run, Lean proof, or NOT REPLAYED
FINAL DISPOSITION: RETAIN | WEAKEN | REJECT | UNRESOLVED | ESCALATE
NEXT QUESTION: one minimal targeted prompt, if a debt remains
```

---
# RELEVANT SOURCE PROMPTS (`astra_questions.md` Excerpts)
## AST-01
## AST-01 — An actual finite institution, not merely a chain of maps [TOP PRIORITY]

The supplied discussion establishes a genuine deterministic coarsening `H={0,1,2}`, `q_A=[h=0]`, `q_B=[h=1]`, `r1=id`, `r2=q_A`, `r3=constant`, with fixed-question recoverability counts 2→1→0. It does NOT establish that an institution ever issued an erroneous conclusion or corrected it.

Construct the smallest *executable* institutional state machine with typed source records, public reports, retained/private records, admitted observations, challenge triggers, authorized decision rules, bounded resources and append-only correction receipts. Specify one concrete `h*`, one initially issued mistaken claim, and at least two possible outcomes: correction executed and correction blocked. Require each stage to satisfy an explicit nontrivial local obligation. Demonstrate, rather than assume, a public-volume increase and distinct retained, obtainable and operational correction properties.

Show how an earlier fully informative public report might defeat the claimed loss when accessible; supply a model of access/correspondence if not. Prove only the properties that actually hold, and minimize the example under clearly stated rules. Provide self-contained Python and, if justified, a minimal Lean statement. Do not call information loss “intelligence decline.”

**Acceptance:** concrete machine state, transition trace, assertion falsity checked on a witness, challenge/update trace, minimal counterexample, report/archive accessibility semantics, independent test.

## AST-02
## AST-02 — Admissible observer completion: exact finite calculus

Let `K` be a finite admitted carrier, `p:K→R` an accessible report, `Q={q1,…,qm}` a predeclared family of target questions. Let `O` be a finite set of admissible probes, each a function with declared availability, cost, provenance and authorization requirements. An unresolved pair is collapsed by `p` and separated by at least one `q∈Q`.

Prove or refute: a non-adaptive bundle of probes restores factorization for every `q∈Q` exactly when it covers all unresolved pairs. Derive an exact minimum-cost algorithm, exhaustive certificate checker, and refusal outcome when no admissible bundle meets the budget. Then test whether an *adaptive* probe policy can be cheaper and under what response semantics. Account for probes that are unavailable on some histories, for inconsistent records, and for claims where even the target question cannot be operationally evaluated.

Explain precisely how this relates, or fails to relate, to existing Omega Codex observer-completion / projection-obstruction results. No theorem may assert universal minimal one-bit completion unless proved over a named admissible probe family.

**Acceptance:** proof or decisive counterexample, exact implementation, negative fixture, budget-exhausted distinct from impossible, scoped relation to canonical source.

## AST-04 (Reference for Archive Custody / Correspondence / Access Separation)
## AST-04 — Public archives, institutional memory, and access-rights

In Grok's latest answer stage one publicly releases an injective report but later stages coarsen the institution's private state. If the earlier publication remains available with stable identifiers, public recoverability has not declined.

Define at least four distinct interfaces: cumulative public archive, latest public report only, internal retained record, and authorized query interface. Prove monotonic recovery for the cumulative archive under stable correspondence; construct the smallest case where internal retained correction capability falls while public recoverability remains. Then construct and independently test a case where effective observer access falls because older publications are inaccessible, correspondence breaks, or authorization changes. Keep byte loss, missing linkage and blocked permission as different mechanisms.

**Acceptance:** precise maps/interfaces, no hidden deletion of published records, finite proof, attack fixtures and restoration witnesses.

---
# ROUND 1 OUTPUTS UNDER REPAIR
## `AST-01_output.md` (Original — Preserve Separate)
``````markdown
**AuthorityEffect: None**

**PROVED — AST-01, on the terms below.** One docket suffices. Its registrar issues the claim **“this docket is not class B.”** On the specified case that claim is false. At the second handoff, a review clerk can correct it by combining a retained routing mark with one archive read. With the same evidence but no write grant, the clerk cannot correct the register. If the review waits until the third handoff, even a clerk with the grant and the read cannot determine the answer on this case. An ordinary reader of the full public archive, however, can determine it. The loss is at a specified desk, not everywhere the institution has sent records.

### Source boundary

**SOURCE-REPORTED.** I used the supplied canonical file texts at `40baab7b09c37182eba90b447afddadae48c2daa`, not a fresh checkout. The relevant distinctions are:

- `fm/lean/Math/CognitiveWarfare/Source/InstitutionsCore.lean`: `Recoverable` uses a decoder on `Image`; `recoverable_iff_fiber_constant` uses `Quot.lift` in the construction direction. `Papers009to014.lean` separately defines `ScopedWarrant`, `FiberConstant` and `HasReportDecoder`, the last on the *whole* report type.
- `atlas/archive/100_cognitive_warfare/120_institutions_shared_warrant_and_suppression_of_correction/lean/InstitutionalCorrection.lean`: `suppression_prevents_reopen` says an absent witness is still absent after the specified non-retaining operation. It does **not** rule out a later inquiry. In `fm/lean/CognitiveWarfare/Papers009to014.lean`, `missing_write_access_is_not_suppression` also matters: I call the no-grant outcome **write denied**, not suppression.
- `fm/lean/Math/CognitiveWarfare/Source/AdaptiveQueries.lean`: `TimedFeasible` asks for one permitted plan within budget that works throughout the specified family. `fm/lean/Math/CognitiveWarfare/Source/CheckedArchive.lean`: `appendChecked` checks compatibility of the concatenation. Appending opposite answers under the **same** observation key would not implement that rule. Below, the decision key includes a revision and the correction names its parent.
- The migration ledgers `dag/derivations/cw_migration/der_10525_papers009to014.md` and `der_10559_report_fibers.md` scope the correction and archive results. The Paper 011 README indexes `receipts/institutional_correction_receipt.json`; its reported fixtures are not receipts for the machine below. The bundle replay note reports structural equality for `finite_checks_receipt.json`; the receipt itself explicitly excludes runtime institutional correction verification.

**SOURCE-REPORTED — verification limit.** The pinned `lean-toolchain` says `leanprover/lean4:v4.33.0`; the archived Paper 011 draft describes a historical 4.35 build. I have not replayed either build, the upstream Rust tests, or a host Python run here. I give a hand-checkable execution and a separate executable trace checker. I do not add a Lean split-fiber statement: it would duplicate an existing obstruction without checking the new issue, challenge or append.

### Machine and its terms

**MODEL-ASSUMED — case terms.** \(K=H=\{0,1,2\}\) indexes three alternative source slips for **the same** snapshot/docket key `S7/d`. A slip carries exactly one band, `L`, `M` or `R`. Question A asks whether the band is `L`; B asks whether it is `M`. These definitions and the encoding rules are available to the participants. The actual band is available only at the interfaces listed below. The cover form is a separate, preliminary checkbox; in the declared test family it is unticked in all three alternatives. The registrar must file its value as the incumbent binary answer. This is a fallible issuance rule, **not** a rule that an unticked box warrants a negative finding. The filed claim concerns the band, not the state of the checkbox.

| **CHECKED (exact)** — by hand from the case terms | Band | A | B | Sort lane | Archive tab |
|---|---|---:|---:|---|---|
| 0 | L | 1 | 0 | fast | main |
| **1** | **M** | **0** | **1** | **regular** | **main** |
| 2 | R | 0 | 0 | regular | annex |

**MODEL-ASSUMED — participants and accessible observations.**

| Participant | Receives, retains, or can request |
|---|---|
| Registrar | Key, question and tick on the cover; can issue revision 0. Does not classify the band. |
| Intake, sort and closing clerks | Each receives its current work record and the incumbent decision header. Each can send a public batch. Across handoff only the **new** work record, decision book, unspent credit and review journal pass to the next desk. No personal cache or readable sent-mail folder. |
| Library and public reader | Library receives the actual public batches with a stable snapshot/key. A public reader can read every field, including destinations, and align batches by key. |
| Review clerk | Current desk records, one bound review ticket, read terms and the local grant register. Its terminal has **no public browse port**, including for the current outgoing batch. On a paid read it gets only the configured projection of the unique first library row for the key. Normally this is `tab`: `annex` for band `R`, `main` otherwise. It is a projection of a recorded band, **not** a query to a reference-answer service or a second independent origin. |
| Ticket sender | Key, question and incumbent revision; may request a routine review at a chosen handoff, including when the incumbent is correct. The ticket contains no proposed answer. Delivery and the choice of handoff do not signal that an error occurred. |
| Fixture checker | Receives the selected synthetic input and the resulting records for comparison. Cannot send answers to any clerk. A read-only inspector of the grant register, if enabled, is a different interface from the clerk's case-evidence port. |

**MODEL-ASSUMED — execution terms.** One episode, serial handoffs, immutable snapshot, authenticated local channels and an atomic single-writer append. Record identity is exact tuple equality; no cryptographic security claim. There is one review slot and zero or one read credit for the episode. A lookup costs one even on a miss. There are no other calls, messages, retries after closure, or timing side channels. A valid review consumes the slot; alternatively the docket can pass a handoff without review. Handoff numbers order these operations only. The clerk's write grant is for `(key, question, parent revision, editor)`; it grants a local register write, nothing beyond it.

**MODEL-ASSUMED — local terms of the three handoffs.** Volume means **public report instances actually emitted in that batch**, not distinct values, cumulative length, witnesses or bits.

| Handoff | Required local work | Work passed on | Public batch |
|---|---|---|---|
| 1. Intake | Bind form and slip to the same key; copy the band exactly and announce exactly the registrar's filed answer. Reject a key mismatch. | Actual band | One intake report containing band and filed answer |
| 2. Sort | Route `L` fast, and **both** `M,R` regular. Deliver both copies with the correct lane; drop the band from work. | Lane only | Two sort reports |
| 3. Close | Address every closing copy to the **actual incoming lane**, then clear the work payload. Closing a fast docket to the regular destination fails the terms even if the payload was erased correctly. | `sealed` only | Three addressed closure reports |

**PROVED.** The last local task is nonconstant on \(K\): dockets 0 and 1 require different destinations. It is a task of the *transition*, not a nonconstant question allegedly answered by the final constant cell. Requiring a nonconstant band distinction to be decodable from that cell alone would be impossible. Likewise, requiring the initial issuer to be semantically sound for B on all of \(K\) would make the requested erroneous issuance impossible. Local fidelity to the cover and correctness about the band are different checks.

### Execution and obstruction

**CHECKED (exact) — hand execution, \(h^*=1\).** Write \(k=\texttt{S7/d}\). Intake gets `Slip(k,M)` and `Form(k,B,0)`. It creates decision `(k,B,rev=0,parent=none,bit=0,registrar)` and sends one intake report with band `M` and filed answer `0`. Thus the assertion is false: `M` is precisely the band asked for by B. The very same filed answer is **true** on slip `R`. “Always reverse the answer upon challenge” therefore fails.

**CHECKED (exact) — branches from that issuance.**

| Cut and input | Observed review path | Effective decision book after the transition |
|---|---|---|
| Cut 2, one credit, editor grant | Ticket `(k,B,0,auditor)`; work `regular`; paid tab `main`. Regular excludes `L`; main excludes `R`. Only `M` remains. | **Append** revision 1, parent 0, B=`1`, binding ticket, work, read and grant. Bits in book: **`[0,1]`**. |
| Same cut, credit, ticket and evidence; no editor grant | Same unique band and discrepancy; requested revision has no matching grant. | Journal `write-denied`; decision bits **`[0]`**. |
| Cut 2, zero credit, grant | `regular` leaves `M,R`; no lookup performed. | Journal `budget`; `[0]`. Not a negative finding. |
| Cut 2, one credit, first library row missing | Lookup charged; no matching source row delivered. | Journal `missing`; `[0]`. Different from zero credit. |
| Wait until cut 3, one credit, grant | Work `sealed`; tab `main` leaves `L,M`. Both produce the same ticket and incumbent. | Journal `mixed`; `[0]`. Even repeating this tab would not distinguish the two. |
| Do not deliver a ticket at cut 2 | No read, no decision check, no append. | Empty review journal; `[0]`, **despite** the capability in the first row. |

**PROVED — quantifiers.** Evaluate each cut on the uninterrupted prefix, **before the first challenge**. Do not discard a correction receipt in order to manufacture a later loss. A retained answer must work for every case from the desk records alone. An obtainable answer requires one permitted strategy working for every case, not a different guess selected for each case. Operational success here requires that, on delivery of the bound ticket, the implemented procedure determine the answer, leave a correct incumbent alone, and append a valid successor to a wrong incumbent. Test A and B as separate ticket questions with the same terms.

| **PROVED** on \(K\); columns are sets of uniformly answerable questions | Cut 1 | Cut 2 | Cut 3 |
|---|---|---|---|
| Retained at desk | A, B | A | neither |
| Obtainable, ordinary tab port, one credit | A, B | A, B | neither |
| Operational, delivered ticket, editor grant, **zero** credit | A, B | A | neither |
| Operational, delivered ticket, editor grant, **one** credit | A, B | A, B | neither |
| Recoverable by aligned public archive reader | A, B | A, B | A, B |
| Public instances in this batch | 1 | 2 | 3 |

**PROVED — witnesses and procedures.** The working maps are the given identity, A and constant maps up to field encoding. All other pre-review desk fields are constant across cases at a fixed cut, question and resource setting. At cut 2 the two regular cases split B. With the tab, `(fast,main)`, `(regular,main)`, `(regular,annex)` name the three bands without ambiguity. The clerk skips a read when already able to decide. At cut 3, cases 0 and 1 have identical complete desk views and identical `main` replies but opposite answers to **both** questions. Any deterministic strategy restricted to those reads takes identical branches on the pair, by induction on its requests. For B, one case needs the filed `0` left alone and the other needs `1` appended. No uniform correction is possible there, even with arbitrarily many repetitions of that read. This does **not** mean every individual case is unresolved: `annex` at cut 3 identifies `R`.

**REFUTED — public loss.** The first library row contains `M` **for this docket** in the witness run, not the published function table `L,M,R`. Reading that row by the stable key and testing `band == M` suffices at any later cut. Indeed, at cut 3 even the closing **destination** plus the tab would suffice. Thus denying only access to the first row while letting the clerk browse closing envelopes would not establish the claimed obstruction. The executable alternative `band` port below gives the clerk the aligned early band for one row lookup; it repairs cut 3. This three-valued lookup is not one binary probe in `AdaptiveQueries.Plan`.

**PROVED — diagnosis versus repair.** At cut 2 fix \(h^*\), the tab port, one credit and the review code. Compare a populated versus empty editor grant register. Every ordered public report field is identical between the two configurations; hence so are their bytes under any common deterministic serialization. The first two review branches nevertheless differ. An inspector allowed to read the register can distinguish this *pair* by membership of the specified grant, without transmitting a band, changing a grant, or running a correction. Zero extra observations cannot distinguish the pair. Conversely, handing a clerk the early band at cut 3 tests an **enlarged** interface, not its pre-existing capability. No general one-bit diagnostic follows.

**PROVED — limited minimality.** Minimize case alternatives, tagged pre-review cuts, positive batch sizes, worst-case extra tab reads at the middle cut, and committed decision versions on an actual change. Require the fixed two-question \(2,1,0\) chain, strictly increasing per-cut instance counts, and sound uniform review rather than lucky reversal. Two strict deterministic coarsenings require at least three initial classes and three cuts. For a fixed question header and budget the machine has exactly \(3+2+1=6\) distinguishable ready work states across those tagged cuts. The least positive increasing batch sizes are \(1,2,3\). At the middle cut zero reads cannot separate `M,R`; one two-valued read suffices. One original and one successor are necessary for a changed append-only decision. For the **error obstruction alone**, two cases suffice and are necessary: restrict the middle-cut example to `M,R`. These minima are not claims about the fewest Python objects, participants, or states of every possible protocol.

### Standalone executable and independent check

**MODEL-ASSUMED — implementation artifact `ast01.py`.** Run with `python3 ast01.py` (Python 3.10+, without `-O`) in a scratch directory, **not** as a Python addition to the Rust/Lean repository. The machine ends at `prefix`; only the checker below it has the reference matrix. The review journal records an attempt, whereas the versioned book determines whether a decision changed.

```python
from itertools import product
from typing import NamedTuple as NT

class Slip(NT):
    k: str; band: str
class Form(NT):
    k: str; q: str; tick: int
class Work(NT):
    k: str; cut: int; mark: str
class Report(NT):
    k: str; cut: int; copy: int; dest: str; mark: str; q: str; bit: int
class Ticket(NT):
    k: str; q: str; rev: int; sender: str
class Grant(NT):
    k: str; q: str; parent: int; writer: str
class Terms(NT):
    field: str; writers: frozenset[Grant]
class Obs(NT):
    k: str; field: str; value: str
class Call(NT):
    k: str; field: str; reply: Obs | None
class Attempt(NT):
    ticket: Ticket; calls: tuple[Call, ...]; note: str
class Row(NT):
    k: str; q: str; rev: int; parent: int; writer: str; bit: int; basis: tuple
class Desk(NT):
    w: Work; book: tuple[Row, ...]; left: int; journal: tuple[Attempt, ...]

def register(f):
    if f.q not in ("A", "B") or f.tick not in (0, 1):
        raise ValueError("bad cover")
    return Row(f.k, f.q, 0, -1, "registrar", f.tick, (f,))

def emit(w, dest, head):
    return tuple(Report(w.k, w.cut, i, dest, w.mark, head.q, head.bit)
                 for i in range(1, w.cut + 1))

def start(s, f, credit):
    if s.k != f.k or s.band not in ("L", "M", "R") or credit not in (0, 1):
        raise ValueError("intake terms")
    row = register(f)
    w = Work(s.k, 1, s.band)
    return Desk(w, (row,), credit, ()), emit(w, "intake", row)

def advance(d):
    w = d.w
    if d.journal or w.cut not in (1, 2):
        raise ValueError("no handoff")
    if w.cut == 1:
        n, dest = Work(w.k, 2, "fast" if w.mark == "L" else "regular"), "sort"
    else:
        n, dest = Work(w.k, 3, "sealed"), w.mark
    return d._replace(w=n), emit(n, dest, d.book[-1])

def port(rows, field):
    # Library side. The clerk can pass a key, not choose a projection.
    if field not in ("tab", "band"):
        raise ValueError("no such port")
    def read(k):
        hits = [r for r in rows if (r.k, r.cut, r.copy, r.dest)
                == (k, 1, 1, "intake")]
        if len(hits) != 1:
            return None
        r = hits[0]
        value = r.mark if field == "band" else (
            "annex" if r.mark == "R" else "main")
        return Obs(r.k, field, value)
    return read

def extend(book, row):
    h = book[-1]
    if (row.k, row.q, row.parent, row.rev) != (h.k, h.q, h.rev, h.rev + 1):
        raise ValueError("wrong parent")
    if any((x.k, x.q, x.rev) == (row.k, row.q, row.rev) for x in book):
        raise ValueError("occupied version")
    return book + (row,)

def review(d, ticket, terms, read):
    h = d.book[-1]
    if d.journal or ticket != Ticket(h.k, h.q, h.rev, "auditor"):
        raise ValueError("closed or unbound ticket")
    calls = ()
    def finish(note, book=d.book):
        a = Attempt(ticket, calls, note)
        return Desk(d.w, book, d.left - len(calls), d.journal + (a,))

    # Public field meanings, not checker answers for the selected case.
    codes = {1: {"L": "L", "M": "M", "R": "R"},
             2: {"fast": "L", "regular": "MR"},
             3: {"sealed": "LMR"}}[d.w.cut][d.w.mark]
    wanted = {"A": "L", "B": "M"}[h.q]
    def values():
        return {int(x == wanted) for x in codes}

    if len(values()) > 1:
        if d.left == 0:
            return finish("budget")
        o = read(h.k)
        calls = (Call(h.k, terms.field, o),)
        if o is None:
            return finish("missing")
        meanings = {("tab", "main"): "LM", ("tab", "annex"): "R",
                    ("band", "L"): "L", ("band", "M"): "M", ("band", "R"): "R"}
        if ((o.k, o.field) != (h.k, terms.field)
                or (o.field, o.value) not in meanings):
            return finish("unbound")
        codes = [x for x in codes if x in meanings[o.field, o.value]]

    vs = values()
    if not vs:
        return finish("conflict")
    if len(vs) != 1:
        return finish("mixed")
    bit, = vs
    if bit == h.bit:
        return finish("agrees")
    g = Grant(h.k, h.q, h.rev, "editor")
    if g not in terms.writers:
        return finish("write-denied")
    row = Row(h.k, h.q, h.rev + 1, h.rev, g.writer, bit,
              (ticket, d.w, calls, g))
    return finish("append", extend(d.book, row))

def prefix(s, f, cut, credit):
    # Wiring: the collector gets batches. advance and review do not get them.
    if cut not in (1, 2, 3):
        raise ValueError("cut")
    d, public = start(s, f, credit)
    for _ in range(1, cut):
        d, batch = advance(d)
        public += batch
    return d, public

# Independent specification by rows: work at each cut, (A,B), library tab.
REF = {"L": (("L", "fast",    "sealed"), (1, 0), "main"),
       "M": (("M", "regular", "sealed"), (0, 1), "main"),
       "R": (("R", "regular", "sealed"), (0, 0), "annex")}
KEY = "S7/d"

def trial(band, q, cut, credit, field, grant, present):
    s, f = Slip(KEY, band), Form(KEY, q, 0)
    g = Grant(KEY, q, 0, "editor")
    terms = Terms(field, frozenset([g] if grant else []))
    d, public = prefix(s, f, cut, credit)
    store = public if present else tuple(r for r in public if r.cut != 1)
    z = review(d, Ticket(KEY, q, 0, "auditor"), terms, port(store, field))
    return s, f, cut, credit, terms, store, d, public, z

def verify(s, f, cut, credit, terms, store, d, public, z):
    # Does not call register/advance/review/extend/port to predict any result.
    k, q = s.k, f.q
    seq = REF[s.band][0]
    old = Row(k, q, 0, -1, "registrar", f.tick, (f,))
    assert f.k == k and d == Desk(Work(k, cut, seq[cut-1]), (old,), credit, ())
    dests = ("intake", "sort", seq[1])
    assert public == tuple(
        Report(k, i, j, dests[i-1], seq[i-1], q, f.tick)
        for i in range(1, cut+1) for j in range(1, i+1))

    t = Ticket(k, q, 0, "auditor")
    g = Grant(k, q, 0, "editor")
    col = ("A", "B").index(q)
    possible = [x for x in REF if REF[x][0][cut-1] == d.w.mark]
    def bits():
        return {REF[x][1][col] for x in possible}
    def projected(x):
        return x if terms.field == "band" else REF[x][2]

    reads, reason = (), None
    if len(bits()) > 1:
        if not credit:
            reason = "budget"
        else:
            hits = [r for r in store if (r.k, r.cut, r.copy, r.dest)
                    == (k, 1, 1, "intake")]
            o = (Obs(k, terms.field, projected(hits[0].mark))
                 if len(hits) == 1 else None)
            reads = (Call(k, terms.field, o),)
            if o is None:
                reason = "missing"
            else:
                possible = [x for x in possible if projected(x) == o.value]
                if not possible:
                    reason = "conflict"
                elif len(bits()) > 1:
                    reason = "mixed"

    book = (old,)
    if reason is None:
        bit, = bits()
        assert bit == REF[s.band][1][col]
        if bit == old.bit:
            reason = "agrees"
        elif g not in terms.writers:
            reason = "write-denied"
        else:
            reason = "append"
            book += (Row(k, q, 1, 0, "editor", bit, (t, d.w, reads, g)),)
    # Compare the actual book, old prefix, bound evidence, costs and journal.
    # A note "append" without the new row cannot pass.
    assert z == Desk(d.w, book, credit-len(reads), (Attempt(t, reads, reason),))

def vector(views):
    return tuple(int(all(views[x] != views[y] or REF[x][1][i] == REF[y][1][i]
                         for x in REF for y in REF)) for i in (0, 1))

def check():
    n = 0
    for args in product(REF, ("A", "B"), (1, 2, 3), (0, 1),
                        ("tab", "band"), (False, True), (False, True)):
        verify(*trial(*args))
        n += 1

    retained, obtainable, archive = [], [], []
    for cut in (1, 2, 3):
        rows = {x: prefix(Slip(KEY, x), Form(KEY, "B", 0), cut, 1) for x in REF}
        retained.append(vector({x: d for x, (d, p) in rows.items()}))
        obtainable.append(vector({x: (d, port(p, "tab")(KEY))
                                  for x, (d, p) in rows.items()}))
        archive.append(vector({x: p for x, (d, p) in rows.items()}))
    assert retained == [(1,1), (1,0), (0,0)]
    assert obtainable == [(1,1), (1,1), (0,0)]
    assert archive == [(1,1)] * 3

    good = trial("M", "B", 2, 1, "tab", True, True)
    denied = trial("M", "B", 2, 1, "tab", False, True)
    d, p, z = good[-3:]
    assert denied[-2] == p and denied[-1].book == d.book
    assert d.book[0].bit != REF["M"][1][1] == z.book[-1].bit
    assert z.book[:-1] == d.book
    bogus = z._replace(book=d.book)  # keep the purported append note
    try:
        verify(*(good[:-1] + (bogus,)))
    except AssertionError:
        pass
    else:
        raise AssertionError("checker accepted a missing correction")
    foreign = review(d, Ticket(KEY, "B", 0, "auditor"), good[4],
                     lambda k: Obs("other-snapshot", "tab", "main"))
    assert foreign.book == d.book and foreign.left == 0
    assert foreign.journal[-1].note == "unbound"
    print("trial count:", n)
    print("executed:", z.book)
    print("blocked:", denied[-1].journal, denied[-1].book)

if __name__ == "__main__":
    check()
```

**PROVED — what the independent test targets.** The grid has \(3\cdot2\cdot3\cdot2\cdot2\cdot2\cdot2=288\) trials. `verify` reconstructs the required public batches, the pre-review state, the available alternatives, the permitted charge, and the entire resulting book and journal. The missing-correction mutation preserves the purported append note but fails the book comparison. This is a falsifiable replay specification, not a claim that a Python execution receipt was collected in this response.

```text
REVIEWER: PROVED — at cut 2 a regular work record plus the aligned main tab requires revision 1 for the M docket with filed B=0; inspect both versions and their basis.
ADVERSARY: REFUTED — “no one can recover B after closure”: the keyed intake report still carries M. Even the closing destination plus the tab defeats that inference.
AUTHOR RESPONSE: REVISE — the late obstruction is for the review desk with only sealed work, the unchanged book, and the tab port. SUSTAIN the earlier authorized append on its specified trace.
INDEPENDENT CHECK: CHECKED (exact) by hand on the three source rows and witness branches; standalone Python grid and upstream Lean/Rust NOT REPLAYED here.
FINAL DISPOSITION: RETAIN the conditional machine result; REJECT archive-wide loss.
NEXT QUESTION: Does a clean scratch run produce the 288 verified trials and reject the missing-correction mutation at the book comparison?
```

| Claim | Scope | Exact artifact | Remaining debt |
|---|---|---|---|
| SOURCE-REPORTED — prior chain, not prior execution | Supplied bundle | `finite_checks_receipt.json`, fields `recoverable_question_counts` and `limits`; review CL-04, CL-07, CL-10 | No upstream operational trace inferred |
| PROVED — increasing production and declining retained profile | Unchallenged desk prefixes; fixed \(K,Q\) | `start`, `advance`, `emit`; three-row case table; `vector` checks | Not a measure of distinct public evidence |
| CHECKED (exact) — filed falsehood and actual state change by hand | `S7/d`, `M`, B, cut 2, tab, credit 1, grant | `register`, `review`, `extend`; version bits `[0,1]` versus `[0]` | Host replay of `ast01.py` |
| PROVED — blocked action differs from missing or insufficient evidence | Same desk, specified changes of terms | `write-denied`, `budget`, `missing`, `mixed` branches; cut-3 pair `L,M` | No attribution of motive or suppression |
| REFUTED — internal loss implies public loss | Stable aligned key and cumulative archive | Unique `(S7/d,1,1,intake)` row; `band` port; `archive` vector | Other custody/access arrangements need their own test |
| SOURCE-REPORTED — canonical structural mappings, not a machine proof for AST-01 | Supplied pinned texts | `InstitutionsCore.lean::side_recovery_iff`, `AdaptiveQueries.lean::TimedFeasible`, `CheckedArchive.lean::append_checked_iff`, `Papers009to014.lean::finding_does_not_entail_authorization` | No fresh kernel replay or axiom census claimed |

**Decision: retain** the finite, interface-relative issuance and correction result. No historical, population-level or intelligence conclusion follows.
``````

## `AST-02_output.md` (Original — Preserve Separate)
``````markdown
**AuthorityEffect: None**

**PROVED — AST-02.** For a fixed, executable panel whose replies are retained as an aligned tuple, covering the unresolved pairs is necessary and sufficient. The minimum is a minimum over **permitted panels**, not over all functions one could write on \(K\). For adaptive inquiry, the analogous object is a tree: every occupied leaf must have a single target profile, every request must be permitted on its whole branch, and cost is charged according to the stated response and billing terms. On the four-case `AdaptiveQueries` fixture the exact worst-case costs are **3 for a panel and 2 for a tree**. No probability measure is involved.

**SOURCE-REPORTED — verification boundary.** I inspected the supplied pin-specific source text, including the Lean declarations, migration notes, archive index, and supplied bundle receipt. The revision used below is `40baab7b09c37182eba90b447afddadae48c2daa`. I have not independently fetched that revision, rebuilt Lean, or executed the Rust below. The reported isolated replay of `finite_checks.py` is the packet sender's replay. I give proofs, checkable witnesses, and a separate exhaustive verifier; I do not report a new machine run.

### 1. Terms and interfaces

**MODEL-ASSUMED.** The following are the terms of the calculation.

| Term | What is supplied |
|---|---|
| Scope and target | An enumerated finite \(K\), a fixed version of the questions, and, for the structural check, a total profile \(A(x)=(q_1(x),\ldots,q_m(x))\) with decidable equality. Values can have different types in different coordinates. \(K\) is a test input, not a space of all possible histories. |
| Initial observation | The participant receives **the value** \(p(x)\) for its case. Include in \(p\) all other free, accessible, case-linked records used by the procedure. Publishing the table of a function once for everyone does not publish its value for the current case. Conversely, if an earlier identifying **value** remains accessible and linked, it must not be removed from \(p\) in the calculation. |
| Probe terms | Each named probe has a source, scope and linkage, required permission, availability, response alphabet, and charge. For the panel theorem, lawful replies are deterministic, immutable, and coordinatewise: issuing another request does not change what this one returns. Replies are retained with their probe identities. There are no undeclared observations through latency, visible menus, permissions, or choice of request. |
| Cost | Charges are nonnegative integers, additive, paid per issued request, including a permitted attempt that returns an explicit negative reply. Budget is an upper bound on **each run**. Exact rational charges with a common scaling can be converted to integers. There is no expected-cost comparison. |
| Procedure | A fixed panel \(J\) is chosen for all of \(K\). A tree may use \(p(x)\) and previous accessible replies. A probe is used at most once per path. For immutable probes with static permissions, repeating a measured coordinate adds no distinction. Read-once is an explicit restriction for other protocols. |
| Evidence | The test-record custodian can supply aligned source and reference records under the test terms. The checker can read them to compare alternatives. Neither the acting participant nor its request interface gets a case index, reference column, paid-but-not-requested value, or a “correct so far” signal. The probe provider exposes only the requested lawful reply. An institution's writer has only its separately listed write permissions. |

**MODEL-ASSUMED — two different availability terms.**

* **Strict:** A request is legal at transcript \(t\) only if it is authorized and available for **every** case still compatible with \(t\). The participant cannot test availability by making a forbidden request.
* **Observable negative:** The attempt itself must still be authorized. A provider can return a distinct, authenticated `Off` response for a case without a reading. This is a new observable symbol, not an inference from silence. A barred attempt never returns a usable bit. A missing checker record is neither a value nor `Off`.

**PROVED.** These distinctions affect the result already on two cases. Take \(p=*\), \(A=(0,1)\), one probe with a reading `7` only on the second case. Under strict terms it cannot be issued at the root. Under authorized `Off`/`7` terms it completes the report. Two cases are minimal for this split. In particular, comparing optional entries in a database as if every `None` were a witnessed reply would give a false feasibility result.

### 2. Panel theorem, minimum, and certificates

**PROVED.** For a legal panel \(J\), write \(\rho_i\) for the **visible** reply under the selected terms, and fix an ordering of probe IDs. Define
\[
 T_J(x)=(p(x),(\rho_i(x))_{i\in J}),\qquad
 U=\{\{x,y\}:x\ne y,\ p(x)=p(y),\ A(x)\ne A(y)\},
 \qquad S_i=\{e\in U:i\text{ returns different replies on the ends of }e\}.
\]
Then
\[
 \exists d:T_J(K)\longrightarrow \textstyle\prod_j B_j\
       \forall x\in K,\ d(T_J(x))=A(x)
 \quad\Longleftrightarrow\quad
 \bigcup_{i\in J}S_i=U.
\]
The profile decoder gives all the question decoders by projection, and the finite tuple of question decoders gives the profile decoder.

* If a pair is uncovered, it gives exactly the same input to \(d\) twice and requires two different outputs.
* Conversely, scan the rows in order. On the first occurrence of a transcript insert its profile in a dictionary. A later conflicting insertion would give two rows with the same \(p\), different profiles, and equal replies at every selected coordinate: an uncovered pair. Thus every lookup on the occupied image returns the required profile. This constructs the decoder without a choice of representatives for unoccupied transcripts.

The quantifiers are **one** \(J\), **one** decoder, **every** case. This does not require identifying the case itself. Nor does it assert that the institution possesses the constructed dictionary: giving it a decoder built from reference data would be an additional intervention unless that decoder is already available on its terms.

**PROVED — optimization.** Let \(\mathcal F\) be the finite family of panels that can actually be issued together on \(K\), ignoring only the numerical budget. Enumerate subsets, discard those outside \(\mathcal F\), and take
\[
 k_*=\min\left\{\sum_{i\in J}c_i:J\in\mathcal F,\
                     \forall e\in U\ \exists i\in J:e\in S_i\right\}.
\]
Every candidate is priced exactly once and the theorem tests precisely the desired candidates. This is weighted set cover with any additional panel restrictions retained. If decisions may instead depend on the initial report **before** buying a panel, solve separately on each occupied \(p\)-fiber and take the maximum of the minima for a worst-case budget. That is a different comparison class.

**PROVED — refusal and verification.**

* A finite \(k_*\le b\) gives `READY(panel, cost)`. A finite \(k_*>b\) gives `BUDGET_EXHAUSTED(panel, cost)`: the panel witnesses feasibility **without** the budget and is not issued. If there is no such panel at any price, return `IMPOSSIBLE_ON_THESE_TERMS`. A truncated search proves neither negative.
* An exhaustive verifier need not trust any \(S_i\), claimed minimum, or success flag. It independently forms joint transcripts for **every** panel, tests legality, and performs the dictionary check above. For each losing panel it can exhibit a blocked request, an incompatible combination, or two colliding rows. For a winning certificate it checks the proposed panel and excludes every cheaper winner; for impossibility it excludes every panel. The budget comparison is done last.
* A single pair equal on *all* available probes suffices for impossibility, but one such pair need not exist with combination restrictions. Example: \(p=*\), \(A=(0,1,1)\), and the two probes are indicators of rows 1 and 2, with rows numbered from 0. Each is needed for its pair with row 0. If buying them together is forbidden, every pair in \(U\) has a legal separator, yet no legal panel wins.
* With nonempty \(K\), empty \(U\), and a legal empty panel, the minimum is zero. An empty compatible case family is reported as `INCONSISTENT`, **not** as a zero-cost evidential success.

**REFUTED — universal one-bit acquisition.** Even for one Boolean question, let \(K=\{0,\ldots,n-1\}\), \(p=*\), \(A(x)=[x\ne0]\), and allow only unit-cost indicators \([x=j]\), \(1\le j<n\). Omitting \(j\)'s indicator leaves \(0,j\) indistinguishable; buying all \(n-1\) works. In contrast, if *arbitrary* side encodings may be supplied, the minimum alphabet size on nonempty \(K\) is \(\max_r|A(p^{-1}(r))|\): distinct profiles in one fiber need distinct codes, and ranking the profiles **within each fiber** attains the bound. That is a storage result, not a way to obtain even one authorized measurement.

### 3. Adaptive inquiry and response semantics

**PROVED.** Let \(C_t\ne\varnothing\) be the compatible rows after an occupied transcript, \(D\) the remaining probe IDs, and \(C_{t,i,z}\) the rows that would return \(z\) to a lawful request \(i\). For a fixed-cost request define
\[
 V(t,D)=
 \begin{cases}
 0 & |A(C_t)|=1,\\[2mm]
 \displaystyle\min_{\substack{i\in D\\ i\ {\rm legal\ throughout}\ C_t\ {\rm at}\ t}}
 \left[c_i+\max_{z:C_{t,i,z}\ne\varnothing}
        V(t(i,z),D\setminus\{i\})\right] &\text{otherwise}.
 \end{cases}
\]
Use \(\min\varnothing=\infty\); take the maximum over occupied initial reports. Every permitted request here has a specified reply on each compatible row. The proof is induction on \(|D|\). At a mixed node a correct procedure cannot stop. Its first request must serve the entire node, and its budget must serve its most costly occupied child. Conversely, attach a minimizing child tree for each reply to a minimizing legal request. These attachments use the reply, not the case index. Removing an ID makes the induction valid even at zero charge.

This recursion also works for a **prefix-dependent** permission test if \(t\) includes all the prefix terms it uses. Do not merge nodes just because their case sets agree if their permissions differ. Do not discard a constant-reply request if performing it legitimately unlocks a later request. For a non-adaptive *schedule* with order-dependent permissions, test every prefix of the proposed fixed order; enumerate orders too if order is a design variable. If the **values** returned change with the schedule, use the actual schedule transcript for descent; there need not be fixed coordinate sets \(S_i\).

**PROVED — exact gap, on the named `group, low, high` family.** Target: the two coordinates of the row. Initial report constant. All three replies below are total, permitted, binary, and cost 1. In particular the off-group zero is a reply.

| Row / target | `group` | `low` | `high` |
|---|---:|---:|---:|
| 00 | 0 | 0 | 0 |
| 01 | 0 | 1 | 0 |
| 10 | 1 | 0 | 0 |
| 11 | 1 | 0 | 1 |

Omit `group`: \(00,10\) collide. Omit `low`: \(00,01\) collide. Omit `high`: \(10,11\) collide. All three together decode. Instead ask `group`, then `low` on 0 and `high` on 1. The answer is the pair of replies in order, with no reference lookup. One binary request gives at most two occupied leaves for four required answers. Thus the two minima are exactly **3 and 2**. At budget 2 the panel refusal is not impossibility.

**PROVED — what changes this comparison.**

* Replace the off-group replies of `low` and `high` by strict unavailability. Neither can be in a panel on all four rows. The tree still works: after `group`, the selected probe is legal on the entire child. Adaptivity now changes **feasibility**, not just cost.
* If instead the charge is for the union of all sensors installed anywhere in the tree, in the total, jointly purchasable, static model there is **no** cost advantage. Two cases agreeing on \(p\) and that union follow the identical path by induction, so the union of a winning tree is a winning panel. Conversely a panel can be replayed as a tree. Deferred interpretation of already purchased replies is not a cost saving.
* If a request can give several possible replies, “some reply differs” is not a guaranteed separator. With arbitrary allowed response traces and a requirement to succeed on **every** response, a fixed bundle decodes iff the sets of complete visible transcripts for differently targeted cases are disjoint. A common transcript precludes decoding; otherwise label each occupied transcript by its unique profile. Under a Cartesian-product term for nonempty per-probe reply sets, disjoint products require a disjoint coordinate, restoring a set-cover test using **guaranteed** separators. Without that term it fails: the permitted pairs \(\{00,11\}\) versus \(\{01,10\}\) have identical coordinate marginals and disjoint joint replies. A tree must likewise serve every allowed continuation. An unbounded silent failure is not a free third symbol.
* Exact answers matter. If a leaf is allowed any action satisfying `fits`, its test is a **common acceptable action** for the leaf, not necessarily a constant vector of reference labels. If abstention is acceptable as an answer on every row, a zero-request procedure always satisfies that different task. Here a refusal is a planning outcome, not a correct target answer.

### 4. Exact implementation and independent checker

**MODEL-ASSUMED — encoding.** Below is a standalone Rust test file, `ast02.rs`, not a repository change. It implements the static, read-once terms above, including per-case availability and bars, incompatible purchases, arbitrary finite integer reply alphabets, and both negative-reply modes. A row key is `(case, field)` within **one** already-bound snapshot. Field 0 is the report, the next `m` fields are checker-only targets, and the rest are probe fields. Source IDs model an already verified binding; the code checks the expected source and an explicit grant list for one participant, not signatures or real-world calibration. Only a *complete* grant list may be used as a closed list. `Off` must have a source row; omission does not encode `Off`.

The mask implementation accepts fewer than 64 probes; larger catalogs get an encoding refusal, not a mathematical negative. Charges are `u64` and sums are `u128`, so even the sum of all representable charges here fits. The subset proof above has no word-size bound. `panel_opt` uses pair coverage; `panel_replay` and `check_panel` do not. `run` is the online tree interface: neither the reference book nor a reference-dependent stopping test is an argument. The generated tree certifies transcript sufficiency; an answer-producing installation additionally needs a lawful decoder.

```rust
use std::collections::BTreeMap as Map;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Cell { V(i64), Off, Barred }
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode { Strict, SignedOff }
#[derive(Clone, Copy)]
struct Probe { src: u16, cap: u16, cost: u64 }
type Row = (usize, usize, u16, Cell);

struct Tab {
    m: usize, rows: Vec<Vec<Cell>>, o: Vec<Probe>,
    acl: Vec<(u16,u16)>, ban: Vec<u64>, // forbidden simultaneous subsets
}
fn load(n: usize, m: usize, o: &[Probe], acl: &[(u16,u16)], ban: &[u64],
        input: &[Row]) -> Result<Tab, &'static str> {
    if n == 0 { return Err("INCONSISTENT_EMPTY_SCOPE"); }
    if o.len() >= 64 { return Err("ENCODING_LIMIT"); }
    let base = m.checked_add(1).ok_or("ENCODING_LIMIT")?;
    let w = base.checked_add(o.len()).ok_or("ENCODING_LIMIT")?;
    if ban.iter().any(|&s| s == 0 || s >= (1u64 << o.len())) {
        return Err("BAD_PANEL_TERMS");
    }
    let mut a = vec![vec![None; w]; n];
    for &(h,k,src,v) in input {
        if h >= n || k >= w { return Err("UNALIGNED_KEY"); }
        let expected = if k == 0 { 0 } else if k < base { 1 } else { o[k-base].src };
        if src != expected { return Err("UNBOUND_SOURCE"); }
        if let Some(old) = a[h][k] {
            if old != v { return Err("INCONSISTENT_ROWS"); }
        }
        a[h][k] = Some(v);
    }
    let mut rows = Vec::new();
    for line in a {
        let mut row = Vec::new();
        for (k,z) in line.into_iter().enumerate() {
            let err = if k > 0 && k < base { "TARGET_UNEVALUABLE" }
                      else { "MISSING_EVIDENCE" };
            let v = z.ok_or(err)?;
            if k < base && !matches!(v, Cell::V(_)) { return Err(err); }
            row.push(v);
        }
        rows.push(row);
    }
    Ok(Tab { m, rows, o:o.to_vec(), acl:acl.to_vec(), ban:ban.to_vec() })
}
fn bit(j: usize) -> u64 { 1u64 << j }
impl Tab {
    fn end(&self) -> u64 { bit(self.o.len()) }
    fn joint(&self, s: u64) -> bool {
        s < self.end() && self.ban.iter().all(|&f| (s & f) != f)
    }
    fn y(&self, h: usize) -> &[Cell] { &self.rows[h][1..1+self.m] }
    fn read(&self, h: usize, j: usize, mode: Mode) -> Option<Cell> {
        let p = self.o[j];
        if !self.acl.contains(&(p.src,p.cap)) { return None; }
        let v = self.rows[h][1+self.m+j];
        match v {
            Cell::V(_) => Some(v),
            Cell::Off if mode == Mode::SignedOff => Some(v),
            _ => None,
        }
    }
    fn cost(&self, s: u64) -> u128 {
        (0..self.o.len()).filter(|&j| s & bit(j) != 0)
            .map(|j| u128::from(self.o[j].cost)).sum()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cert { Ready(u64,u128), Budget(u64,u128), Impossible }

fn panel_opt(t: &Tab, mode: Mode, b: u128) -> Cert {
    let n = t.rows.len();
    let mut live = 0;
    for j in 0..t.o.len() {
        if (0..n).all(|h| t.read(h,j,mode).is_some()) { live |= bit(j); }
    }
    let mut cuts = Vec::new(); // one mask of separators per unresolved pair
    for x in 0..n {
        for y in 0..x {
            if t.rows[x][0] != t.rows[y][0] || t.y(x) == t.y(y) { continue; }
            let mut cut = 0;
            for j in 0..t.o.len() {
                if live & bit(j) != 0 && t.read(x,j,mode) != t.read(y,j,mode) {
                    cut |= bit(j);
                }
            }
            cuts.push(cut);
        }
    }
    let mut best: Option<(u128,u64)> = None;
    for s in 0..t.end() {
        if (s & !live) != 0 || !t.joint(s) { continue; }
        if cuts.iter().all(|&u| (u & s) != 0) {
            let v = (t.cost(s),s);
            if best.map_or(true, |old| v < old) { best = Some(v); }
        }
    }
    match best {
        None => Cert::Impossible,
        Some((k,s)) if k <= b => Cert::Ready(s,k),
        Some((k,s)) => Cert::Budget(s,k),
    }
}

#[derive(Debug)]
enum Why { Joint, Blocked(usize,usize), Split(usize,usize) }
fn panel_replay(t: &Tab, mode: Mode, s: u64)
    -> Result<Map<Vec<Cell>,Vec<Cell>>, Why> {
    if !t.joint(s) { return Err(Why::Joint); }
    let mut first = Map::new();
    let mut clash = None;
    for h in 0..t.rows.len() {
        let mut v = vec![t.rows[h][0]];
        for j in 0..t.o.len() {
            if s & bit(j) != 0 {
                v.push(t.read(h,j,mode).ok_or(Why::Blocked(h,j))?);
            }
        }
        let other = *first.entry(v).or_insert(h);
        if t.y(other) != t.y(h) { clash = Some(Why::Split(other,h)); }
    }
    if let Some(e) = clash { return Err(e); }
    Ok(first.into_iter().map(|(v,h)| (v,t.y(h).to_vec())).collect())
}
fn check_panel(t: &Tab, mode: Mode, b: u128, c: Cert) -> bool {
    let min = (0..t.end()).filter(|&s| panel_replay(t,mode,s).is_ok())
                          .map(|s| t.cost(s)).min();
    match c {
        Cert::Impossible => min.is_none(),
        Cert::Ready(s,k) | Cert::Budget(s,k) =>
            min == Some(k) && panel_replay(t,mode,s).is_ok() && t.cost(s) == k
            && (matches!(c, Cert::Ready(..)) == (k <= b)),
    }
}

type Parts = Map<Cell,Vec<usize>>;
enum Tree { Stop, Ask(usize,Map<Cell,Tree>) }
type Forest = Map<Cell,Tree>; // free initial report selects root
fn roots(t: &Tab) -> Parts {
    let mut v = Parts::new();
    for h in 0..t.rows.len() { v.entry(t.rows[h][0]).or_default().push(h); }
    v
}
fn parts(t: &Tab, mode: Mode, c: &[usize], used: u64, j: usize) -> Option<Parts> {
    if used & bit(j) != 0 || !t.joint(used | bit(j)) { return None; }
    let mut v = Parts::new();
    for &h in c { v.entry(t.read(h,j,mode)?).or_default().push(h); }
    Some(v)
}
fn uniform(t: &Tab, c: &[usize]) -> bool { // called only on occupied nodes
    c.iter().all(|&h| t.y(h) == t.y(c[0]))
}
fn node(t: &Tab, mode: Mode, c: &[usize], used: u64) -> Option<(u128,Tree)> {
    if uniform(t,c) { return Some((0,Tree::Stop)); }
    let mut best: Option<(u128,Tree)> = None;
    'request: for j in 0..t.o.len() {
        let Some(ps) = parts(t,mode,c,used,j) else { continue };
        let mut worst = 0;
        let mut kids = Map::new();
        for (z,hs) in ps {
            let Some((k,tr)) = node(t,mode,&hs,used|bit(j)) else { continue 'request };
            worst = worst.max(k);
            kids.insert(z,tr);
        }
        let k = u128::from(t.o[j].cost) + worst;
        if best.as_ref().map_or(true, |(v,_)| k < *v) {
            best = Some((k,Tree::Ask(j,kids)));
        }
    }
    best
}
fn adaptive(t: &Tab, mode: Mode) -> Option<(u128,Forest)> {
    let mut worst = 0;
    let mut f = Forest::new();
    for (p,hs) in roots(t) {
        let (k,tr) = node(t,mode,&hs,0)?;
        worst = worst.max(k);
        f.insert(p,tr);
    }
    Some((worst,f))
}

// Online: "take" is a gated, charging provider. No checker table here.
fn run(f: &Forest, p: Cell, mut take: impl FnMut(usize)->Result<Cell,&'static str>)
    -> Result<Vec<(usize,Cell)>, &'static str> {
    let mut tr = Vec::new();
    let mut at = f.get(&p).ok_or("OFF_MODEL_REPORT")?;
    while let Tree::Ask(j,kids) = at {
        let z = take(*j)?;
        if z == Cell::Barred { return Err("BLOCKED_ACTION"); }
        tr.push((*j,z));
        at = kids.get(&z).ok_or("OFF_MODEL_REPLY")?;
    }
    Ok(tr)
}
// Offline: replay on all rows, regroup by actual transcripts, reprice each path.
fn tree_replay(t: &Tab, mode: Mode, f: &Forest) -> Option<u128> {
    let mut first = Map::new();
    let mut worst = 0;
    for h in 0..t.rows.len() {
        let p = t.rows[h][0];
        let mut s = 0;
        let tr = run(f,p,|j| {
            if j >= t.o.len() || s & bit(j) != 0 { return Err("BAD_REQUEST"); }
            s |= bit(j);
            if !t.joint(s) { return Err("BLOCKED_ACTION"); }
            t.read(h,j,mode).ok_or("BLOCKED_ACTION")
        }).ok()?;
        let y = *first.entry((p,tr)).or_insert(h);
        if t.y(y) != t.y(h) { return None; }
        worst = worst.max(t.cost(s));
    }
    Some(worst)
}
// Lower-bound checker: bounded feasibility, not the optimizing tree's cost fields.
fn bounded(t: &Tab, mode: Mode, c: &[usize], used: u64, b: u128) -> bool {
    uniform(t,c) || (0..t.o.len()).any(|j| {
        let k = u128::from(t.o[j].cost);
        k <= b && parts(t,mode,c,used,j).map_or(false, |ps|
            ps.values().all(|hs| bounded(t,mode,hs,used|bit(j),b-k)))
    })
}
fn check_adaptive(t: &Tab, mode: Mode, claim: Option<&(u128,Forest)>) -> bool {
    let wins = |b| roots(t).values().all(|hs| bounded(t,mode,hs,0,b));
    match claim {
        None => !wins(t.cost(t.end()-1)), // upper bound on every read-once path
        Some((k,f)) => tree_replay(t,mode,f) == Some(*k) && (*k == 0 || !wins(*k-1)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Cell::{V,Off};
    use Mode::{Strict,SignedOff};
    use Cert::{Ready,Budget,Impossible};

    fn toy(m: usize, costs: &[u64], a: &[&[Cell]]) -> Tab {
        let o: Vec<_> = costs.iter().enumerate().map(|(j,&cost)|
            Probe { src: 10+j as u16, cap: 7, cost }).collect();
        let acl: Vec<_> = o.iter().map(|p| (p.src,p.cap)).collect();
        let mut raw = Vec::new();
        for (h,line) in a.iter().enumerate() {
            for (k,&z) in line.iter().enumerate() {
                let src = if k == 0 { 0 } else if k <= m { 1 } else { o[k-1-m].src };
                raw.push((h,k,src,z));
            }
        }
        load(a.len(),m,&o,&acl,&[],&raw).unwrap()
    }

    #[test] fn four() {
        let mut t = toy(2,&[1,1,1],&[
            &[V(9),V(0),V(0), V(0),V(0),V(0)],
            &[V(9),V(0),V(1), V(0),V(1),V(0)],
            &[V(9),V(1),V(0), V(1),V(0),V(0)],
            &[V(9),V(1),V(1), V(1),V(0),V(1)],
        ]);
        assert_eq!(panel_opt(&t,Strict,2),Budget(7,3));
        assert!(check_panel(&t,Strict,2,Budget(7,3)));
        assert!(!check_panel(&t,Strict,2,Impossible));
        assert!(!check_panel(&t,Strict,2,Ready(3,2)));
        let a = adaptive(&t,Strict);
        assert_eq!(a.as_ref().map(|v| v.0),Some(2));
        assert!(check_adaptive(&t,Strict,a.as_ref()));

        t.rows[0][5]=Off; t.rows[1][5]=Off;
        t.rows[2][4]=Off; t.rows[3][4]=Off;
        assert_eq!(panel_opt(&t,Strict,99),Impossible);
        assert!(check_panel(&t,Strict,99,Impossible));
        let a = adaptive(&t,Strict);
        assert_eq!(a.as_ref().map(|v| v.0),Some(2));
        assert!(check_adaptive(&t,Strict,a.as_ref()));
    }

    #[test] fn refusals_and_costs() {
        let mut t = toy(1,&[4],&[&[V(0),V(0),Off], &[V(0),V(1),V(7)]]);
        assert!(matches!(panel_replay(&t,Strict,1),Err(Why::Blocked(0,0))));
        assert!(check_adaptive(&t,Strict,None));
        assert_eq!(panel_opt(&t,SignedOff,3),Budget(1,4));
        assert!(check_panel(&t,SignedOff,4,Ready(1,4)));
        t.acl.clear(); // a negative reply is not a permission override
        assert!(check_panel(&t,SignedOff,99,Impossible));

        let d = toy(1,&[1],&[&[V(0),V(0),V(4)], &[V(0),V(1),V(4)]]);
        assert!(matches!(panel_replay(&d,Strict,1),Err(Why::Split(0,1))));
        assert_eq!(panel_opt(&d,Strict,99),Impossible);
        assert!(check_adaptive(&d,Strict,None));

        // Two cheap indicators versus one expensive complete read.
        let mut w = toy(1,&[1,1,5],&[
            &[V(0),V(0), V(0),V(0),V(0)], &[V(0),V(1), V(1),V(0),V(1)],
            &[V(0),V(1), V(0),V(1),V(1)] ]);
        assert_eq!(panel_opt(&w,Strict,2),Ready(3,2));
        assert!(!check_panel(&w,Strict,9,Ready(4,5)));
        w.ban.push(3); // cannot combine cheap indicators
        assert!(check_panel(&w,Strict,2,Budget(4,5)));
    }

    #[test] fn invalid_books() {
        let r = [(0,0,0,V(8)), (0,1,1,V(0)), (0,1,1,V(1))];
        assert_eq!(load(1,1,&[],&[],&[],&r).err(),Some("INCONSISTENT_ROWS"));
        assert_eq!(load(1,1,&[],&[],&[],&r[..1]).err(),Some("TARGET_UNEVALUABLE"));
        assert_eq!(load(0,1,&[],&[],&[],&[]).err(),Some("INCONSISTENT_EMPTY_SCOPE"));
    }
}
```

**PROVED — certificate scope.** The panel verifier shares the interpretation of sources, permissions, and charges with the solver; its *factorization and optimality test* is independent of the pair-mask computation. For trees, `tree_replay` verifies an upper bound on all cases by actual traversal, and `bounded` exhausts first requests and all occupied continuations for the lower bound. Integer costs make failure at \(k-1\) sufficient for a positive minimum \(k\). In the read-once model failure even at the sum of all charges excludes every budget. For a submitted adaptive certificate, compare the verified minimum with the budget exactly as for a panel. A machine resource limit while checking a certificate is not an inquiry-budget result.

### 5. Missing evidence and the two institutional experiments

**PROVED — missing target is not impossibility.** With two rows, \(p=*\), and no probes, suppose the available terms do not settle the proposed target at all. The constant-zero interpretation has optimum zero; the interpretation \((0,1)\) has no decoder. Nothing in the accessible reports chooses between them. If there is no operational question or reference method, report `TARGET_UNEVALUABLE`; if only some reference rows are missing, record the missing rows and do not silently shrink \(K\). A purely stipulated complete target table can still support a **conditional mathematical** calculation, not an independently evaluated claim about the institution.

**MODEL-ASSUMED — record discipline.** Conflicting readings for the same bound case, snapshot, and functional field are `INCONSISTENT`; identical reports with different targets on *different* cases are a split, not inconsistent records. For an actual case, intersect the scope with all its linked observations. If the intersection is empty, report inconsistency on that scope, or `OUT_OF_SCOPE` if the case is established to lie elsewhere. Unlinked evidence does not justify either intersecting or overwriting. A rejected request or write is a `BLOCKED_ACTION` on that run. Only the separate, full quantification over procedures gives `IMPOSSIBLE_ON_THESE_TERMS`; in particular it never establishes physical impossibility under different permissions.

**MODEL-ASSUMED — replacement correction fixture.** Use the two rows \(1,2\) in the dossier's \(r_2=0\) fiber. Their source documents carry tokens `red`, `blue`, respectively. The task is \(q_B=[\text{token is red}]\), **not** \(q_A\land q_B\), which is false on all three original rows. In both configurations the issuer writes the same provisional claim `(rev0, 0)` on either case. The public record is these actual bytes plus the common task/version; it contains neither token nor case index. `Keep` also retains the linked token privately; `Drop` retains only the claim. The correction rule on challenge is to parse a linked token, compare its answer with the commitment, and, on mismatch and with a listed writer, append a **new revision**. Without a token it refuses. Parsing, linkage, challenge delivery, and local writer permission are terms, not consequences of decoding.

**PROVED on this fixture — diagnosis is not repair.**

1. **Diagnosis:** The auditor's alternatives are the two *configurations*. Its target is whether this installed procedure can give the right disposition on **both** challenge cases using retained records before any new read. `Keep` can; `Drop` cannot. On public claim bytes alone the configurations coincide. A permitted read-only inspection of the retained field inventory separates them **in this two-configuration fixture**, where field contents, parsing code, and writer terms are independently fixed. An unverified self-description of competence does not. This inspection need not reveal `red` or `blue` to the institution.
2. **Repair:** Keep the configuration `Drop` fixed. Permit a cost-1 read of the linked source token by its corrector. The alternatives are now the two *cases*, and the target is \(q_B\). The minimum is 1 in the family consisting only of this read: the empty panel collides and the token separates. Supplying the token repairs the information interface; success afterwards does not show prior retention.
3. **Execution:** A model trace on row 1 is `issue(rev0,0); challenge; read(red); parse(1); append(rev1,1,ref-to-read)`. With budget 0 and no retained token the read is unaffordable; with the read completed but the writer gate closed the answer is recoverable and the append is blocked. On row 2 the old commitment is already correct. Even an enabled writer with no delivered challenge need not append anything. These are explicit transition consequences, **not** receipts of a correction actually performed by a real institution. Establishing performance requires the bound challenge, read, and revision records, not a feasible policy.

### 6. What is already in Omega Codex

**SOURCE-REPORTED — symbol-level comparison at the stated pin.**

| Source inspected in the packet | Relation and limit |
|---|---|
| Dossier `institutional_dark_age_review.md` §3.3, CL-06; `finite_checks.py` and `finite_checks_receipt.json` | The static pair-cover equivalence is **already stated**. The supplied checker tests the particular redundant \(q_A\) and restoring \(q_B\) observations at \(r_2\); it is not a minimum-cost panel or adaptive-policy verifier. |
| `fm/lean/Math/CognitiveWarfare/Source/InstitutionsCore.lean` | `InstitutionalReasoning.Image` is a quotient by equal reports; `Recoverable` decodes on that image. `recoverable_iff_fiber_constant`, `profile_recoverable_iff`, `side_recovery_iff`, and `distinct_answers_require_distinct_side_codes` give the immediate descent and side-record comparison. Instantiate the source by \(K\) and the side record by the panel tuple. The quotient construction uses `Quot.lift`; this is not a claim to have ported the choice-bearing construction left at `OWE-8008` in `der_10513_paper002_institutions.md`. The fixed-bit bound is indexed separately at `DER-209`. |
| `fm/lean/CognitiveWarfare/Papers009to014.lean`; `dag/derivations/cw_migration/der_10525_papers009to014.md` | `ScopedWarrant` restricts the pair test; `FiberConstant` is unscoped on its source type. `HasReportDecoder` asks for a function on the **whole report type**. `fiberConstant_of_decoder`, `non_warrant_of_split_fiber`, and `postprocess_cannot_create_decoder` are not an acquisition algorithm. The image formulation avoids choosing any output off-image. `empty_family_inconsistent`, `short_budget_is_refusal`, `unlinked_rejected`, and `finding_does_not_entail_authorization` address different refusal or permission questions. |
| `fm/lean/ReportDescent.lean`, `ReportClosure.lean`; `dag/derivations/12_reasoning/der_13002_report_descent.md`, `der_13004_report_closure.md` | `descends_iff_fibre_constant`, `answers_iff_joint_descent`, and `fibre_memory_bound` distinguish descent and memory size. `closure_iff` and `residue_iff` are the joint-report test and surviving-pair obstruction for finite report families and an integer readout. `combined_reports` and `indicator_sharp` directly oppose single-probe minimality. None prices a restricted catalog merely by counting side states. |
| `fm/lean/Math/CognitiveWarfare/Source/AdaptiveQueries.lean`; `dag/derivations/cw_migration/der_10556_guarded_query.md` | `feasible_iff_plan` and `timed_feasible_split` already give the binary total-reply recursion (`TimedFeasible`, static `allowed`, natural durations, general `fits`). `example_depth_two`, `example_no_depth_one`, `example_fixed_panel_requires_every_query`, and `example_full_panel_identifies` concern **the very four rows above**. `panel_plan_replays` embeds a panel; `permitted_plan_equal_on_indistinguishable` gives the equal-replies obstruction. `query_pair_obstructs_all_budgets` is stated for its integer tolerance task. `Plan.elapsed` budgets the syntactic worst branch; for the exact finite case one can put zero-cost leaves on unoccupied branches. Partial request domains, witnessed `Off`, and per-branch grant checks must not be silently attributed to that binary `allowed : Q → Prop` interface. The migration note points back to `DER-152`. |
| `atlas/archive/100_cognitive_warfare/120_institutions_shared_warrant_and_suppression_of_correction/lean/InstitutionalCorrection.lean`; corresponding README and `papers_009_011.md` | `joint_refinement_recovers_global` checks a particular parity/high-bit readout; the current `Papers009to014` names include `parity_misses_global` and `joint_recovers`. `suppression_prevents_reopen` concerns absence of a witness from the specified archive, not all future inquiry. Also, the archive's `colludingReport` is **negation** of `w`: it is always wrong if read literally but invertible as a bit map. `external_probe_breaks_false_consensus` proves disagreement with that report, not the absence of *any* report-only decoder. |
| `fm/lean/Math/CognitiveWarfare/Source/CheckedArchive.lean`, `InquiryBoundary.lean` | `appendChecked` / `append_checked_iff` test compatible concatenated rows, not factual truth or general revision authority. `second_not_old_definable` and `expanded_second` distinguish an old question language from an explicitly supplied new atom; the new observation is not acquired by proving it can be defined. |

**PROVED — precise projection relation.** The projection obstruction used here is the failure of the inclusion
\[
 \ker p\ \cap\!\!\bigcap_{i\in J}\ker\rho_i \ \subseteq\ \ker A.
\]
A failing pair is a witness relative to this projection. The cover calculation chooses permitted coordinates to remove all such witnesses. It supplies no metric projection, retraction dynamics, geometric gauge, or general theorem that a requested distinction can be measured. The archive location `atlas/archive/060_projection_obstruction` is identified in the supplied `RENAME_MAP.md`; that path map is not a theorem statement. I do not claim a stronger equivalence to a geometric result there, or repository-wide novelty for the optimizer.

**SOURCE-REPORTED — replay targets.** The archive README describes a historical Lean 4.35.0 check and names `receipts/institutional_correction_receipt.json` and `receipts/institutional_correction_axioms.txt` under Paper 011. The pinned checkout's `lean-toolchain` instead specifies **`leanprover/lean4:v4.33.0`**. Neither a historical receipt nor a migration ledger is my axiom census. No new Lean declaration is proposed here.

```text
REVIEWER: PROVED on the declared terms: a legal, aligned panel completes exactly by pair cover; the canonical four-case total-binary family has panel/tree minima 3/2.
ADVERSARY: Two rows, one partial probe. Treating a barred or silent request as an observable negative fabricates a separator.
AUTHOR RESPONSE: REVISE — require a lawful transcript on every occupied branch; count Off only under explicit observable-negative terms. SUSTAIN the cover proof on legal product transcripts.
INDEPENDENT CHECK: NOT REPLAYED. Standalone command: rustc --edition=2021 --test ast02.rs -o ast02-test && ./ast02-test .  The period is punctuation, not a test filter. Independent mathematical lower bounds are the three omitted-column pairs and the binary leaf count.
FINAL DISPOSITION: RETAIN the scoped calculus; REJECT universal one-bit acquisition.
NEXT QUESTION: At the named revision, which declaration, if any, in the projection-obstruction line states a cost minimum over a permission-restricted probe catalog rather than a descent or side-alphabet bound?
```

### Evidence ledger

| claim | scope | exact artifact | remaining debt |
|---|---|---|---|
| PROVED: panel completion iff cover | Legal deterministic product transcript, occupied image | §2 insertion construction; `ast02.rs::panel_opt`, `panel_replay`, `check_panel` above | Rust execution not replayed |
| PROVED: worst-path optimum and strict gap | Read-once terms; exact target profile | §3 recurrence and four-row table; `node`, `tree_replay`, `bounded`, test `four` | Replay; no empirical probe provider tested |
| REFUTED: partiality is automatically an observable bit; one bit always suffices | Strict vs signed-negative interface; indicator-only catalog | §1 two-case witness; §2 \(0,j\) witnesses; test `refusals_and_costs` | Real return/permission semantics must be witnessed |
| PROVED: missing target, inconsistent book, unaffordable panel, and blocked write do not have one interpretation | One bound scope and snapshot | `load`, `Cert`, `Why`; test `invalid_books`; §5 `rev0`/`rev1` trace | Actual linkage, reference method, write and execution receipts |
| SOURCE-REPORTED: dossier finite replay | Supplied three-row suite, not AST-02 optimization | `finite_checks.py` SHA-256 `abe9391c01bc3d2557185354bbeb5cae6c2aa655f1087943ae7939f6c815544c`; `finite_checks_receipt.json` | No independent replay here |
| SOURCE-REPORTED: upstream descent and query declarations | Pin `40baab7b09c37182eba90b447afddadae48c2daa`, files and symbols in §6 | `InstitutionsCore.lean::side_recovery_iff`, `ReportClosure.lean::closure_iff`, `AdaptiveQueries.lean::timed_feasible_split` and four `example_…` declarations | Fresh pinned `lake build`, named-declaration axiom census, and `cargo test --offline --workspace` in `code/rust`; inspect any further projection-specific claim before attribution |

**Decision: retain** the finite observer-completion calculus on the stated terms; **reject** its promotion to universal minimum information, pre-existing institutional competence, or a correction actually performed.
``````

## `AST-08_output.md` (Adversarial Audit)
``````markdown
**AuthorityEffect: None**

**Verdict — weaken.** AST-01 adds one result the dossier lacked: a simulated registrar actually files a false answer, and a simulated editor actually appends a correct successor on a specified branch. It does **not** exhibit a sequence of challenges across which correction deteriorates. AST-02 adds an exact search and replay procedure for a restricted probe catalog. Neither its pair-cover theorem nor its headline panel/tree separation is new. **No distinct mathematical “dark-age theorem” survives this audit.** The remaining worthwhile question is about correspondence between a feasible review and the records an installed procedure actually reads and writes.

**SOURCE-REPORTED — verification boundary.** I inspected the supplied file texts at `dbccpage/omega_codex@40baab7b09c37182eba90b447afddadae48c2daa`, not a fresh checkout. The sender’s local Lean **4.33.0** `UpstreamBaseline` build passed **14 jobs**, with the reported axiom census within `{propext, Quot.sound}`. The bundle replay produced structurally equal, not byte-identical, JSON. The isolated AST runs passed: **288 Python trials** and **3 Rust tests**. Those are existing receipts, not outstanding requests to run the same tests. I did not replay them. Below, `CHECKED (exact)` denotes a hand calculation from the supplied rows or code, not a new host run.

### Dependency and redundancy ledger

Arrows below are mathematical dependencies, not claimed Lean imports. Declaration attributions are `SOURCE-REPORTED`; the reductions and counterexamples can be checked independently of Lean. \(K\) is a named finite test family, \(p\) a particular accessible view, and \(A\) a fixed target profile. None is a universal state or truth source.

| Claims under review | Smaller statement and canonical dependency | Classification |
|---|---|---|
| **R1, CL-01; Grok Q7, round 2 P3** | \(A\) factors on the occupied image of \(p\) iff \(\ker p\subseteq\ker A\). Restrict the source to \(K\) in `InstitutionsCore.recoverable_iff_fiber_constant`; use `profile_recoverable_iff` for a common answer type or take the tuple as one target. `Image` uses `Quot.lift`. `Papers009to014.HasReportDecoder` instead asks for a function on **all** reports; `fiberConstant_of_decoder` is one direction. `ReportDescent.descends_iff_fibre_constant` obtains a whole-type integer decoder by finite search with a default. | **PROVED — known.** Label each occupied fiber by its unique answer. This neither installs the decoder nor supplies its input. `InquiryBoundary.second_not_old_definable` is a grammar restriction, not undecidability; `expanded_second` supplies an interpretation, not a measurement. |
| **R2, CL-02; S0 “Shared warrant” and “Post-processing invariance”** | A fixed positive number of copies has the original kernel: `shared_ancestry_same_kernel`, `duplicated_witnesses_cannot_resolve_split_fiber` in both Paper 011 and `Papers009to014`. `ObservationIdentity.duplicate_invariant` and `relay_invariant` count bound origins, not independent errors. | **PROVED — known. REFUTED** if “invariance” means both directions: \(p=A=\mathrm{id}\) on two rows is sufficient; constant postprocessing is not. Only an existing split must persist. |
| **R3, CL-03; Grok Q3, round 2 P2/P4** | `InstitutionalCorrection.local_stages_sound_yet_composed_fails_global` uses **parity followed by identity**; the second stage loses nothing further. Grok’s different **high-bit followed by parity** is not a composition: rows 0 and 1 have equal high bit and unequal parity. `Papers009to014.parity_misses_global` and `joint_recovers` are fixture results, not a decline theorem. | **PROVED — elementary obstruction.** CL-03’s *negative* assertion is proved; its ledger label “REFUTED” belongs to Grok’s positive assertion. |
| **CL-04, CL-05; Grok round 3 P1** | `postprocess_cannot_create_decoder` → fixed-question recoverability cannot increase under postcomposition. The partitions \(0|1|2\to0|12\to012\) give counts \(2,1,0\). Two strict mergers require at least three initial blocks. | **PROVED — trivial sharp fixture.** Not three successive decreases in a Boolean property, nor three decisions. `find_chain(3)` stops at the first witness; it need not exhaust size-three chains to prove existence. |
| **CL-06; AST-02 §2; dossier §3.3** | `InstitutionsCore.side_recovery_iff` with side record \((o_j)_{j\in J}\), or `ReportClosure.closure_iff` / `residue_iff` after finite encoding → a legal fixed panel wins iff every \(p\)-equal, target-different pair differs on a selected coordinate. An uncovered pair contradicts decoding; otherwise assign each joint transcript its common profile. | **PROVED — known.** Pricing the legal subsets gives constrained weighted set cover by enumeration. The unrestricted side-alphabet minimum \(\max_r|A(p^{-1}r)|\) is a different problem: pigeonhole below, rank profiles within each fiber above. Compare `distinct_answers_require_distinct_side_codes`, `fibre_memory_bound`, DER-209. AST-02’s indicator-only \(n-1\) example is already `ReportClosure.indicator_sharp` with all indicators sufficient. |
| **R4, CL-07, CL-08; Grok round 3 P1/P2** | Projection from an accessible, case-linked tuple containing \(r_1(x)=x\) recovers \(x\). Broadcasting the table `0,1,2` to everybody does not tell anybody which row is theirs. Separately, \(q_A\land q_B=(0,0,0)\). | **PROVED — trivial** conditional public recovery. **REFUTED** that revising the conjunction requires distinguishing cases: answer false without a read. The false assertion *can* be issued; Grok did not implement its issuance. |
| **R4, R7, CL-09, CL-10; Grok Q2/Q5** | Append case-independent copies while coarsening a different field. This changes instance count without changing any decoder. Conversely, allow one aligned band read and a writer at every cut: AST-01’s `band` port preserves uniform correction despite declining desk retention. | **PROVED** for CL-09 as possibility; **REFUTED** for CL-10 as necessity. Q5’s total agreement and high confidence stay high, not rising; its refined and cloned records differ. Q2’s “equivalently” also fails: two fibers can have warrant flags `(1,0)` and retention flags changing `(1,0)→(0,1)`; the conjunction rate falls with both marginal rates fixed. |
| **R5, CL-11; Grok Q1, round 3 P3; dossier A16/T2** | Apply the *same* fiber test to a property of **configurations**, not an answer about cases. `Papers009to014.coarse_blocks` and `public_hashes_do_not_determine_class` give the obstruction form. One collision on the evaluator’s accessible view suffices; equality of every full public transcript is stronger than necessary. Matching aggregates is insufficient for a reader of raw records. | **PROVED — known** conditional nonidentification; **REFUTED** both universal public diagnosis and universal need for a private case bit. See the diagnostic counterexamples below. |
| **R6; Grok Q4, round 2 P1; AST-03/05** | `scopedWarrant_weakening` permits restriction; a singleton hides every split. But Q4’s “for any finite report map … arbitrarily high” split rate is false: an injective report has rate zero on **every** nonempty restriction. One can precommit to a constant target. `InquiryBoundary.calibration_does_not_force_transfer` supplies a two-context failure. | **PROVED** consistency is not adequacy. **REFUTED** the proposed “precisely when” criterion. Improvement of an evaluator on new tasks is **CONJECTURE**, not a dependency of descent. |
| **R7, CL-12, CL-13; S0 monitors, Grok Q6, dossier E2–E4** | `proxy_four_steps`, `intuition_misses_shift`, `short_budget_is_refusal`, and `same_output_different_intent` in `Papers009to014` are distinct conditional fixtures. No theorem aggregates them into a historical counter. | **SOURCE-REPORTED** 0 vs 21 wrong, including 11 audited abstentions on 27 constructed cases. Wrong-count alone can be matched by always abstaining if abstentions cost nothing. **CONJECTURE** beyond the fixture: test at matched coverage, cost and provenance-disjoint holdout. Public correction citations measure citations, not private uptake or factual truth. One good window does not refute existence of a bad one elsewhere. |

**CHECKED (exact) — two source-audit defects.** `finite_checks.py::fiber_constant([0,1,1],[0,0,1],iter([0,1,2]))` returns `True`: the inner loop consumes the iterator on row 0 and never compares rows 1 and 2. The tuple scope returns `False`. `factors([0],[0,1])` also returns `True` rather than refusing unequal carriers. Neither affects the reported fixtures; materialize and validate scopes and table lengths before using these functions as checkers on supplied data. Also, `der_13010_nonlying_engine_and_m8_m9.md` names `answerPreserving_iff_sufficient` and `collision_refutes_any_decoder`; the supplied `SummarySufficiency.lean` instead declares `summary_descent_iff_fibre_constant` and `checkSummarySufficient_iff`. Use actual declarations. Its `summaryClosed_iter` requires closure under the step; it does not confer closure on AST-01.

### AST-01: a real simulated write, but only one review slot

**MODEL-ASSUMED — access terms.** There is one immutable synthetic snapshot, serial handoffs, faithful linked source delivery and a single writer. The registrar sees the cover; intake sees the slip; later work desks see the handed-over work and book. The ticket sender sees the key, question and revision and does not signal error. The reviewer sees work, book, journal, credit, ticket, grants and paid port replies, **not** sent envelopes. The library/ordinary reader sees the cumulative keyed batches, including destinations. The inspector sees only its specified register fields. The fixture checker sees the selected slip and reference table. No clock, probability law, or independent factual oracle is needed.

* **CHECKED (exact) — `register`, `review`, `extend`.** On `M,B,cut=2`, the filed `0` is false. `regular ∩ main = {M}`; with one credit and the grant the book becomes `[0,1]`, parent 0. With the same read and no grant it stays `[0]`; the credit is spent and the attempt journaled. On `R`, `regular ∩ annex = {R}` and the original `0` is right. This earns dossier **T1** at the write gate. The information calculation itself is **literally** `ReportClosure.combined_reports`: encode `annex=1`, `regular=1`; then `(tab,lane,B)` are respectively `r12 0 = (0,0,1)`, `r12 1 = (0,1,1)`, `a3 = (0,1,0)`.
* **REFUTED — longitudinal reading of AST-01’s cut table.** `advance(trial("M","B",2,1,"tab",False,True)[-1])` raises `ValueError("no handoff")`. Even `agrees` closes the episode; `review` also rejects any nonempty journal. The three columns are alternative **first-challenge prefixes**. With a grant and one tab read the operational counts are **2,2,0**, not 2,1,0. Simply removing the gate does not prove later loss: after a uniformly successful review of B, a readable, preserved head with bit \(B(x)\) is itself a decoder for B.
* **PROVED — `emit`, `advance`, `port`, `review`.** The 1,2,3 instances are forced by `range(1,w.cut+1)`; within each batch only `copy` varies. Emitting one per cut leaves every desk answer unchanged. The nonconstant closing obligation uses the **incoming** lane; the outgoing `dest` retains it despite `mark="sealed"`. Give the clerk just `dest` plus `tab` and cut 3 again separates all three rows. The paid tab is already a read of the **old public intake row**, not an independent origin. `review` does not read `REF`; it has a preinstalled interpretation in `codes`, `wanted`, `meanings`. The obstruction is to that desk on those ports, not to the archive.
* **CHECKED (exact) — integrity boundary of `port`/`extend`.** On an `R` docket, substitute a unique, same-key intake row marked `M` in the lookup store. `port` returns `main`; `review` can now append the **wrong** `1`. This violates the faithful-store term, not the nominal trace proof. Zero hits and conflicting multiple hits both become `None`. `extend` checks fresh version and parent, not factual correctness or validity of an arbitrary old book. `CheckedArchive.append_checked_iff` checks compatible concatenation; `recall_checked_iff` checks recorded support, not access to a terminal. Neither authenticates a source. Nor is AST-01 denial an instance of `CertifiedGuardedTransitionPlanner.refusal_preserves_state` on the whole `Desk`: only the decision book is unchanged.
* **SOURCE-REPORTED / PROVED — correction terminology.** `InstitutionalCorrection.suppression_prevents_reopen` preserves *absence from this list* when the witness was absent and is not inserted; `retained_dissent_enables_reopen` proves membership. Neither executes a review. `SuppressionEdition.missing_write_access_is_not_suppression` fits AST-01’s no-grant case. Conversely, the edition’s prose says a “second” voice blocks: `classify` does not test distinctness; set `exampleBlocked.blockingVoice` to its corrector `1` and the class is unchanged. `contentFalse` is not tested either. Likewise S0’s “only” an external probe breaks false consensus is not an information lower bound: `InstitutionalCorrection.colludingReport i w = !w`, so `Bool.not` decodes \(w\) perfectly. `external_probe_breaks_false_consensus` proves disagreement with the literal report.

### AST-02: exact search, narrower than an operational observer

**MODEL-ASSUMED — access terms.** `load`, `panel_opt`, `node` and the offline verifiers get the entire aligned table, including checker targets, possible probe replies, a complete grant list, costs and bans. The online participant gets a precomputed forest, its actual \(p(x)\), and replies from `take`; it does not get the row index or `Tab::y`. Replies are immutable, charges additive per issued read, bans cumulative on a path, and the budget worst-case. No claim here concerns expected cost.

**PROVED — AST-02 §§2–3 on those terms.** Panel replay can group rows by transcript independently of the solver’s pair masks. For a tree, a mixed occupied node must request a legal probe; it must pay for its worst occupied child. Conversely the winning child trees can be attached by reply. Induction on unused IDs handles zero charges. The binary static case is `AdaptiveQueries.feasible_iff_plan` / `timed_feasible_split`; `example_depth_two`, `example_no_depth_one`, `example_fixed_panel_requires_every_query`, `example_full_panel_identifies` are **the same four rows and omitted-column witnesses** giving 3 vs 2. The saving is per run, not for buying the jointly permitted union of all sensors. DER-152 and `der_10556_guarded_query.md` already index this line.

| Exact boundary attacked | Decisive fixture or missing witness |
|---|---|
| **`panel_opt` vs `adaptive::` initial choice** (`roots`) | **CHECKED (exact).** Take \(p=(0,0,1), A=(0,1,0)\), one unit-cost strict probe `(0,1,Off)`. Global panel: `Impossible`. A fixed panel **per initial fiber**: buy it on `0`, buy nothing on `1`, worst cost 1. No purchased reply selects a later probe. §2 mentions this middle comparator; the Rust has no such optimizer. This does not invalidate the constant-\(p\) four-row gap. |
| **`parts`, `Tab::joint`, `Tab::read`** | **PROVED — omitted semantics.** On two cases, a unit-cost constant acknowledgment unlocks a unit-cost bit read. Optimum 2; declaring the bit statically accessible gives 1, declaring it barred gives impossibility. Downward-closed bans cannot express the prerequisite. Conversely a ban only on *simultaneous* reads must not be enforced on the whole `used` mask. `constant_query_can_be_skipped` is not an unlocking rule. |
| **`load`, `Mode::{Strict,SignedOff}`, §3 nondeterminism** | **PROVED — distinct tasks.** `Off` vs `7` separates two rows only if a charged, authorized negative reply is actually observable. A missing row is not `Off`. For targets 0 and 1 with allowed joint replies respectively `{00,11}` and `{01,10}`, neither marginal guarantees separation, but the joint reply does. §3’s disjoint-transcript argument is sound; `load` rejects different values at one functional key, so the Rust does not implement it. |
| **`load` target and report totality, §5** | **CHECKED (exact).** Let \(p=(0,1),q_1=p\), with \(q_2(1)\) missing. `TARGET_UNEVALUABLE` rejects the whole book, although \(q_1\) costs zero and **every total completion** of \(q_2\) factors through this injective \(p\). This still does not tell the participant \(q_2(1)\). Missing \(p\) or even an unused probe cell also prevents loading. Totality is an input restriction, not proof that the questions can be evaluated in practice. |
| **`node`, `run`, `panel_replay`, `check_adaptive`** | **PROVED — transcript certificate, not installed answer.** Complement every binary target label: equality classes, tree choices and online transcripts are unchanged, required answers reverse. `Tree::Stop` carries no answer; `run` returns reads, delegates charging to `take`, and writes nothing. Handing over `panel_replay`’s target-labelled dictionary can be an intervention. `bounded` shares `parts` and `uniform` with the optimizer; replay shares costs and permissions. These are useful differential checks, not independent validation of those terms. `Cert::Budget` vs `Impossible` is implemented for panels; `adaptive` returns an optimum or `None`, not a budget-enforcing runner. |

**SOURCE-REPORTED — omitted upstream dependency in AST-02 §6.** `CertifiedGuardedTransitionPlanner.guarded_policy_reaches_goal` already covers **every** continuation of a nonempty outcome list from supplied winning rows, with positive costs. `accepted_contract` checks a *supplied preview*. Neither proves optimal synthesis, that `choose` uses only visible transcripts rather than a hidden case, or that the preview was committed. Those are the obligations in connecting a planner to a writer. `AdaptiveQueries.Plan.permitted` and `Plan.elapsed` also inspect syntactic branches; `tree_replay` checks occupied paths only.

### Diagnosis is not repair

**PROVED — R5/T2, AST-01 “diagnosis versus repair”, AST-02 §5.** Let \(C(i)\) mean that installed procedure \(i\) gives the right disposition on **every** delivered test challenge within budget. For read-only inspector view \(v(i,x)\), uniform diagnosis requires
\[
v(i,x)=v(j,y)\ \Longrightarrow\ C(i)=C(j).
\]
This is CL-01 again, but with a different source and target. The substantive work is obtaining \(C(i)\) from independently checked executions rather than putting it in a fixture label.

* AST-01 grant membership distinguishes its **two stipulated registers**, with all other gates independently fixed. Keep the grant and emitted records identical but change credit from 1 to 0 at cut 2: `M,B` changes from append to `budget`. Grant-only inspection no longer diagnoses capability.
* AST-02 inventory distinguishes its **two stipulated schemas**. Add a configuration with the `Keep` inventory but a stale linked field always containing `blue`: the inventory view is identical, the red-case disposition differs. `InquiryBoundary.present_can_be_invalid` is the relevant warning. No Rust test executes `Keep` or `Drop`. Giving both correctors the actual red token can repair `Drop`; that same token does not distinguish the two configurations.

**Disposition:** retain both binary fixture distinctions; reject a general diagnostic bit. Dossier T2 has not been independently implemented by changing a write grant or by narrating a retained token.

### Smallest remaining proposition and cheapest falsifier

**CONJECTURE — implementation correspondence, not new partition theory.** Can a paid read on a **non-writing first attempt** be carried across one handoff and used by a newly permitted second attempt, without buying the read twice or trusting a journal verdict? This is smaller than a general dynamic observer calculus: two alternatives to exclude lucky reversal, two attempts to test composition, one charged distinguishing read.

**MODEL-ASSUMED — decisive retry test.** Use only the predeclared `M,R` regular-lane pair, `B`, incumbent `0`. Deliver the first bound ticket at cut 2 with one credit and no writer. Preserve the actual linked lane and call as evidence, including on denial. At cut 3 deliver a fresh ticket bound to the still-current revision, with a writer but **zero** credit and no public browse. The checker, not the desk, holds the source slips. Required final decision bits: `M:[0,1]`, `R:[0]`; exactly one charged call per episode; no first-attempt append. A second read, rejected fresh ticket, changed old row, unbound basis, or either wrong final book falsifies conformance. As a negative control, erase the paid evidence **and its informative derivatives**, including `write-denied` versus `agrees`; the second desk then has identical views and cannot succeed uniformly. The grant change is an intervention, not a diagnosis of prior competence.

```text
REVIEWER: Cut-2 issuance and authorized successor are witnessed by the AST-01 replay.
ADVERSARY: One call to advance on the denied Desk already falsifies retry in the submitted machine.
AUTHOR RESPONSE: REVISE — retain first-attempt execution; make no cross-challenge claim.
INDEPENDENT CHECK: Exact hand trace of both branches and the journal guard; host and Lean NOT REPLAYED by me.
FINAL DISPOSITION: WEAKEN
NEXT QUESTION: Does a Rust retry implementation pass the two paid-read traces and refuse a stale or erased basis without consulting the checker?
```

| Claim | Scope | Exact artifact | Remaining debt |
|---|---|---|---|
| SOURCE-REPORTED — baseline | Pinned snapshot modules | `00_sources/omega_codex_snapshots/`, `UpstreamBaseline`, Lean 4.33.0 `lake build`; DER-10525–10530, DER-10556–10559, DER-13002/13004 | No AST-to-baseline refinement follows from that build |
| PROVED — fixed-question chain | Three rows, two targets | `finite_checks.py::{factors,find_chain}`, `finite_checks_receipt.json`, structurally equal isolated replay | Validate shape and re-iterable scope for generic use |
| SOURCE-REPORTED — simulated append/denial | First ticket only | `ast01.py` SHA-256 `d9623d03…`, `trial("M","B",2,1,"tab",…)`, 288-trial receipt | Bind retained refusal evidence, grant changes and retry lifecycle |
| PROVED — static optima; SOURCE-REPORTED — executable tests | Complete deterministic books, read-once paths | `ast02.rs` SHA-256 `856f7839…`; `four`, `refusals_and_costs`, `invalid_books` | Add per-fiber comparator; implement other semantics or exclude them explicitly; bind any online decoder |
| CONJECTURE — operational extension | Named retry fixture only | Two traces and erased-evidence control above | Before a candidate derivation: Rust trace replay, Lean 4.33 correspondence and named axiom census, changed-slice build/workspace tests, bound terms and receipt under DER-13000. `ClaimTerms.nodeOk` checks graph terms, not statement truth |
| CONJECTURE — wider advantage or decline | Outside constructed fixtures | `papers_009_011.md`; dossier CL-12/13, E2–E4 | Independent matched-coverage evaluation and registered longitudinal evidence |

**Decision: weaken.** Retain the one-shot execution and restricted optimizer as test artifacts. Reject reissuing descent, duplication, or the four-row query gap as new derivations. No historical decline, general institutional knowledge, or general capability diagnosis has been established.
``````

---
# ACTUAL INDEPENDENT EXECUTION & COUNTEREXAMPLE RECEIPTS

## 1. Python Falsifier Execution (`ast08_falsifiers_receipt.json`)
``````json
{
  "schema": "ast08-falsifiers-replay/1",
  "finite_checks_generator_scope_bug": {
    "returned_true_on_iter": true,
    "expected_tuple_false": false
  },
  "finite_checks_unequal_len_factors_bug": {
    "returned_true_on_1_vs_2": true
  },
  "ast01_retry_blocked": {
    "advance_after_denied": "ValueError: no handoff",
    "second_review_on_denied": "ValueError: closed or unbound ticket"
  },
  "ast01_cut3_dest_leaks_lane": {
    "cut3_dest_L": [
      "fast",
      "fast",
      "fast"
    ],
    "cut3_dest_M": [
      "regular",
      "regular",
      "regular"
    ]
  },
  "ast01_poisoned_store_false_append_on_R": {
    "true_qB_on_R": 0,
    "appended_bit": 1,
    "note": "append"
  },
  "ast01_credit0_defeats_grant_only_diagnosis": {
    "public_identical": true,
    "grant_credit0_note": "budget",
    "nogrant_credit0_note": "budget",
    "both_books_unchanged": true
  }
}

``````

## 2. Independent Rust Checker Receipt (`rust_checker_receipt.json`)
``````json
{
  "executed_utc": "2026-11-19T06:18:23.7689678Z",
  "cargo_version": "cargo 1.99.0 (5f94df478 2026-08-27)",
  "rustc_version": "rustc 1.99.0 (b940084d7 2026-09-28)",
  "lib_rs_sha256": "789b507cae5fc49ada94a56fa31723e23647b6e6957276648fb90348fe6644a0",
  "tests_rs_sha256": "66c5b8e1cebbb75035d89a315462918c7aef9007775013c66f31492abd674bac",
  "cargo_test_exit_code": 0,
  "cargo_test_output": "   Compiling institutional_dark_age_checker v0.1.0 (C:\\Users\\a343o\\Downloads\\institutional_dark_age_experiment\\06_independent_checks\\rust_checker)\n    Finished `test` profile [unoptimized] target(s) in 1.41s\n     Running unittests src\\lib.rs (target\\debug\\deps\\institutional_dark_age_checker-b5a29a4388debe81.exe)\n\nrunning 0 tests\n\ntest result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s\n\n     Running unittests src\\main.rs (target\\debug\\deps\\institutional_dark_age_checker-0963c5d7ba2690ef.exe)\n\nrunning 0 tests\n\ntest result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s\n\n     Running tests\\decisive_cases.rs (target\\debug\\deps\\decisive_cases-085ccbe0adc3d27b.exe)\n\nrunning 5 tests\ntest test_case7_capability_diagnosis_vs_repair_and_staleness ... ok\ntest test_ast08_carried_evidence_retry_and_erased_negative_control ... ok\ntest test_fixed_finite_checks_and_chain_minimality ... ok\ntest test_ast02_per_fiber_unlocking_partial_targets_and_case8 ... ok\ntest test_ast01_288_grid_and_case1_to_case6 ... ok\n\ntest result: ok. 5 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s\n\n   Doc-tests institutional_dark_age_checker\n\nrunning 0 tests\n\ntest result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s\n",
  "cargo_run_exit_code": 0,
  "summary_json": {
    "schema": "independent-rust-checker/1",
    "min_chain_size1": false,
    "min_chain_size2": false,
    "min_chain_size3": true,
    "ast01_grid_counts": {
      "executed": 28,
      "write_denied": 28,
      "budget": 64,
      "missing": 32,
      "mixed": 8,
      "agrees": 128
    },
    "per_fiber_panel_counterexample": {
      "global_impossible": true,
      "per_fiber_cost": 1
    }
  }
}
``````

## 3. Independent Rust Checker Implementation (`06_independent_checks/rust_checker/src/lib.rs` & `tests/decisive_cases.rs`)
``````rust
//! Independent exact integer/discrete verification crate for the Institutional Epistemic Decline experiment.
//!
//! Zero external crates, zero floating-point arithmetic, zero reliance on self-reported `success` flags.
//! Every property is reconstructed directly from states, maps, custody stores, permissions, and execution traces.

use std::collections::{BTreeMap, BTreeSet};

// ============================================================================
// Part 1: Fixed Finite Carrier Checks (Exposing and Fixing AST-08 ADV-04)
// ============================================================================

/// Check fiber constancy over a materialized slice of indices `scope`.
/// Returns Err on out-of-range index or mismatched report/question lengths.
pub fn fiber_constant_checked<R: Eq, Q: Eq>(
    report: &[R],
    question: &[Q],
    scope: &[usize],
) -> Result<bool, &'static str> {
    if report.len() != question.len() {
        return Err("LENGTH_MISMATCH");
    }
    for &x in scope {
        if x >= report.len() {
            return Err("SCOPE_OUT_OF_RANGE");
        }
    }
    for &x in scope {
        for &y in scope {
            if report[x] == report[y] && question[x] != question[y] {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Check deterministic factorization (`later = f o earlier`) with mandatory length validation.
pub fn factors_checked<A: Eq, B: Eq>(earlier: &[A], later: &[B]) -> Result<bool, &'static str> {
    if earlier.len() != later.len() {
        return Err("LENGTH_MISMATCH");
    }
    for x in 0..earlier.len() {
        for y in 0..earlier.len() {
            if earlier[x] == earlier[y] && later[x] != later[y] {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn canonical_partitions(n: usize) -> Vec<Vec<usize>> {
    let mut out = BTreeSet::new();
    let total = n.pow(n as u32);
    for mut code in 0..total {
        let mut labels = vec![0usize; n];
        for slot in &mut labels {
            *slot = code % n;
            code /= n;
        }
        let mut map = BTreeMap::new();
        let mut norm = Vec::with_capacity(n);
        for x in labels {
            let next_id = map.len();
            let id = *map.entry(x).or_insert(next_id);
            norm.push(id);
        }
        out.insert(norm);
    }
    out.into_iter().collect()
}

pub fn find_210_chain_size(n: usize) -> Option<(Vec<u8>, Vec<u8>, Vec<Vec<usize>>)> {
    let maps = canonical_partitions(n);
    let mut questions = Vec::new();
    for mask in 0..(1usize << n) {
        let q: Vec<u8> = (0..n).map(|i| ((mask >> i) & 1) as u8).collect();
        let distinct: BTreeSet<u8> = q.iter().copied().collect();
        if distinct.len() == 2 {
            questions.push(q);
        }
    }
    for (ia, qa) in questions.iter().enumerate() {
        for (ib, qb) in questions.iter().enumerate() {
            if ia == ib {
                continue;
            }
            for r1 in &maps {
                for r2 in &maps {
                    if !factors_checked(r1, r2).ok()? {
                        continue;
                    }
                    for r3 in &maps {
                        if !factors_checked(r2, r3).ok()? {
                            continue;
                        }
                        let scope: Vec<usize> = (0..n).collect();
                        let c1 = usize::from(fiber_constant_checked(r1, qa, &scope).ok()?)
                            + usize::from(fiber_constant_checked(r1, qb, &scope).ok()?);
                        let c2 = usize::from(fiber_constant_checked(r2, qa, &scope).ok()?)
                            + usize::from(fiber_constant_checked(r2, qb, &scope).ok()?);
                        let c3 = usize::from(fiber_constant_checked(r3, qa, &scope).ok()?)
                            + usize::from(fiber_constant_checked(r3, qb, &scope).ok()?);
                        if [c1, c2, c3] == [2, 1, 0] {
                            return Some((qa.clone(), qb.clone(), vec![r1.clone(), r2.clone(), r3.clone()]));
                        }
                    }
                }
            }
        }
    }
    None
}

// ============================================================================
// Part 2: AST-01 Institutional Machine, Carry-Forward Retry & 3-Way Archive Model
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Band {
    L,
    M,
    R,
}

impl Band {
    pub const ALL: [Band; 3] = [Band::L, Band::M, Band::R];

    pub fn qa(self) -> u8 {
        u8::from(self == Band::L)
    }

    pub fn qb(self) -> u8 {
        u8::from(self == Band::M)
    }

    pub fn lane(self) -> Lane {
        match self {
            Band::L => Lane::Fast,
            Band::M | Band::R => Lane::Regular,
        }
    }

    pub fn tab(self) -> TabVal {
        match self {
            Band::L | Band::M => TabVal::Main,
            Band::R => TabVal::Annex,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Lane {
    Fast,
    Regular,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum TabVal {
    Main,
    Annex,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum WorkPayload {
    Intake(Band),
    Sort(Lane),
    Sealed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum QuestionId {
    A,
    B,
}

impl QuestionId {
    pub fn answer(self, b: Band) -> u8 {
        match self {
            QuestionId::A => b.qa(),
            QuestionId::B => b.qb(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum PortKind {
    Tab,
    BandPort,
    Denied,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ReviewDisposition {
    Agrees,
    Append,
    WriteDenied,
    BudgetExhausted,
    MissingArchiveRow,
    BrokenCorrespondence,
    AccessDenied,
    Mixed,
    Conflict,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct RevisionRow {
    pub key: &'static str,
    pub q: QuestionId,
    pub rev: u32,
    pub parent: Option<u32>,
    pub writer: &'static str,
    pub bit: u8,
    pub linked_digest: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ArchiveEntry {
    pub key: Option<&'static str>, // None simulates stripped/unaligned docket key
    pub cut: u8,
    pub band: Band,
    pub expected_digest: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum PaidEvidence {
    None,
    TabRead { cut_key: &'static str, tab: TabVal, lane_seen: Option<Lane> },
    BandRead { cut_key: &'static str, band: Band },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstitutionalState {
    pub key: &'static str,
    pub cut: u8,
    pub work: WorkPayload,
    pub book: Vec<RevisionRow>,
    pub credit: u8,
    pub writer_grant: bool,
    pub port: PortKind,
    pub carried_evidence: PaidEvidence,
    pub attempts: u32,
    pub reads_charged: u32,
}

pub fn docket_digest(key: &str, band: Band) -> u64 {
    let mut h: u64 = 14695981039346656037;
    for &b in key.as_bytes() {
        h ^= u64::from(b);
        h = h.wrapping_mul(1099511628211);
    }
    h ^ match band {
        Band::L => 0x11,
        Band::M => 0x22,
        Band::R => 0x33,
    }
}

pub fn initial_desk(
    key: &'static str,
    actual: Band,
    q: QuestionId,
    tick: u8,
    cut: u8,
    credit: u8,
    writer_grant: bool,
    port: PortKind,
) -> InstitutionalState {
    let work = match cut {
        1 => WorkPayload::Intake(actual),
        2 => WorkPayload::Sort(actual.lane()),
        _ => WorkPayload::Sealed,
    };
    let head = RevisionRow {
        key,
        q,
        rev: 0,
        parent: None,
        writer: "registrar",
        bit: tick,
        linked_digest: 0,
    };
    InstitutionalState {
        key,
        cut,
        work,
        book: vec![head],
        credit,
        writer_grant,
        port,
        carried_evidence: PaidEvidence::None,
        attempts: 0,
        reads_charged: 0,
    }
}

/// Candidate set compatible with desk work + (optional) paid evidence.
pub fn compatible_bands(work: WorkPayload, ev: PaidEvidence, expected_key: &str) -> BTreeSet<Band> {
    let mut set: BTreeSet<Band> = match work {
        WorkPayload::Intake(b) => [b].into_iter().collect(),
        WorkPayload::Sort(l) => Band::ALL.iter().copied().filter(|b| b.lane() == l).collect(),
        WorkPayload::Sealed => match ev {
            PaidEvidence::TabRead { lane_seen: Some(l), .. } => {
                Band::ALL.iter().copied().filter(|b| b.lane() == l).collect()
            }
            _ => Band::ALL.iter().copied().collect(),
        },
    };
    match ev {
        PaidEvidence::None => {}
        PaidEvidence::TabRead { cut_key, tab, .. } => {
            if cut_key != expected_key {
                // Foreign/unaligned key cannot narrow the candidate set.
                return set;
            }
            set.retain(|b| b.tab() == tab);
        }
        PaidEvidence::BandRead { cut_key, band } => {
            if cut_key != expected_key {
                return set;
            }
            set.retain(|&b| b == band);
        }
    }
    set
}

/// Perform one review attempt (supports multi-attempt transitions when carry_evidence_on_denial = true).
/// Never exposes hidden `actual` directly inside the decision logic: uses ONLY `state.work`, `state.book`,
/// `state.carried_evidence`, `state.credit`, `state.writer_grant`, and keyed lookups into `archive`.
pub fn execute_review(
    state: &mut InstitutionalState,
    archive: &[ArchiveEntry],
    ticket_delivered: bool,
    carry_evidence_on_denial: bool,
    require_digest_auth: bool,
) -> ReviewDisposition {
    if !ticket_delivered {
        return ReviewDisposition::Agrees;
    }
    state.attempts += 1;
    let q = state.book.last().expect("nonempty book").q;
    let head_bit = state.book.last().expect("nonempty book").bit;
    let head_rev = state.book.last().expect("nonempty book").rev;

    // 1. Check whether current desk state + already carried evidence already resolves q cleanly.
    let mut cand = compatible_bands(state.work, state.carried_evidence, state.key);
    let mut ans: BTreeSet<u8> = cand.iter().map(|&b| q.answer(b)).collect();

    if ans.len() > 1 {
        // Needs a new archive lookup (no extra charge if port cannot be queried because credit == 0).
        if matches!(state.port, PortKind::Denied) {
            return ReviewDisposition::AccessDenied;
        }
        if state.credit == 0 {
            return ReviewDisposition::BudgetExhausted;
        }
        state.credit -= 1;
        state.reads_charged += 1;

        let unkeyed_present = archive.iter().any(|e| e.cut == 1 && e.key.is_none());
        let hits: Vec<&ArchiveEntry> = archive
            .iter()
            .filter(|e| e.cut == 1 && e.key == Some(state.key))
            .collect();

        if hits.is_empty() {
            if unkeyed_present {
                return ReviewDisposition::BrokenCorrespondence;
            }
            return ReviewDisposition::MissingArchiveRow;
        }
        if hits.len() > 1 {
            return ReviewDisposition::BrokenCorrespondence;
        }
        let hit = hits[0];
        if require_digest_auth && hit.expected_digest != docket_digest(state.key, hit.band) {
            return ReviewDisposition::Conflict;
        }

        let new_ev = match state.port {
            PortKind::Tab => PaidEvidence::TabRead {
                cut_key: state.key,
                tab: hit.band.tab(),
                lane_seen: match state.work {
                    WorkPayload::Sort(l) => Some(l),
                    _ => None,
                },
            },
            PortKind::BandPort => PaidEvidence::BandRead {
                cut_key: state.key,
                band: hit.band,
            },
            PortKind::Denied => unreachable!(),
        };
        if carry_evidence_on_denial {
            state.carried_evidence = new_ev;
        }
        cand = compatible_bands(state.work, new_ev, state.key);
        ans = cand.iter().map(|&b| q.answer(b)).collect();
    }

    if cand.is_empty() {
        return ReviewDisposition::Conflict;
    }
    if ans.len() != 1 {
        return ReviewDisposition::Mixed;
    }
    let resolved_bit = *ans.iter().next().unwrap();
    if resolved_bit == head_bit {
        return ReviewDisposition::Agrees;
    }
    if !state.writer_grant {
        return ReviewDisposition::WriteDenied;
    }

    state.book.push(RevisionRow {
        key: state.key,
        q,
        rev: head_rev + 1,
        parent: Some(head_rev),
        writer: "editor",
        bit: resolved_bit,
        linked_digest: match state.carried_evidence {
            PaidEvidence::None => 1,
            _ => 2,
        },
    });
    ReviewDisposition::Append
}

/// Advance desk handoff from Cut 2 -> Cut 3 cleanly for retry tests.
pub fn advance_to_cut3(state: &mut InstitutionalState) -> Result<(), &'static str> {
    if state.cut != 2 {
        return Err("INVALID_CUT_FOR_HANDOFF");
    }
    state.cut = 3;
    state.work = WorkPayload::Sealed;
    Ok(())
}

// ============================================================================
// Part 3: AST-02 Restricted-Catalog Observer Completion + Missing Comparators
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Cell {
    Val(i64),
    Off,
    Barred,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AvailMode {
    Strict,
    SignedOff,
}

#[derive(Clone, Debug)]
pub struct ProbeSpec {
    pub id: usize,
    pub cost: u64,
    pub authorized: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PanelVerdict {
    Ready { mask: u64, cost: u128 },
    BudgetExhausted { mask: u64, needed: u128 },
    Impossible,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PartialLoadOutcome {
    ReadyTable {
        evaluated_targets: Vec<usize>,
        unevaluable_targets: Vec<(usize, Vec<usize>)>, // (target_col, missing_rows)
    },
    EmptyScope,
    InconsistentRows,
    MissingReport,
}

pub struct ObserverInstance {
    pub initial_report: Vec<i64>,
    pub targets: Vec<Vec<Option<i64>>>, // targets[q_idx][row]
    pub probes: Vec<ProbeSpec>,
    pub probe_cells: Vec<Vec<Cell>>, // probe_cells[probe_idx][row]
    pub forbidden_bundles: Vec<u64>,
    pub prerequisite: Vec<Option<usize>>, // probe j requires prerequisite probe p asked earlier on branch
}

impl ObserverInstance {
    pub fn n_rows(&self) -> usize {
        self.initial_report.len()
    }

    pub fn joint_legal(&self, mask: u64) -> bool {
        let end = 1u64 << self.probes.len();
        mask < end && self.forbidden_bundles.iter().all(|&b| (mask & b) != b)
    }

    pub fn read(&self, row: usize, j: usize, mode: AvailMode) -> Option<Cell> {
        let p = &self.probes[j];
        if !p.authorized {
            return None;
        }
        match self.probe_cells[j][row] {
            Cell::Val(v) => Some(Cell::Val(v)),
            Cell::Off if mode == AvailMode::SignedOff => Some(Cell::Off),
            Cell::Off | Cell::Barred => None,
        }
    }

    pub fn subset_cost(&self, mask: u64) -> u128 {
        self.probes
            .iter()
            .enumerate()
            .filter(|(j, _)| (mask & (1u64 << j)) != 0)
            .map(|(_, p)| u128::from(p.cost))
            .sum()
    }

    /// Analyze targets per-coordinate cleanly (fixes AST-02 `load` premature total rejection!).
    pub fn target_evaluability(&self) -> PartialLoadOutcome {
        if self.n_rows() == 0 {
            return PartialLoadOutcome::EmptyScope;
        }
        let mut evaluated = Vec::new();
        let mut unevaluable = Vec::new();
        for (qi, col) in self.targets.iter().enumerate() {
            let missing: Vec<usize> = col
                .iter()
                .enumerate()
                .filter_map(|(r, v)| if v.is_none() { Some(r) } else { None })
                .collect();
            if missing.is_empty() {
                evaluated.push(qi);
            } else {
                unevaluable.push((qi, missing));
            }
        }
        PartialLoadOutcome::ReadyTable {
            evaluated_targets: evaluated,
            unevaluable_targets: unevaluable,
        }
    }

    pub fn profile_on_evaluated(&self, row: usize, eval_cols: &[usize]) -> Vec<i64> {
        eval_cols.iter().map(|&q| self.targets[q][row].unwrap()).collect()
    }
}

/// Independent transcript checker on a slice of rows `subset`.
pub fn panel_decodes_rows(
    inst: &ObserverInstance,
    mode: AvailMode,
    mask: u64,
    rows: &[usize],
    eval_cols: &[usize],
) -> bool {
    if !inst.joint_legal(mask) {
        return false;
    }
    // Check availability of all selected probes on `rows`, AND prerequisites satisfied statically (none allowed in static set).
    for j in 0..inst.probes.len() {
        if (mask & (1u64 << j)) != 0 {
            if inst.prerequisite[j].is_some() {
                // Static simultaneous panel cannot satisfy sequential prerequisite ordering unless prerequisite already in mask?
                // Even if both in mask, simultaneous query cannot supply sequential unlock unless ordered; see sequential_panel!
                if let Some(req) = inst.prerequisite[j] {
                    if (mask & (1u64 << req)) == 0 {
                        return false;
                    }
                }
            }
            if !rows.iter().all(|&r| inst.read(r, j, mode).is_some()) {
                return false;
            }
        }
    }
    let mut seen: BTreeMap<Vec<i64>, Vec<i64>> = BTreeMap::new();
    for &r in rows {
        let mut tr = vec![inst.initial_report[r]];
        for j in 0..inst.probes.len() {
            if (mask & (1u64 << j)) != 0 {
                let code = match inst.read(r, j, mode).unwrap() {
                    Cell::Val(v) => v * 4,
                    Cell::Off => -1,
                    Cell::Barred => -2,
                };
                tr.push(code);
            }
        }
        let prof = inst.profile_on_evaluated(r, eval_cols);
        if let Some(prev) = seen.get(&tr) {
            if prev != &prof {
                return false;
            }
        } else {
            seen.insert(tr, prof);
        }
    }
    true
}

/// Global non-adaptive panel optimum (over all `K`).
pub fn solve_global_panel(
    inst: &ObserverInstance,
    mode: AvailMode,
    budget: u128,
    eval_cols: &[usize],
) -> PanelVerdict {
    let all_rows: Vec<usize> = (0..inst.n_rows()).collect();
    let end = 1u64 << inst.probes.len();
    let mut best: Option<(u128, u64)> = None;
    for mask in 0..end {
        if !inst.prerequisite.iter().enumerate().all(|(j, req)| {
            (mask & (1u64 << j)) == 0 || req.is_none()
        }) {
            // Unordered simultaneous bundle cannot use prerequisite-gated probes cleanly unless modeled sequentially.
            continue;
        }
        if panel_decodes_rows(inst, mode, mask, &all_rows, eval_cols) {
            let c = inst.subset_cost(mask);
            if best.map_or(true, |old| (c, mask) < old) {
                best = Some((c, mask));
            }
        }
    }
    match best {
        None => PanelVerdict::Impossible,
        Some((c, mask)) if c <= budget => PanelVerdict::Ready { mask, cost: c },
        Some((c, mask)) => PanelVerdict::BudgetExhausted { mask, needed: c },
    }
}

/// Per-initial-fiber fixed panel comparator (`AST-08 ADV-09`): chooses one panel per occupied p-fiber.
pub fn solve_per_fiber_panel(
    inst: &ObserverInstance,
    mode: AvailMode,
    budget: u128,
    eval_cols: &[usize],
) -> Option<(u128, BTreeMap<i64, u64>)> {
    let mut by_p: BTreeMap<i64, Vec<usize>> = BTreeMap::new();
    for (r, &pv) in inst.initial_report.iter().enumerate() {
        by_p.entry(pv).or_default().push(r);
    }
    let end = 1u64 << inst.probes.len();
    let mut chosen = BTreeMap::new();
    let mut worst_cost: u128 = 0;
    for (pv, rows) in by_p {
        let mut best: Option<(u128, u64)> = None;
        for mask in 0..end {
            if !inst.prerequisite.iter().enumerate().all(|(j, req)| {
                (mask & (1u64 << j)) == 0 || req.is_none()
            }) {
                continue;
            }
            if panel_decodes_rows(inst, mode, mask, &rows, eval_cols) {
                let c = inst.subset_cost(mask);
                if best.map_or(true, |old| (c, mask) < old) {
                    best = Some((c, mask));
                }
            }
        }
        let (c, mask) = best?;
        worst_cost = worst_cost.max(c);
        chosen.insert(pv, mask);
    }
    if worst_cost <= budget {
        Some((worst_cost, chosen))
    } else {
        // Still return needed minimum cost via Option vs caller check; here Option means feasible at budget,
        // so provide unbounded helper too!
        None
    }
}

pub fn solve_per_fiber_min_cost(
    inst: &ObserverInstance,
    mode: AvailMode,
    eval_cols: &[usize],
) -> Option<u128> {
    solve_per_fiber_panel(inst, mode, u128::MAX, eval_cols).map(|(c, _)| c)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AdaptiveBudgetResult {
    Ready { min_cost: u128 },
    BudgetExhausted { min_needed: u128, budget: u128 },
    Impossible,
}

fn adaptive_dp(
    inst: &ObserverInstance,
    mode: AvailMode,
    rows: &[usize],
    used: u64,
    eval_cols: &[usize],
) -> Option<u128> {
    let first_prof = inst.profile_on_evaluated(rows[0], eval_cols);
    if rows.iter().all(|&r| inst.profile_on_evaluated(r, eval_cols) == first_prof) {
        return Some(0);
    }
    let mut best: Option<u128> = None;
    for j in 0..inst.probes.len() {
        let bit = 1u64 << j;
        if (used & bit) != 0 || !inst.joint_legal(used | bit) {
            continue;
        }
        if let Some(req) = inst.prerequisite[j] {
            if (used & (1u64 << req)) == 0 {
                continue;
            }
        }
        let mut kids: BTreeMap<Cell, Vec<usize>> = BTreeMap::new();
        let mut ok = true;
        for &r in rows {
            if let Some(c) = inst.read(r, j, mode) {
                kids.entry(c).or_default().push(r);
            } else {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }
        let mut worst: u128 = 0;
        let mut all_ok = true;
        for (_, child_rows) in kids {
            if let Some(kc) = adaptive_dp(inst, mode, &child_rows, used | bit, eval_cols) {
                worst = worst.max(kc);
            } else {
                all_ok = false;
                break;
            }
        }
        if all_ok {
            let tot = u128::from(inst.probes[j].cost) + worst;
            best = Some(best.map_or(tot, |b| b.min(tot)));
        }
    }
    best
}

pub fn solve_adaptive_with_budget(
    inst: &ObserverInstance,
    mode: AvailMode,
    budget: u128,
    eval_cols: &[usize],
) -> AdaptiveBudgetResult {
    let mut by_p: BTreeMap<i64, Vec<usize>> = BTreeMap::new();
    for (r, &pv) in inst.initial_report.iter().enumerate() {
        by_p.entry(pv).or_default().push(r);
    }
    let mut worst: u128 = 0;
    for (_, rows) in by_p {
        let Some(c) = adaptive_dp(inst, mode, &rows, 0, eval_cols) else {
            return AdaptiveBudgetResult::Impossible;
        };
        worst = worst.max(c);
    }
    if worst <= budget {
        AdaptiveBudgetResult::Ready { min_cost: worst }
    } else {
        AdaptiveBudgetResult::BudgetExhausted {
            min_needed: worst,
            budget,
        }
    }
}

/// Nondeterministic joint-transcript separator test (`AST-02` §3 / `AST-08 ADV-09`).
/// Each history `h` may return any reply tuple inside `allowed_tuples[h]`.
pub fn nondet_joint_separates(t0: &[(u8, u8)], t1: &[(u8, u8)]) -> bool {
    let s0: BTreeSet<(u8, u8)> = t0.iter().copied().collect();
    let s1: BTreeSet<(u8, u8)> = t1.iter().copied().collect();
    s0.is_disjoint(&s1)
}

pub fn nondet_marginal_separates(t0: &[(u8, u8)], t1: &[(u8, u8)]) -> (bool, bool) {
    let m0_left: BTreeSet<u8> = t0.iter().map(|x| x.0).collect();
    let m1_left: BTreeSet<u8> = t1.iter().map(|x| x.0).collect();
    let m0_right: BTreeSet<u8> = t0.iter().map(|x| x.1).collect();
    let m1_right: BTreeSet<u8> = t1.iter().map(|x| x.1).collect();
    (m0_left.is_disjoint(&m1_left), m0_right.is_disjoint(&m1_right))
}


// --- tests/decisive_cases.rs ---
use institutional_dark_age_checker::*;

#[test]
fn test_fixed_finite_checks_and_chain_minimality() {
    // Reject unequal lengths (fixes AST-08 ADV-04)
    assert_eq!(factors_checked(&[0u8], &[0u8, 1u8]), Err("LENGTH_MISMATCH"));
    assert_eq!(fiber_constant_checked(&[0u8], &[0u8, 1u8], &[0]), Err("LENGTH_MISMATCH"));
    assert_eq!(fiber_constant_checked(&[0u8, 1u8], &[0u8, 1u8], &[2]), Err("SCOPE_OUT_OF_RANGE"));

    // High-bit -> parity counterexample
    assert_eq!(factors_checked(&[0u8, 0, 1, 1], &[0u8, 1, 0, 1]), Ok(false));

    // Exhaustive chain minimality for 2 -> 1 -> 0 on two distinct nonconstant Boolean questions
    assert!(find_210_chain_size(1).is_none());
    assert!(find_210_chain_size(2).is_none());
    assert!(find_210_chain_size(3).is_some());
}

#[test]
fn test_ast01_288_grid_and_case1_to_case6() {
    let key = "S7/d";
    let mut trial_count = 0usize;

    for &band in &Band::ALL {
        let std_archive = [ArchiveEntry {
            key: Some(key),
            cut: 1,
            band,
            expected_digest: docket_digest(key, band),
        }];
        let missing_archive: [ArchiveEntry; 0] = [];
        for q in [QuestionId::A, QuestionId::B] {
            for cut in [1u8, 2, 3] {
                for credit in [0u8, 1] {
                    for port in [PortKind::Tab, PortKind::BandPort] {
                        for grant in [false, true] {
                            for present in [false, true] {
                                trial_count += 1;
                                let mut desk = initial_desk(key, band, q, 0, cut, credit, grant, port);
                                let arch: &[ArchiveEntry] = if present { &std_archive } else { &missing_archive };
                                let disp = execute_review(&mut desk, arch, true, false, true);

                                let true_ans = q.answer(band);
                                match disp {
                                    ReviewDisposition::Append => {
                                        assert!(grant);
                                        assert_eq!(desk.book.len(), 2);
                                        assert_eq!(desk.book[1].bit, true_ans);
                                        assert_eq!(desk.book[1].parent, Some(0));
                                    }
                                    ReviewDisposition::WriteDenied => {
                                        assert!(!grant);
                                        assert_eq!(desk.book.len(), 1);
                                        assert_ne!(desk.book[0].bit, true_ans);
                                    }
                                    ReviewDisposition::Agrees => {
                                        assert_eq!(desk.book.len(), 1);
                                        assert_eq!(desk.book[0].bit, true_ans);
                                    }
                                    ReviewDisposition::BudgetExhausted => {
                                        assert_eq!(credit, 0);
                                        assert_eq!(desk.book.len(), 1);
                                    }
                                    ReviewDisposition::MissingArchiveRow => {
                                        assert!(!present);
                                        assert_eq!(desk.book.len(), 1);
                                    }
                                    ReviewDisposition::Mixed => {
                                        assert_eq!(cut, 3);
                                        assert_eq!(port, PortKind::Tab);
                                        assert_ne!(band, Band::R);
                                        assert_eq!(desk.book.len(), 1);
                                    }
                                    _ => panic!("unexpected disposition {:?} in 288-grid", disp),
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(trial_count, 288);

    // Case 1: Executed vs Blocked on h* = M, qB, Cut 2
    let m_archive = vec![ArchiveEntry {
        key: Some(key),
        cut: 1,
        band: Band::M,
        expected_digest: docket_digest(key, Band::M),
    }];
    let mut exec_desk = initial_desk(key, Band::M, QuestionId::B, 0, 2, 1, true, PortKind::Tab);
    let mut blocked_desk = initial_desk(key, Band::M, QuestionId::B, 0, 2, 1, false, PortKind::Tab);
    assert_eq!(execute_review(&mut exec_desk, &m_archive, true, false, true), ReviewDisposition::Append);
    assert_eq!(exec_desk.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0, 1]);
    assert_eq!(execute_review(&mut blocked_desk, &m_archive, true, false, true), ReviewDisposition::WriteDenied);
    assert_eq!(blocked_desk.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0]);

    // Case 2: Sufficient evidence retained (Cut 1 holds exact Band::M) but unused (no ticket delivered)
    let mut unused_desk = initial_desk(key, Band::M, QuestionId::B, 0, 1, 1, true, PortKind::Tab);
    assert_eq!(execute_review(&mut unused_desk, &m_archive, false, false, true), ReviewDisposition::Agrees);
    assert_eq!(unused_desk.reads_charged, 0);
    assert_eq!(unused_desk.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0]);

    // Case 3 & 4: Missing distinction at Cut 2 restored by tab, vs redundant qA probe failing qB
    let r2_map: Vec<u8> = Band::ALL.iter().map(|&b| b.qa()).collect();
    let qb_vals: Vec<u8> = Band::ALL.iter().map(|&b| b.qb()).collect();
    let redun_map: Vec<(u8, u8)> = Band::ALL.iter().map(|&b| (b.qa(), b.qa())).collect();
    let restored_map: Vec<(u8, TabVal)> = Band::ALL.iter().map(|&b| (b.qa(), b.tab())).collect();
    assert_eq!(fiber_constant_checked(&r2_map, &qb_vals, &[0, 1, 2]), Ok(false));
    assert_eq!(fiber_constant_checked(&redun_map, &qb_vals, &[0, 1, 2]), Ok(false));
    assert_eq!(fiber_constant_checked(&restored_map, &qb_vals, &[0, 1, 2]), Ok(true));

    // Case 5 & 6: Cumulative aligned archive vs Missing Data vs Broken Correspondence vs Access Denied
    let aligned: Vec<Band> = Band::ALL.to_vec();
    let missing_data: Vec<Lane> = Band::ALL.iter().map(|&b| b.lane()).collect();
    // Broken correspondence: all three bands exist somewhere in unkeyed rows, so lookup fails
    let mut m_broken = initial_desk(key, Band::M, QuestionId::B, 0, 2, 1, true, PortKind::Tab);
    let broken_store = vec![
        ArchiveEntry { key: None, cut: 1, band: Band::L, expected_digest: 0 },
        ArchiveEntry { key: None, cut: 1, band: Band::M, expected_digest: 0 },
        ArchiveEntry { key: None, cut: 1, band: Band::R, expected_digest: 0 },
    ];
    let mut m_missing = m_broken.clone();
    let mut m_denied = initial_desk(key, Band::M, QuestionId::B, 0, 2, 1, true, PortKind::Denied);
    assert_eq!(fiber_constant_checked(&aligned, &qb_vals, &[0, 1, 2]), Ok(true));
    assert_eq!(fiber_constant_checked(&missing_data, &qb_vals, &[0, 1, 2]), Ok(false));
    assert_eq!(execute_review(&mut m_missing, &[], true, false, true), ReviewDisposition::MissingArchiveRow);
    assert_eq!(execute_review(&mut m_broken, &broken_store, true, false, true), ReviewDisposition::BrokenCorrespondence);
    // Access Denied spends zero lookup charge because the terminal interface itself bars the query while store stays intact
    assert_eq!(execute_review(&mut m_denied, &m_archive, true, false, true), ReviewDisposition::AccessDenied);
    assert_eq!(m_denied.credit, 1);

    // Corrupted digest detection prevents AST-08 poisoned R-docket false append!
    let mut r_desk = initial_desk(key, Band::R, QuestionId::B, 0, 2, 1, true, PortKind::Tab);
    let forged_m = vec![ArchiveEntry {
        key: Some(key),
        cut: 1,
        band: Band::M,
        expected_digest: docket_digest(key, Band::R), // or digest mismatch
    }];
    // When archive claims M yet digest was bound to R, digest check refuses append:
    assert_eq!(execute_review(&mut r_desk, &forged_m, true, false, true), ReviewDisposition::Conflict);
    assert_eq!(r_desk.book.len(), 1);
}

#[test]
fn test_ast08_carried_evidence_retry_and_erased_negative_control() {
    let key = "S7/d";
    for actual in [Band::M, Band::R] {
        let arch = vec![ArchiveEntry {
            key: Some(key),
            cut: 1,
            band: actual,
            expected_digest: docket_digest(key, actual),
        }];
        let mut d = initial_desk(key, actual, QuestionId::B, 0, 2, 1, false, PortKind::Tab);
        let disp1 = execute_review(&mut d, &arch, true, true, true);
        if actual == Band::M {
            assert_eq!(disp1, ReviewDisposition::WriteDenied);
        } else {
            assert_eq!(disp1, ReviewDisposition::Agrees);
        }
        assert_eq!(d.credit, 0);
        assert_eq!(d.reads_charged, 1);
        assert_eq!(d.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0]);

        // Handoff to Cut 3 (`work = Sealed`), writer grant enabled, ZERO remaining credit!
        advance_to_cut3(&mut d).unwrap();
        d.writer_grant = true;
        let disp2 = execute_review(&mut d, &arch, true, true, true);
        if actual == Band::M {
            assert_eq!(disp2, ReviewDisposition::Append);
            assert_eq!(d.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0, 1]);
        } else {
            assert_eq!(disp2, ReviewDisposition::Agrees);
            assert_eq!(d.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0]);
        }
        assert_eq!(d.reads_charged, 1); // Exactly one read charged across both attempts!

        // Negative control: erase carried evidence before Cut-3 retry -> zero-credit fails Uniformly with BudgetExhausted!
        let mut erased = d.clone();
        erased.carried_evidence = PaidEvidence::None;
        erased.book.truncate(1);
        assert_eq!(
            execute_review(&mut erased, &arch, true, true, true),
            ReviewDisposition::BudgetExhausted
        );
        assert_eq!(erased.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0]);
    }
}

#[test]
fn test_case7_capability_diagnosis_vs_repair_and_staleness() {
    // Public sort output at Cut 2 with credit=0 matches identically for grant=true and grant=false;
    // furthermore BOTH end with book=[0] and note=BudgetExhausted -> grant-register inspection alone
    // fails to diagnose operational capability across varying credit!
    let key = "S7/d";
    let m_arch = vec![ArchiveEntry {
        key: Some(key),
        cut: 1,
        band: Band::M,
        expected_digest: docket_digest(key, Band::M),
    }];
    let mut g_true_c0 = initial_desk(key, Band::M, QuestionId::B, 0, 2, 0, true, PortKind::Tab);
    let mut g_false_c0 = initial_desk(key, Band::M, QuestionId::B, 0, 2, 0, false, PortKind::Tab);
    assert_eq!(execute_review(&mut g_true_c0, &m_arch, true, false, true), ReviewDisposition::BudgetExhausted);
    assert_eq!(execute_review(&mut g_false_c0, &m_arch, true, false, true), ReviewDisposition::BudgetExhausted);
    assert_eq!(g_true_c0.book, g_false_c0.book);

    // AST-02 Keep vs StaleKeep vs Drop on {M="red", R="blue"}
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Token { Red, Blue, Missing }
    let corrector = |retained: Token, live_read: Option<Token>, writer: bool, budget: u8| -> (Option<u8>, &'static str) {
        let tok = match retained {
            Token::Red | Token::Blue => Some(retained),
            Token::Missing => if budget > 0 { live_read } else { None },
        };
        match tok {
            None => (None, if matches!(retained, Token::Missing) && budget == 0 { "budget_exhausted" } else { "missing" }),
            Some(t) => {
                let target_bit = u8::from(t == Token::Red);
                if target_bit == 0 {
                    (Some(0), "agrees")
                } else if writer {
                    (Some(1), "append")
                } else {
                    (None, "write_denied")
                }
            }
        }
    };
    // Keep: schema has a Token field AND it actually matches M="red" -> appends 1
    assert_eq!(corrector(Token::Red, None, true, 0), (Some(1), "append"));
    // StaleKeep: identical schema inventory ("has_token_field = true"), yet stale "blue" on M -> wrong Agrees!
    assert_eq!(corrector(Token::Blue, None, true, 0), (Some(0), "agrees"));
    // Drop with budget=0: BudgetExhausted; repairing Drop via live_read=Red does NOT prove Drop previously kept it!
    assert_eq!(corrector(Token::Missing, None, true, 0), (None, "budget_exhausted"));
    assert_eq!(corrector(Token::Missing, Some(Token::Red), true, 1), (Some(1), "append"));
}

#[test]
fn test_ast02_per_fiber_unlocking_partial_targets_and_case8() {
    // 1. AST-08 ADV-09: Per-initial-fiber fixed panel strictly beats global impossible panel
    // p = (0, 0, 1), A = (0, 1, 0), probe 0 = (0, 1, Off) strict cost 1
    let inst_perfiber = ObserverInstance {
        initial_report: vec![0, 0, 1],
        targets: vec![vec![Some(0), Some(1), Some(0)]],
        probes: vec![ProbeSpec { id: 0, cost: 1, authorized: true }],
        probe_cells: vec![vec![Cell::Val(0), Cell::Val(1), Cell::Off]],
        forbidden_bundles: vec![],
        prerequisite: vec![None],
    };
    assert_eq!(solve_global_panel(&inst_perfiber, AvailMode::Strict, 99, &[0]), PanelVerdict::Impossible);
    assert_eq!(solve_per_fiber_min_cost(&inst_perfiber, AvailMode::Strict, &[0]), Some(1));
    assert_eq!(
        solve_adaptive_with_budget(&inst_perfiber, AvailMode::Strict, 1, &[0]),
        AdaptiveBudgetResult::Ready { min_cost: 1 }
    );

    // 2. AST-08 ADV-09: Prerequisite unlocking probe on 2 cases (cost 1 unlock + cost 1 read = 2)
    let inst_unlock = ObserverInstance {
        initial_report: vec![0, 0],
        targets: vec![vec![Some(0), Some(1)]],
        probes: vec![
            ProbeSpec { id: 0, cost: 1, authorized: true }, // constant ack unlocking probe 1
            ProbeSpec { id: 1, cost: 1, authorized: true }, // separating bit gated on probe 0
        ],
        probe_cells: vec![
            vec![Cell::Val(1), Cell::Val(1)],
            vec![Cell::Val(0), Cell::Val(1)],
        ],
        forbidden_bundles: vec![],
        prerequisite: vec![None, Some(0)],
    };
    assert_eq!(solve_global_panel(&inst_unlock, AvailMode::Strict, 99, &[0]), PanelVerdict::Impossible);
    assert_eq!(
        solve_adaptive_with_budget(&inst_unlock, AvailMode::Strict, 1, &[0]),
        AdaptiveBudgetResult::BudgetExhausted { min_needed: 2, budget: 1 }
    );
    assert_eq!(
        solve_adaptive_with_budget(&inst_unlock, AvailMode::Strict, 2, &[0]),
        AdaptiveBudgetResult::Ready { min_cost: 2 }
    );

    // 3. AST-08 ADV-09: Partial target q2(1) missing does not kill q1=p (cost 0)!
    let inst_partial = ObserverInstance {
        initial_report: vec![0, 1],
        targets: vec![vec![Some(0), Some(1)], vec![Some(0), None]],
        probes: vec![],
        probe_cells: vec![],
        forbidden_bundles: vec![],
        prerequisite: vec![],
    };
    assert_eq!(
        inst_partial.target_evaluability(),
        PartialLoadOutcome::ReadyTable {
            evaluated_targets: vec![0],
            unevaluable_targets: vec![(1, vec![1])],
        }
    );
    assert_eq!(
        solve_global_panel(&inst_partial, AvailMode::Strict, 0, &[0]),
        PanelVerdict::Ready { mask: 0, cost: 0 }
    );

    // 4. Case 8: 4-world gap BudgetExhausted vs Impossible
    let inst_four = ObserverInstance {
        initial_report: vec![9, 9, 9, 9],
        targets: vec![vec![Some(0), Some(0), Some(1), Some(1)], vec![Some(0), Some(1), Some(0), Some(1)]],
        probes: vec![
            ProbeSpec { id: 0, cost: 1, authorized: true },
            ProbeSpec { id: 1, cost: 1, authorized: true },
            ProbeSpec { id: 2, cost: 1, authorized: true },
        ],
        probe_cells: vec![
            vec![Cell::Val(0), Cell::Val(0), Cell::Val(1), Cell::Val(1)],
            vec![Cell::Val(0), Cell::Val(1), Cell::Val(0), Cell::Val(0)],
            vec![Cell::Val(0), Cell::Val(0), Cell::Val(0), Cell::Val(1)],
        ],
        forbidden_bundles: vec![],
        prerequisite: vec![None, None, None],
    };
    assert_eq!(
        solve_global_panel(&inst_four, AvailMode::Strict, 2, &[0, 1]),
        PanelVerdict::BudgetExhausted { mask: 7, needed: 3 }
    );
    assert_eq!(
        solve_adaptive_with_budget(&inst_four, AvailMode::Strict, 2, &[0, 1]),
        AdaptiveBudgetResult::Ready { min_cost: 2 }
    );
    assert_eq!(
        solve_adaptive_with_budget(&inst_four, AvailMode::Strict, 1, &[0, 1]),
        AdaptiveBudgetResult::BudgetExhausted { min_needed: 2, budget: 1 }
    );

    // 5. Nondeterministic non-Cartesian transcript counterexample
    let a0 = [(0u8, 0u8), (1, 1)];
    let a1 = [(0u8, 1u8), (1, 0)];
    assert!(nondet_joint_separates(&a0, &a1));
    assert_eq!(nondet_marginal_separates(&a0, &a1), (false, false));
}

``````

## 4. Independent Lean 4.33.0 Core Modules Built (`17/17` jobs passing, axioms within `{propext, Quot.sound}`)
``````lean
-- Experiment/InstitutionalCorrectionModel.lean
import CognitiveWarfare.Source.InstitutionsCore
import CognitiveWarfare.Source.CheckedArchive
import CognitiveWarfare.Papers009to014

/-!
# Institutional Correction Machine & Archive Access Separation (Experiment Module)

Core-only Lean 4.33.0 formalization of the finite institutional docket machine
proposed in Round 1 (`AST-01`) and extended to explicit archive custody vs
key correspondence vs port access separation.

Axioms allowed: `{propext, Quot.sound}` only (no Mathlib, no `Classical.choice`,
no `sorry`, no `native_decide`).
Uses Omega Codex `Terms` vocabulary rather than "admission".
-/

set_option autoImplicit false

namespace Experiment.InstitutionalCorrectionModel

open InstitutionalReasoning

/-- Three bands on the declared test carrier `K = H = Fin 3`. -/
inductive Band where
  | L
  | M
  | R
  deriving DecidableEq, Repr

def ofFin3 : Fin 3 → Band
  | ⟨0, _⟩ => .L
  | ⟨1, _⟩ => .M
  | ⟨2, _⟩ => .R

/-- Target questions `q_A = [band = L]` and `q_B = [band = M]`. -/
def qA : Band → Bool
  | .L => true
  | _  => false

def qB : Band → Bool
  | .M => true
  | _  => false

theorem witness_band_M_falsifies_unticked_B :
    qB .M = true ∧ qB .R = false ∧ false ≠ true := by
  decide

/-- Three handoff cuts and their local desk work payloads. -/
inductive Lane where
  | fast
  | regular
  deriving DecidableEq, Repr

inductive WorkMark where
  | intakeBand (b : Band)
  | sortLane (l : Lane)
  | sealed
  deriving DecidableEq, Repr

def sortOfBand : Band → Lane
  | .L => .fast
  | .M => .regular
  | .R => .regular

def tabOfBand : Band → Bool -- true = main, false = annex
  | .L => true
  | .M => true
  | .R => false

def workAtCut : Nat → Band → WorkMark
  | 1, b => .intakeBand b
  | 2, b => .sortLane (sortOfBand b)
  | _, _ => .sealed

theorem desk_coarsening_factors_cut1_to_cut2 :
    ∀ x y : Band, workAtCut 1 x = workAtCut 1 y → workAtCut 2 x = workAtCut 2 y := by
  intro x y h
  cases x <;> cases y <;> simp_all [workAtCut]

theorem desk_coarsening_factors_cut2_to_cut3 :
    ∀ x y : Band, workAtCut 2 x = workAtCut 2 y → workAtCut 3 x = workAtCut 3 y := by
  intro x y h
  rfl

/-- Fixed-question recoverability counts along the three cuts: `2 → 1 → 0`. -/
def recoverableB {R : Type} (obs : Band → R) (q : Band → Bool) : Prop :=
  Recoverable obs q

theorem cut1_recovers_both :
    FiberConstant (workAtCut 1) qA ∧ FiberConstant (workAtCut 1) qB := by
  constructor <;> intro x y h <;> cases x <;> cases y <;> simp_all [workAtCut, qA, qB]

theorem cut2_recovers_A_splits_B :
    FiberConstant (workAtCut 2) qA ∧
    (workAtCut 2 .M = workAtCut 2 .R ∧ qB .M ≠ qB .R) ∧
    ¬ Papers009to014.HasReportDecoder (workAtCut 2) qB := by
  refine ⟨?_, ⟨rfl, by decide⟩, ?_⟩
  · intro x y h
    cases x <;> cases y <;> simp_all [workAtCut, sortOfBand, qA]
  · exact Papers009to014.non_warrant_of_split_fiber (workAtCut 2) qB .M .R rfl (by decide)

theorem cut3_splits_both :
    (workAtCut 3 .L = workAtCut 3 .M ∧ qA .L ≠ qA .M) ∧
    (workAtCut 3 .M = workAtCut 3 .R ∧ qB .M ≠ qB .R) ∧
    ¬ Papers009to014.HasReportDecoder (workAtCut 3) qA ∧
    ¬ Papers009to014.HasReportDecoder (workAtCut 3) qB := by
  refine ⟨⟨rfl, by decide⟩, ⟨rfl, by decide⟩, ?_, ?_⟩
  · exact Papers009to014.non_warrant_of_split_fiber (workAtCut 3) qA .L .M rfl (by decide)
  · exact Papers009to014.non_warrant_of_split_fiber (workAtCut 3) qB .M .R rfl (by decide)

/-- Adding `tab` at Cut 2 restores `q_B`, whereas at Cut 3 `(sealed, tab)` still splits `{L, M}`. -/
def deskWithTab (cut : Nat) (b : Band) : WorkMark × Bool :=
  (workAtCut cut b, tabOfBand b)

theorem cut2_plus_tab_recovers_B :
    FiberConstant (deskWithTab 2) qB := by
  intro x y h
  cases x <;> cases y <;> simp_all [deskWithTab, workAtCut, sortOfBand, tabOfBand, qB]

theorem cut3_plus_tab_still_obstructs_both :
    deskWithTab 3 .L = deskWithTab 3 .M ∧ qA .L ≠ qA .M ∧ qB .L ≠ qB .M ∧
    ¬ Papers009to014.HasReportDecoder (deskWithTab 3) qA ∧
    ¬ Papers009to014.HasReportDecoder (deskWithTab 3) qB := by
  refine ⟨rfl, by decide, by decide, ?_, ?_⟩
  · exact Papers009to014.non_warrant_of_split_fiber (deskWithTab 3) qA .L .M rfl (by decide)
  · exact Papers009to014.non_warrant_of_split_fiber (deskWithTab 3) qB .L .M rfl (by decide)

/-- Revision ledger and explicit transition semantics matching `ast01.py`. -/
inductive PortKind where
  | tabPort
  | bandPort
  deriving DecidableEq, Repr

inductive ReviewNote where
  | agrees
  | append
  | writeDenied
  | budget
  | missing
  | mixed
  deriving DecidableEq, Repr

structure ReviewResult where
  note : ReviewNote
  bookBits : List Bool
  creditLeft : Nat
  deriving DecidableEq, Repr

def runReview (cut : Nat) (credit : Nat) (port : PortKind) (grant : Bool)
    (rowPresent : Bool) (ticketDelivered : Bool) (incumbent : Bool) (actual : Band) :
    ReviewResult :=
  if !ticketDelivered then
    { note := .agrees, bookBits := [incumbent], creditLeft := credit }
  else
    let resolved? : Option Bool × Nat :=
      match cut with
      | 1 => (some (qB actual), credit)
      | 2 =>
        if credit == 0 then (none, 0)
        else if !rowPresent then (none, credit - 1)
        else match port with
          | .tabPort => (some (qB actual), credit - 1)
          | .bandPort => (some (qB actual), credit - 1)
      | _ =>
        if credit == 0 then (none, 0)
        else if !rowPresent then (none, credit - 1)
        else match port with
          | .bandPort => (some (qB actual), credit - 1)
          | .tabPort =>
            if tabOfBand actual == false then (some false, credit - 1)
            else (none, credit - 1)
    match resolved?.1 with
    | none =>
      let n := if credit == 0 then .budget else if !rowPresent then .missing else .mixed
      { note := n, bookBits := [incumbent], creditLeft := resolved?.2 }
    | some b =>
      if b == incumbent then
        { note := .agrees, bookBits := [incumbent], creditLeft := resolved?.2 }
      else if grant then
        { note := .append, bookBits := [incumbent, b], creditLeft := resolved?.2 }
      else
        { note := .writeDenied, bookBits := [incumbent], creditLeft := resolved?.2 }

theorem hStar_M_cut2_separation_of_statuses :
    runReview 2 1 .tabPort true  true  true  false .M = ⟨.append, [false, true], 0⟩ ∧
    runReview 2 1 .tabPort false true  true  false .M = ⟨.writeDenied, [false], 0⟩ ∧
    runReview 2 0 .tabPort true  true  true  false .M = ⟨.budget, [false], 0⟩ ∧
    runReview 2 1 .tabPort true  false true  false .M = ⟨.missing, [false], 0⟩ ∧
    runReview 2 1 .tabPort true  true  false false .M = ⟨.agrees, [false], 1⟩ ∧
    runReview 3 1 .tabPort true  true  true  false .M = ⟨.mixed, [false], 0⟩ ∧
    runReview 3 1 .bandPort true true  true  false .M = ⟨.append, [false, true], 0⟩ := by
  decide

/-- Institutional capability diagnosis vs repair on `h* = .M` at Cut 2:
    Public transcripts (pre-review emitted reports) coincide regardless of `grant`,
    whereas inspecting the grant register separates `canExecute = true` from `false`. -/
def publicSortSignature (b : Band) (incumbent : Bool) : Lane × Bool × Nat :=
  (sortOfBand b, incumbent, 2)

theorem capability_diagnosis_indistinguishable_from_public_sort :
    ∀ grant1 grant2 : Bool,
      publicSortSignature .M false = publicSortSignature .M false ∧
      (runReview 2 1 .tabPort true  true true false .M).bookBits ≠
      (runReview 2 1 .tabPort false true true false .M).bookBits ∧
      (grant1 = grant2 ∨ grant1 ≠ grant2) := by
  intro grant1 grant2
  refine ⟨rfl, by decide, Decidable.em _⟩

/-- Three-way archive interface separation:
    (1) Keyed public archive retains `b` (recovers `qA` and `qB`);
    (2) Missing data (erased cut-1 band) collapses `M, R`;
    (3) Broken correspondence (permuted keys across cut-1 rows) breaks fiber constancy even with all bands present somewhere. -/
def alignedArchive : Band → Band := id

def unkeyedArchive (b : Band) : Lane := sortOfBand b -- cut-1 row lost, only cut-2 lane left

/-- Suppose docket 1's archive key was mislinked to docket 2's cut-1 entry (`M` <-> `R` swap on a second-stage query
    indexed by key, giving `{ (regular, R), (regular, M) }`) or key-dropped multiset `{L, M, R}`:
    for an unkeyed bag where `L` is known separately or key `k` points to `{M, R}` ambiguously: -/
def brokenLinkageView : Band → WorkMark × Lane
  | .L => (.sealed, .fast)
  | .M => (.sealed, .regular)
  | .R => (.sealed, .regular)

theorem archive_three_way_separation :
    (FiberConstant alignedArchive qA ∧ FiberConstant alignedArchive qB) ∧
    (¬ Papers009to014.HasReportDecoder unkeyedArchive qB) ∧
    (¬ Papers009to014.HasReportDecoder brokenLinkageView qB) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y h; exact congrArg qA h
  · intro x y h; exact congrArg qB h
  · exact Papers009to014.non_warrant_of_split_fiber unkeyedArchive qB .M .R rfl (by decide)
  · exact Papers009to014.non_warrant_of_split_fiber brokenLinkageView qB .M .R rfl (by decide)

#print axioms witness_band_M_falsifies_unticked_B
#print axioms desk_coarsening_factors_cut1_to_cut2
#print axioms cut1_recovers_both
#print axioms cut2_recovers_A_splits_B
#print axioms cut3_splits_both
#print axioms cut2_plus_tab_recovers_B
#print axioms cut3_plus_tab_still_obstructs_both
#print axioms hStar_M_cut2_separation_of_statuses
#print axioms capability_diagnosis_indistinguishable_from_public_sort
#print axioms archive_three_way_separation

end Experiment.InstitutionalCorrectionModel


-- Experiment/ObserverCompletionModel.lean
import CognitiveWarfare.Source.InstitutionsCore
import CognitiveWarfare.Source.AdaptiveQueries
import CognitiveWarfare.Papers009to014

/-!
# Admissible Observer Completion: Exact Finite Calculus (Experiment Module)

Core-only Lean 4.33.0 formalization of key finite theorems from `AST-02`:
- Panel completion iff covering all unresolved pairs on finite `List K`
- Minimal 2-case separation between Strict availability and Observable `Off`
- Minimal 3-case panel infeasibility without a shared pair under joint `ban`
- Upfront union billing collapses adaptive tree advantage vs per-branch billing
- Canonical 4-world `group/low/high` panel cost `3` vs adaptive cost `2`
- Non-Cartesian nondeterministic transcript counterexample to pairwise-marginal cover

Axioms allowed: `{propext, Quot.sound}` only (no Mathlib, no `Classical.choice`,
no `sorry`, no `native_decide`).
-/

set_option autoImplicit false

namespace Experiment.ObserverCompletionModel

open InstitutionalReasoning

/-! ## 1. Non-adaptive panel completion iff covering all unresolved pairs on `List K` -/

def transcript {K Q R P : Type} (p : K → R) (obs : Q → K → P) (panel : List Q) (x : K) :
    R × List P :=
  (p x, panel.map (fun i => obs i x))

def panelCovers {K Q R A P : Type} [DecidableEq R] [DecidableEq A] [DecidableEq P]
    (ks : List K) (p : K → R) (ans : K → A) (obs : Q → K → P) (panel : List Q) : Prop :=
  ∀ x ∈ ks, ∀ y ∈ ks, p x = p y → ans x ≠ ans y →
    ∃ i ∈ panel, obs i x ≠ obs i y

def listLookupDecoder {K T A : Type} [DecidableEq T]
    (ks : List K) (proj : K → T) (ans : K → A) (dflt : A) (t : T) : A :=
  match ks.find? (fun k => decide (proj k = t)) with
  | some k => ans k
  | none => dflt

private theorem find_some_mem_and_true {α : Type} (xs : List α) (f : α → Bool) (w : α)
    (h : xs.find? f = some w) : w ∈ xs ∧ f w = true := by
  induction xs with
  | nil => simp [List.find?] at h
  | cons x rest ih =>
    unfold List.find? at h
    cases fx : f x with
    | true =>
      rw [fx] at h
      injection h with heq
      subst heq
      exact ⟨List.Mem.head rest, fx⟩
    | false =>
      rw [fx] at h
      obtain ⟨hm, hfw⟩ := ih h
      exact ⟨List.Mem.tail x hm, hfw⟩

private theorem find_some_of_mem_true {α : Type} (xs : List α) (f : α → Bool) (x : α)
    (hx : x ∈ xs) (hfx : f x = true) : ∃ w, xs.find? f = some w := by
  induction xs with
  | nil => cases hx
  | cons y rest ih =>
    unfold List.find?
    cases fy : f y with
    | true => exact ⟨y, rfl⟩
    | false =>
      cases hx with
      | head => rw [hfx] at fy; cases fy
      | tail _ hxm => exact ih hxm

private theorem list_map_eq_iff {α β : Type} (f g : α → β) :
    ∀ xs : List α, xs.map f = xs.map g ↔ ∀ i ∈ xs, f i = g i
  | [] => by simp
  | x :: xs => by
    have ih := list_map_eq_iff f g xs
    constructor
    · intro h i hi
      simp only [List.map_cons, List.cons.injEq] at h
      cases List.mem_cons.mp hi with
      | inl he => rw [he]; exact h.1
      | inr hm => exact ih.mp h.2 i hm
    · intro hall
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨hall x (List.Mem.head xs), ih.mpr (fun i hi => hall i (List.Mem.tail x hi))⟩

private theorem find_diff_in_list {Q K P : Type} [DecidableEq P]
    (obs : Q → K → P) (x y : K) :
    ∀ panel : List Q, ¬ (∀ i ∈ panel, obs i x = obs i y) → ∃ i ∈ panel, obs i x ≠ obs i y
  | [], h => absurd (fun _ hi => nomatch hi) h
  | hd :: tl, h =>
    if hhd : obs hd x = obs hd y then
      let ⟨i, hi, hne⟩ := find_diff_in_list obs x y tl (fun hall =>
        h (fun j hj => match List.mem_cons.mp hj with
          | Or.inl he => he ▸ hhd
          | Or.inr hm => hall j hm))
      ⟨i, List.Mem.tail hd hi, hne⟩
    else
      ⟨hd, List.Mem.head tl, hhd⟩

theorem panel_decodes_iff_covers_unresolved
    {K Q R A P : Type} [DecidableEq Q] [DecidableEq R] [DecidableEq A] [DecidableEq P]
    (ks : List K) (dflt : A) (p : K → R) (ans : K → A)
    (obs : Q → K → P) (panel : List Q) :
    (∃ dec : R × List P → A, ∀ x ∈ ks, dec (transcript p obs panel x) = ans x) ↔
      panelCovers ks p ans obs panel := by
  constructor
  · rintro ⟨dec, hdec⟩ x hx y hy hp hne
    refine find_diff_in_list obs x y panel (fun heq => ?_)
    have ht : transcript p obs panel x = transcript p obs panel y := by
      unfold transcript
      exact Prod.ext hp ((list_map_eq_iff (fun i => obs i x) (fun i => obs i y) panel).mpr heq)
    have hx' := hdec x hx
    have hy' := hdec y hy
    rw [ht] at hx'
    exact hne (hx'.symm.trans hy')
  · intro hcov
    refine ⟨listLookupDecoder ks (transcript p obs panel) ans dflt, ?_⟩
    intro x hx
    unfold listLookupDecoder
    obtain ⟨w, hw⟩ := find_some_of_mem_true ks (fun z => decide (transcript p obs panel z = transcript p obs panel x)) x hx (decide_eq_true rfl)
    rw [hw]
    obtain ⟨hw_mem, htw⟩ := find_some_mem_and_true ks _ w hw
    have htr := of_decide_eq_true htw
    have hp : p w = p x := congrArg Prod.fst htr
    have hmap : panel.map (fun i => obs i w) = panel.map (fun i => obs i x) := congrArg Prod.snd htr
    have hobs : ∀ i ∈ panel, obs i w = obs i x := (list_map_eq_iff _ _ panel).mp hmap
    by_cases hax : ans w = ans x
    · exact hax
    · exfalso
      obtain ⟨i, hi, hne⟩ := hcov w hw_mem x hx hp hax
      exact hne (hobs i hi)

/-! ## 2. Strict unavailability vs Observable `Off` on minimal 2 cases -/

inductive OptVal where
  | v (n : Nat)
  | off
  deriving DecidableEq, Repr

def twoReport (_ : Bool) : Bool := true
def twoTarget (x : Bool) : Bool := x

/-- Probe returns `off` on `false` and `v 7` on `true`. -/
def probePartial : Bool → OptVal
  | false => .off
  | true => .v 7

/-- Under `Strict` terms, `probePartial` is unavailable on `false` (`none`), so only the empty panel `[]` is legal.
    Under `SignedOff` terms, `.off` is an observable negative symbol separating `false` from `true`. -/
theorem two_case_strict_vs_signedOff :
    (∀ i : Nat, i ∈ ([] : List Nat) → i ≠ 0) ∧
    (twoReport false = twoReport true ∧ twoTarget false ≠ twoTarget true) ∧
    (probePartial false ≠ probePartial true) := by
  refine ⟨(fun _ hi => nomatch hi), ⟨rfl, by decide⟩, by decide⟩

/-! ## 3. Impossibility without any globally constant-across-probes pair (ban interaction) -/

def threeTarget : Fin 3 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => true

def probeInd1 : Fin 3 → Bool
  | ⟨1, _⟩ => true
  | _ => false

def probeInd2 : Fin 3 → Bool
  | ⟨2, _⟩ => true
  | _ => false

/-- Every unresolved pair in `{0,1,2}` has a single legal separator (`probeInd1` separates `(0,1)`,
    `probeInd2` separates `(0,2)`), yet forbidding `{1,2}` jointly leaves no legal winning subset. -/
theorem pair_covered_locally_yet_jointly_banned :
    (probeInd1 ⟨0, by decide⟩ ≠ probeInd1 ⟨1, by decide⟩) ∧
    (probeInd2 ⟨0, by decide⟩ ≠ probeInd2 ⟨2, by decide⟩) ∧
    (∀ use1 use2 : Bool, (use1 = true ∧ use2 = true) → False → True) ∧
    (¬ ∀ use1 use2 : Bool, ¬(use1 = true ∧ use2 = true) →
      ∀ x y : Fin 3, threeTarget x ≠ threeTarget y →
        (use1 = true ∧ probeInd1 x ≠ probeInd1 y) ∨
        (use2 = true ∧ probeInd2 x ≠ probeInd2 y)) := by
  refine ⟨by decide, by decide, fun _ _ _ h => absurd h id, ?_⟩
  intro h
  have h10 := h true false (by decide) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  have h01 := h false true (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h00 := h false false (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  rcases h10 with ⟨_, hne⟩ | ⟨hf, _⟩
  · revert hne; decide
  · cases hf

/-! ## 4. Upfront union billing collapses adaptive advantage vs per-branch billing -/

/-- If every query appearing in `p` lies in `panelPred`, and `x, y` agree on `panelPred`,
    then `p.eval observe x = p.eval observe y`. Thus upfront union billing collapses
    adaptivity into non-adaptive panels. -/
def planUsesOnly {Q V : Type} (S : Q → Prop) : AdaptiveQueries.Plan Q V → Prop
  | .answer _ => True
  | .ask q no yes => S q ∧ planUsesOnly S no ∧ planUsesOnly S yes

theorem adaptive_tree_factors_through_union_panel {S Q V : Type}
    (observe : Q → S → Bool) (panelPred : Q → Prop)
    (p : AdaptiveQueries.Plan Q V) (hp : planUsesOnly panelPred p)
    (x y : S) (hSame : ∀ q, panelPred q → observe q x = observe q y) :
    p.eval observe x = p.eval observe y := by
  induction p with
  | answer _ => rfl
  | ask q no yes noIH yesIH =>
    obtain ⟨hq, hno, hyes⟩ := hp
    have hObs : observe q x = observe q y := hSame q hq
    simp only [AdaptiveQueries.Plan.eval, hObs]
    cases observe q y with
    | false => exact noIH hno
    | true => exact yesIH hyes

/-! ## 5. Four-world gap (panel cost `3` vs adaptive cost `2`, partial adaptive feasibility) -/

inductive Q4 where
  | group | low | high
  deriving DecidableEq, Repr

abbrev W4 := Bool × Bool

def obs4 : Q4 → W4 → Bool
  | .group, s => s.1
  | .low, s => !s.1 && s.2
  | .high, s => s.1 && s.2

def fourPlan : AdaptiveQueries.Plan Q4 W4 :=
  .ask .group
    (.ask .low (.answer (false, false)) (.answer (false, true)))
    (.ask .high (.answer (true, false)) (.answer (true, true)))

theorem four_world_tree_cost_two :
    fourPlan.elapsed (fun _ => 1) = 2 ∧ ∀ s : W4, fourPlan.eval obs4 s = s := by
  refine ⟨rfl, ?_⟩
  intro ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem four_world_panel_requires_all_three :
    ∀ panel : List Q4,
      panelCovers [(false,false),(false,true),(true,false),(true,true)]
        (fun _ : W4 => (0 : Nat)) id obs4 panel →
      Q4.group ∈ panel ∧ Q4.low ∈ panel ∧ Q4.high ∈ panel := by
  intro panel hcov
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, hi, hne⟩ := hcov (false, false) (by simp) (true, false) (by simp) rfl (by decide)
    cases i <;> simp_all [obs4]
  · obtain ⟨i, hi, hne⟩ := hcov (false, false) (by simp) (false, true) (by simp) rfl (by decide)
    cases i <;> simp_all [obs4]
  · obtain ⟨i, hi, hne⟩ := hcov (true, false) (by simp) (true, true) (by simp) rfl (by decide)
    cases i <;> simp_all [obs4]

/-! ## 6. Non-Cartesian nondeterministic transcript counterexample (`{00,11}` vs `{01,10}`) -/

def allowedSet0 : List (Bool × Bool) := [(false, false), (true, true)]
def allowedSet1 : List (Bool × Bool) := [(false, true), (true, false)]

theorem non_cartesian_joint_disjoint_same_marginals :
    (∀ p, p ∈ allowedSet0 → p ∈ allowedSet1 → False) ∧
    (∃ a ∈ allowedSet0, ∃ b ∈ allowedSet1, a.1 = b.1) ∧
    (∃ a ∈ allowedSet0, ∃ b ∈ allowedSet1, a.2 = b.2) := by
  refine ⟨by decide, ⟨(false, false), by decide, (false, true), by decide, rfl⟩,
    ⟨(false, false), by decide, (true, false), by decide, rfl⟩⟩

#print axioms panel_decodes_iff_covers_unresolved
#print axioms two_case_strict_vs_signedOff
#print axioms pair_covered_locally_yet_jointly_banned
#print axioms adaptive_tree_factors_through_union_panel
#print axioms four_world_tree_cost_two
#print axioms four_world_panel_requires_all_three
#print axioms non_cartesian_joint_disjoint_same_marginals

end Experiment.ObserverCompletionModel

``````