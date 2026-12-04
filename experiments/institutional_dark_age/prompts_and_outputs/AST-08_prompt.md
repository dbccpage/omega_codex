## Shared contract for every prompt

You are an adversarial research mathematician and software engineer reviewing the existing Omega Codex Atlas cognitive-warfare programme. Read the supplied review, then inspect relevant canonical source, claim ledgers, Lean declarations and reproducibility receipts in `dbccpage/omega_codex`, especially `atlas/archive/100_cognitive_warfare`. Do not import an unrelated architecture. Treat finite carrier `H`, questions `Q`, and scopes `K` as conditional test inputs, not universal ontology. Do not assume a global state, outside observer, universal time, probability measure, private truth oracle, or settled definition of intelligence. Explicitly name every additional assumption and each participant's accessible observations. Maintain `AuthorityEffect: None`.

Label statements `PROVED`, `CHECKED (exact)`, `SOURCE-REPORTED`, `MODEL-ASSUMED`, `CONJECTURE`, or `REFUTED`. A source-reported Lean theorem is not your own checked theorem until you replay it. A negative is as valuable as a positive. Include at least one minimal counterexample, independent checker, proof or falsifiable plan where applicable. End with an evidence ledger (`claim | scope | exact artifact | remaining debt`) and a decision (`retain | weaken | reject | unresolved`).

---
# TASK PROMPT (AST-08 — Adversarial Review)

## AST-08 — Novelty and theorem dependency audit [ADVERSARY]

Adopt the stance that the entire “dark-age” programme might merely rename elementary properties of finite functions, partitions and record access. Build a dependency graph between every proposed claim and the existing canonical Omega Codex theorems. For each claim, try to produce a smaller formulation with no institutional terminology. Mark it trivial, known/sourced, genuinely unproved, false or independently testable. Search specifically for equivocation between knowledge and decidability, public and private data, archived and retrievable records, possible and executed correction, and internal consistency and ground truth.

After stripping away trivialities, identify the *smallest* nontrivial proposition left to prove and the *cheapest* decisive experiment. Do not defend the programme out of sympathy. If nothing survives, say so with a technical reason.

**Acceptance:** explicit dependency and redundancy ledger, sharpest remaining question, exact falsifier, compact answer.

## Mandatory Adversarial Review Mandate (Prompt 1 §4)

Attack **both** our consolidated dossier (`institutional_dark_age_review.md`, `sources/*`, `finite_checks.py`) **and** Astra's new `AST-01` and `AST-02` answers supplied below (alongside the extracted code execution results and the canonical `omega_codex` `40baab7b` Lean/DAG baseline).

Require every objection to identify the **exact claim ID, section, theorem/function name, or assertion** it attacks. Agreement between model calls does not count as independent verification.

Specifically search for and identify:
1. **False claims and explicit counterexamples** (including subtle edge cases in `AST-01`/`ast01.py`, `AST-02`/`ast02.rs`, or the original dossier claims `R1`–`R7` / `CL-01`–`CL-13` / Grok claims).
2. **Missing assumptions or noncomposing transformations** (e.g., whether `AST-01` actually composes across challenges or restricts to one-shot review; whether `AST-01`'s volume metric `1,2,3` is pure copy duplication; whether `ast02.rs` omits per-fiber non-adaptive panels, dynamic/unlocking probe permissions, non-deterministic probes, or target-per-coordinate partiality).
3. **Hidden access to old public records or reference answers** (inspect `ast01.py::review`, `port`, `emit` dest fields, `ast02.rs::load`/`node`/`panel_opt`, and public-vs-desk visibility).
4. **Confusion between a target's recoverability and knowledge of an institution's capabilities** (test whether `AST-01`'s grant-register diagnosis or `AST-02` §5 `Keep` vs `Drop` fixture earns institutional capability diagnosis without hidden fixture knowledge).
5. **Definitions that build the intended conclusion into the model** (check whether `AST-01`'s `1,2,3` copies, `tab` port projection, single-shot journal gate, or `AST-02`'s total `p`/target requirements smuggle conclusions into definitions).
6. **Existing results presented as new contributions** (compare symbol-by-symbol against `omega_codex@40baab7b`: `InstitutionsCore.lean`, `Papers009to014.lean`, `AdaptiveQueries.lean`, `CheckedArchive.lean`, `CertifiedGuardedTransitionPlanner.lean`, `InquiryBoundary.lean`, `ReportDescent.lean`, `ReportClosure.lean`, `InstitutionalCorrection.lean`, `SuppressionEdition.lean`).
7. **The smallest surviving result and its remaining proof or implementation obligations** (strip away restatements of `recoverable_iff_fiber_constant`, `shared_ancestry_same_kernel`, and `timed_feasible_split`; state bluntly what nontrivial content survives and what exact proofs, negative tests, or code repairs are still owed before candidate derivation or integration).

Remember: lean `4.33.0` (`UpstreamBaseline` modules in `00_sources/omega_codex_snapshots/`) WAS verified by local `lake build` (`14` jobs passing, axioms within `{propext, Quot.sound}`); and preliminary execution of `ast01.py` (288 trials, exit 0) and `ast02.rs` (3 tests, exit 0) is attached below — remember passing self-tests only check what those assertions check, not completeness or correspondence!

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
# ROUND 1 SUBSTANTIVE REQUESTS AND RESPONSES UNDER REVIEW

> Note on exact request reconstruction: Both `AST-01_prompt.md` and `AST-02_prompt.md` end with the byte-for-byte identical `# SUPPLIED SOURCE PACKET` included in full in the final section below (SHA-256 verified identical across both requests). Thus every token of both submitted requests and both raw responses is supplied without truncation.

## Request 1 (`AST-01`) — Header, Task Prompt, and Clarifications
``````markdown
## Shared contract for every prompt

You are an adversarial research mathematician and software engineer reviewing the existing Omega Codex Atlas cognitive-warfare programme. Read the supplied review, then inspect relevant canonical source, claim ledgers, Lean declarations and reproducibility receipts in `dbccpage/omega_codex`, especially `atlas/archive/100_cognitive_warfare`. Do not import an unrelated architecture. Treat finite carrier `H`, questions `Q`, and scopes `K` as conditional test inputs, not universal ontology. Do not assume a global state, outside observer, universal time, probability measure, private truth oracle, or settled definition of intelligence. Explicitly name every additional assumption and each participant's accessible observations. Maintain `AuthorityEffect: None`.

Label statements `PROVED`, `CHECKED (exact)`, `SOURCE-REPORTED`, `MODEL-ASSUMED`, `CONJECTURE`, or `REFUTED`. A source-reported Lean theorem is not your own checked theorem until you replay it. A negative is as valuable as a positive. Include at least one minimal counterexample, independent checker, proof or falsifiable plan where applicable. End with an evidence ledger (`claim | scope | exact artifact | remaining debt`) and a decision (`retain | weaken | reject | unresolved`).

---
# TASK PROMPT (AST-01)

## AST-01 — An actual finite institution, not merely a chain of maps [TOP PRIORITY]

The supplied discussion establishes a genuine deterministic coarsening `H={0,1,2}`, `q_A=[h=0]`, `q_B=[h=1]`, `r1=id`, `r2=q_A`, `r3=constant`, with fixed-question recoverability counts 2→1→0. It does NOT establish that an institution ever issued an erroneous conclusion or corrected it.

Construct the smallest *executable* institutional state machine with typed source records, public reports, retained/private records, admitted observations, challenge triggers, authorized decision rules, bounded resources and append-only correction receipts. Specify one concrete `h*`, one initially issued mistaken claim, and at least two possible outcomes: correction executed and correction blocked. Require each stage to satisfy an explicit nontrivial local obligation. Demonstrate, rather than assume, a public-volume increase and distinct retained, obtainable and operational correction properties.

Show how an earlier fully informative public report might defeat the claimed loss when accessible; supply a model of access/correspondence if not. Prove only the properties that actually hold, and minimize the example under clearly stated rules. Provide self-contained Python and, if justified, a minimal Lean statement. Do not call information loss “intelligence decline.”

**Acceptance:** concrete machine state, transition trace, assertion falsity checked on a witness, challenge/update trace, minimal counterexample, report/archive accessibility semantics, independent test.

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
## Mandatory Experiment Clarifications & Omega Codex Constraints (Append to Request)

1. Finite carriers are declared test models. Do not promote them into a universal state space or assume an observer outside the system.
2. Distinguish identifying an institution's existing correction capability from supplying information that repairs its capability. These are different experiments.
3. Distinguish a published function table from an observed report value for an actual case. State exactly what was published, retained, accessible, and aligned across records.
4. Separate recoverability from retained records, recovery through feasible inquiry, executable correction procedures, and corrections actually performed.
5. State the quantifiers. "Some run succeeds" is different from "one admissible procedure succeeds on every case in the declared scope."
6. Keep budget exhaustion, missing evidence, blocked action, and proved impossibility distinct.
7. Reference answers used by a finite checker must not leak into the institution's observation interface.
8. The earlier claim `q_A AND q_B` is false on every history in the proposed three-history carrier. Correcting that conjunction does not require distinguishing those histories. Replace that example if it cannot support the claimed correction task.
9. Supply proofs, executable constructions, explicit failed cases, and assumptions. Do not merely restate definitions as necessary-and-sufficient theorems.

### Repository & Verification Engineering Constraints (`dbccpage/omega_codex` at `origin/main` `40baab7b09c37182eba90b447afddadae48c2daa`)
- **Vocabulary (`AGENTS.md`):** Use **terms** (never "admission", "presupposition", "known condition", "first principles", or "transcendental") for any newly introduced rule/contract predicates, while citing existing canonical symbol names (`ScopedWarrant`, `FiberConstant`, `HasReportDecoder`, `Image`, `Recoverable`, `TimedFeasible`, `appendChecked`, etc.) verbatim when mapping to upstream Lean/Rust modules.
- **Lean toolchain & axioms:** If supplying Lean code, target **`leanprover/lean4:v4.33.0`** core-only (no Mathlib, axioms strictly within `{propext, Quot.sound}`, zero `Classical.choice`, zero `sorry`, zero `native_decide`). Notice `omega_codex` uses Lean 4.33.0 (`archive` historical drafts mentioned 4.35.0 before porting to `lean4/CognitiveWarfare/`).
- **Exact discrete arithmetic:** No floating-point arithmetic anywhere; use exact integers, rationals, Booleans, and finite discrete enumerations.
- **No self-certified flags:** Any supplied Python check must reconstruct the claimed property directly from state/trace/record inputs and must not rely on a pre-populated `success=true` field.

---
``````

### Response 1 Metadata (`AST-01`)
``````json
{
  "call_id": "AST-01",
  "started_utc": "2026-11-19T05:51:02.3559156Z",
  "completed_utc": "2026-11-19T06:02:20.9226380Z",
  "elapsed_seconds": 678.56,
  "endpoint": "https://api.openai.com/v1/responses",
  "http_status": 200,
  "response_id": "resp_0fdb4ee40e8ca57c006afe8e46e7e487d2bb179b3d920d122a",
  "requested_model": "gpt-6.2-astra",
  "returned_model": "gpt-6.2-astra",
  "settings": {
    "reasoning_effort": "max",
    "max_output_tokens": 64000,
    "timeout_sec": 1800
  },
  "returned_reasoning": {
    "context": "all_turns",
    "effort": "max",
    "mode": "standard",
    "summary": null
  },
  "status": "completed",
  "incomplete_details": null,
  "error": null,
  "usage": {
    "input_tokens": 85403,
    "input_tokens_details": {
      "cache_write_tokens": 85400,
      "cache_write_tokens_details": {
        "ttl_12h_tokens": 0,
        "ttl_30m_tokens": 85400
      },
      "cached_tokens": 0
    },
    "output_tokens": 28030,
    "output_tokens_details": {
      "reasoning_tokens": 21072
    },
    "total_tokens": 113433
  },
  "safe_response_headers": {
    "x-request-id": "req_0f43af48753840fabbb8cca4b4d5162e",
    "openai-processing-ms": "675702",
    "openai-version": "2020-10-01",
    "Date": "Thu, 19 Nov 2026 06:02:18 GMT"
  },
  "request_file": "AST-01_request.json",
  "request_sha256": "ee227b4a68e21005fc294ef4fd835ab4f6738c93d6c3c2d5f94a9bf63b594db9",
  "response_file": "AST-01_response.json",
  "response_sha256": "bae1391a3e362d96aba4bb879cf35a302908585223032b590b7bd873f8d1a035",
  "output_file": "AST-01_output.md",
  "output_sha256": "8053ebff9593cd41babd94219291a811f174a95985b09627c5de1c3391f0d063",
  "input_chars": 327070,
  "output_chars": 26814
}
``````

### Raw Response 1 (`AST-01_output.md`)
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

---

## Request 2 (`AST-02`) — Header, Task Prompt, and Clarifications
``````markdown
## Shared contract for every prompt

You are an adversarial research mathematician and software engineer reviewing the existing Omega Codex Atlas cognitive-warfare programme. Read the supplied review, then inspect relevant canonical source, claim ledgers, Lean declarations and reproducibility receipts in `dbccpage/omega_codex`, especially `atlas/archive/100_cognitive_warfare`. Do not import an unrelated architecture. Treat finite carrier `H`, questions `Q`, and scopes `K` as conditional test inputs, not universal ontology. Do not assume a global state, outside observer, universal time, probability measure, private truth oracle, or settled definition of intelligence. Explicitly name every additional assumption and each participant's accessible observations. Maintain `AuthorityEffect: None`.

Label statements `PROVED`, `CHECKED (exact)`, `SOURCE-REPORTED`, `MODEL-ASSUMED`, `CONJECTURE`, or `REFUTED`. A source-reported Lean theorem is not your own checked theorem until you replay it. A negative is as valuable as a positive. Include at least one minimal counterexample, independent checker, proof or falsifiable plan where applicable. End with an evidence ledger (`claim | scope | exact artifact | remaining debt`) and a decision (`retain | weaken | reject | unresolved`).

---
# TASK PROMPT (AST-02)

## AST-02 — Admissible observer completion: exact finite calculus

Let `K` be a finite admitted carrier, `p:K→R` an accessible report, `Q={q1,…,qm}` a predeclared family of target questions. Let `O` be a finite set of admissible probes, each a function with declared availability, cost, provenance and authorization requirements. An unresolved pair is collapsed by `p` and separated by at least one `q∈Q`.

Prove or refute: a non-adaptive bundle of probes restores factorization for every `q∈Q` exactly when it covers all unresolved pairs. Derive an exact minimum-cost algorithm, exhaustive certificate checker, and refusal outcome when no admissible bundle meets the budget. Then test whether an *adaptive* probe policy can be cheaper and under what response semantics. Account for probes that are unavailable on some histories, for inconsistent records, and for claims where even the target question cannot be operationally evaluated.

Explain precisely how this relates, or fails to relate, to existing Omega Codex observer-completion / projection-obstruction results. No theorem may assert universal minimal one-bit completion unless proved over a named admissible probe family.

**Acceptance:** proof or decisive counterexample, exact implementation, negative fixture, budget-exhausted distinct from impossible, scoped relation to canonical source.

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
## Mandatory Experiment Clarifications & Omega Codex Constraints (Append to Request)

1. Finite carriers are declared test models. Do not promote them into a universal state space or assume an observer outside the system.
2. Distinguish identifying an institution's existing correction capability from supplying information that repairs its capability. These are different experiments.
3. Distinguish a published function table from an observed report value for an actual case. State exactly what was published, retained, accessible, and aligned across records.
4. Separate recoverability from retained records, recovery through feasible inquiry, executable correction procedures, and corrections actually performed.
5. State the quantifiers. "Some run succeeds" is different from "one admissible procedure succeeds on every case in the declared scope."
6. Keep budget exhaustion, missing evidence, blocked action, and proved impossibility distinct.
7. Reference answers used by a finite checker must not leak into the institution's observation interface.
8. The earlier claim `q_A AND q_B` is false on every history in the proposed three-history carrier. Correcting that conjunction does not require distinguishing those histories. Replace that example if it cannot support the claimed correction task.
9. Supply proofs, executable constructions, explicit failed cases, and assumptions. Do not merely restate definitions as necessary-and-sufficient theorems.

### Repository & Verification Engineering Constraints (`dbccpage/omega_codex` at `origin/main` `40baab7b09c37182eba90b447afddadae48c2daa`)
- **Vocabulary (`AGENTS.md`):** Use **terms** (never "admission", "presupposition", "known condition", "first principles", or "transcendental") for any newly introduced rule/contract predicates, while citing existing canonical symbol names (`ScopedWarrant`, `FiberConstant`, `HasReportDecoder`, `Image`, `Recoverable`, `TimedFeasible`, `appendChecked`, etc.) verbatim when mapping to upstream Lean/Rust modules.
- **Lean toolchain & axioms:** If supplying Lean code, target **`leanprover/lean4:v4.33.0`** core-only (no Mathlib, axioms strictly within `{propext, Quot.sound}`, zero `Classical.choice`, zero `sorry`, zero `native_decide`). Notice `omega_codex` uses Lean 4.33.0 (`archive` historical drafts mentioned 4.35.0 before porting to `lean4/CognitiveWarfare/`).
- **Exact discrete arithmetic:** No floating-point arithmetic anywhere; use exact integers, rationals, Booleans, and finite discrete enumerations.
- **No self-certified flags:** Any supplied Python check must reconstruct the claimed property directly from state/trace/record inputs and must not rely on a pre-populated `success=true` field.

---
``````

### Response 2 Metadata (`AST-02`)
``````json
{
  "call_id": "AST-02",
  "started_utc": "2026-11-19T05:51:02.6570196Z",
  "completed_utc": "2026-11-19T06:00:56.2400255Z",
  "elapsed_seconds": 593.56,
  "endpoint": "https://api.openai.com/v1/responses",
  "http_status": 200,
  "response_id": "resp_063adbaf6fb0da97006afe8e476e7c87d2b44e3044ce16df88",
  "requested_model": "gpt-6.2-astra",
  "returned_model": "gpt-6.2-astra",
  "settings": {
    "reasoning_effort": "max",
    "max_output_tokens": 64000,
    "timeout_sec": 1800
  },
  "returned_reasoning": {
    "context": "all_turns",
    "effort": "max",
    "mode": "standard",
    "summary": null
  },
  "status": "completed",
  "incomplete_details": null,
  "error": null,
  "usage": {
    "input_tokens": 85372,
    "input_tokens_details": {
      "cache_write_tokens": 85369,
      "cache_write_tokens_details": {
        "ttl_12h_tokens": 0,
        "ttl_30m_tokens": 85369
      },
      "cached_tokens": 0
    },
    "output_tokens": 28307,
    "output_tokens_details": {
      "reasoning_tokens": 17871
    },
    "total_tokens": 113679
  },
  "safe_response_headers": {
    "x-request-id": "req_42ed8146e12d4a7b823a568fc2581198",
    "openai-processing-ms": "589020",
    "openai-version": "2020-10-01",
    "Date": "Thu, 19 Nov 2026 06:00:52 GMT"
  },
  "request_file": "AST-02_request.json",
  "request_sha256": "3ed226ee56a88c98eba9404cbc0de8d505f74fe96c497b9a9ab2267b8539b2cb",
  "response_file": "AST-02_response.json",
  "response_sha256": "94a51151ddf8daae54c255b7ea3455b1c9d86fceec16c024700da0c017ac78ff",
  "output_file": "AST-02_output.md",
  "output_sha256": "b890956b35259cb752a48c7a2127131edca3afb5dbd01cf01883788f26fb4122",
  "input_chars": 326866,
  "output_chars": 40183
}
``````

### Raw Response 2 (`AST-02_output.md`)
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

---
# ACTUAL EXECUTION RESULTS ALREADY AVAILABLE (Isolated Replays)

## 1. Bundle `finite_checks.py` Isolated Replay Receipt
``````json
{
  "python_version": "Python 3.14.2",
  "command": "python finite_checks.py",
  "working_directory": "C:\\Users\\a343o\\Downloads\\institutional_dark_age_experiment\\00_sources\\bundle_replay",
  "exit_code": 0,
  "orig_sha256": "5be86630feca8b4957c36f02f163d5b719f150f6a7f9d9ec836ee246cf8b5a02",
  "replayed_sha256": "ab418812e2f7813400a6a83f00547741a62aa2dede67cab7d49e4375c7ac9d6a",
  "byte_identical": false,
  "json_structurally_equal": true,
  "replayed_receipt": {
    "evidence_type": "CHECKED_EXACT_FINITE_PYTHON",
    "carrier_three": {
      "H": [
        0,
        1,
        2
      ],
      "q_A": [
        1,
        0,
        0
      ],
      "q_B": [
        0,
        1,
        0
      ],
      "r1": [
        0,
        1,
        2
      ],
      "r2": [
        1,
        0,
        0
      ],
      "r3": [
        0,
        0,
        0
      ]
    },
    "recoverable_question_counts": [
      2,
      1,
      0
    ],
    "genuine_composition": true,
    "highbit_parity_composition_false": true,
    "counterexample_pair_to_factorization": [
      0,
      1
    ],
    "searched_partition_carrier_sizes": {
      "1": false,
      "2": false,
      "3": true
    },
    "minimality_scope": "fixed two distinct nonconstant binary target questions; deterministic report postcomposition; three successive retained maps",
    "self_selected_singleton_masks_split": true,
    "public_initial_identity_preserves_targets_if_cumulative": true,
    "qB_probe_resolves_r2_split": true,
    "qA_probe_redundant_for_qB": true,
    "qA_and_qB_conjunction_unrealizable_in_H": true,
    "limits": "No proof of historical decline, no model of actual knowledge, no runtime institutional correction verification."
  }
}
``````

## 2. Isolated Replay of Model-Produced `ast01.py` and `ast02.rs`
``````json
{
  "executed_utc": "2026-11-19T06:03:33.0840395Z",
  "ast01_py": {
    "source_sha256": "d9623d03296aa638e0c69f2401252b7a4f8d1819b837be47ce6f550875074ae2",
    "python_version": "Python 3.14.2",
    "command": "python ast01.py",
    "exit_code": 0,
    "stdout": "trial count: 288\r\nexecuted: (Row(k='S7/d', q='B', rev=0, parent=-1, writer='registrar', bit=0, basis=(Form(k='S7/d', q='B', tick=0),)), Row(k='S7/d', q='B', rev=1, parent=0, writer='editor', bit=1, basis=(Ticket(k='S7/d', q='B', rev=0, sender='auditor'), Work(k='S7/d', cut=2, mark='regular'), (Call(k='S7/d', field='tab', reply=Obs(k='S7/d', field='tab', value='main')),), Grant(k='S7/d', q='B', parent=0, writer='editor'))))\r\nblocked: (Attempt(ticket=Ticket(k='S7/d', q='B', rev=0, sender='auditor'), calls=(Call(k='S7/d', field='tab', reply=Obs(k='S7/d', field='tab', value='main')),), note='write-denied'),) (Row(k='S7/d', q='B', rev=0, parent=-1, writer='registrar', bit=0, basis=(Form(k='S7/d', q='B', tick=0),)),)\r\n",
    "stderr": ""
  },
  "ast02_rs": {
    "source_sha256": "856f78391a1fc2bc7a4a102d5c5889ae4c58fd2f03cbd6e18520f032c121c9a2",
    "rustc_version": "rustc 1.99.0 (b940084d7 2026-09-28)",
    "compile_command": "rustc --edition=2021 --test ast02.rs -o ast02_test.exe",
    "compile_exit_code": 0,
    "compile_stderr": "",
    "test_command": "ast02_test.exe",
    "test_exit_code": 0,
    "test_stdout": "\nrunning 3 tests\ntest tests::invalid_books ... ok\ntest tests::refusals_and_costs ... ok\ntest tests::four ... ok\n\ntest result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s\n\n",
    "test_stderr": ""
  }
}
``````

---
# SUPPLIED SOURCE PACKET (Verbatim Bundle & Canonical Omega Codex Origin/Main 40baab7b)

## Bundle Replay Note
`finite_checks.py` was replayed in an isolated directory (`00_sources/bundle_replay/`) before sending this request; `json_structurally_equal=true` against `finite_checks_receipt.json` (only LF vs CRLF line endings differed).

## Resolved Archive Path Aliases (from `atlas/archive/RENAME_MAP.md`)
- `atlas/archive/002_cognitive_warfare` -> `atlas/archive/100_cognitive_warfare`
- Paper 002 -> `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know`
- Paper 009 -> `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity`
- Paper 010 -> `atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions`
- Paper 011 -> `atlas/archive/100_cognitive_warfare/120_institutions_shared_warrant_and_suppression_of_correction`

## Part A: Supplied Bundle Files (Verbatim)
### Bundle File: `README.md` (SHA-256: `b51f2fee43c53fb76732efbf03d24cecfb28f57f6e188153ea4423c73a776258`)
``````markdown
# Institutional Dark-Age Research Review — Archive Contents

Start with `institutional_dark_age_review.md` (reviewer, adversary, author response, corrected math, claim ledger). For escalations, use `astra_questions.md` (eight standalone prompts). For unedited historical source materials, use `sources/`; `source_record_verbatim.md` is a consolidated reading companion. `finite_checks.py` produces `finite_checks_receipt.json` and runs an exact finite checker with only the Python standard library.

The original three uploaded documents have not been modified; their SHA-256 hashes are recorded in the main review. In the consolidated source record, display-oriented line endings may be normalized; `sources/` are the authoritative byte-identical copies.

**This is a research review, not an empirical demonstration of historical institutional collapse.**

``````

### Bundle File: `institutional_dark_age_review.md` (SHA-256: `cd99a59a71f8ef4d2524835c9f271a3d9be150b9e62e5fefa9d5c6acf8f6c779`)
``````markdown
# Institutional Epistemic Decline: Consolidated Research Review and Adversarial Dossier

**Working title:** *When information production rises while correction capability falls*  
**Programme:** Omega Codex · Atlas · Cognitive Warfare · Institutions That Can Know · LGGR · Observer Completion  
**Review edition:** 0.1, 2026-11-19  
**Disposition:** Finite obstruction established under explicit restrictions; institutional learning/correction theorem and any public-media application remain open.  
**Purpose:** Reorganize the supplied Grok discussion into a reviewer position, adversarial attacks, substantive replies, corrected mathematics, reproducible checks, and questions for Astra/Codex.

> **Evidence discipline.** `PROVED (in dossier)` means a stated finite proposition follows by an included argument. `CHECKED (exact)` refers to the reproducible `finite_checks.py` run. `SOURCE-REPORTED` means an uploaded document says a Lean theorem or experiment exists; it has **not** been independently rebuilt for this dossier. `MODEL-ASSUMED` identifies an explicit choice of carrier, question, observation, or rule. `CONJECTURE` means an untested extension. `REFUTED` means an explicit counterexample invalidates a claim as formulated. These labels must not be silently upgraded.

## Executive judgment

**Research question.** Can an institution follow locally valid procedures, produce ever more reports, and nevertheless lose the ability to preserve, recover, challenge, or revise distinctions needed for previously declared questions? When can an embedded evaluator recognize that loss from the records it can access?

**Reviewer position:** Yes, there are sound finite examples of *report insufficiency* and *monotone information loss* under deterministic coarsening. Publicly identical institutional transcripts can be consistent with different privately retained correction capabilities. These claims are mathematical but conditional. No empirical claim about CNN, scientific institutions, society, or a historical “dark age” is proved here.

**Adversary position:** These are elementary factorization properties dressed as a theory of institutions unless the model earns genuine institutional decisions, corrections, budgets, feasible probes, honest comparisons, and observable tests. Grok repeatedly conflated a report, a retained ledger, an admissible future observation, and an actually executed correction. His initial “progressive” construction did not compose, and his latest correction still leaks information through the proposed public archive.

**Response / synthesis:** Retain the exact factorization core; abandon claims of a completed “Dark-Age Theorem.” Build a *finite institutional correction protocol* on top of it. Separately test the observational problem: given restricted records and allowed probes, which differences in correction capacity can be *distinguished*? For any empirical application, pre-register scope and questions, keep independent provenance, and test genuinely competitive baselines.

**Most important open result:** An admissibility- and cost-constrained **observer-completion theorem** for detecting or restoring institutional correction capacity, with a proof obligation separating recoverability from operational execution.

---

## 1. Source custody, reading order, and the argument's evolution

All three uploaded files are preserved unchanged in `sources/`. The companion `source_record_verbatim.md` reproduces them in a stated reading order. Source line ranges below refer to the uploaded originals, not to synthetic page numbers.

| ID | Uploaded source | Role | Principal material |
|---|---|---|---|
| S0 | `dark_age(1).md` | Grok's original synthesis | Fiber sufficiency; eight classes of monitors; 27-case constructed experiment; process-witness nonidentifiability; limits of empirical generalization. |
| S1 | `dark_age_discussion.md` | Human–assistant critical exchange, arranged as three successive reviews | First reviewer critique, seven questions, second critique, four new questions, composition objection, three final challenges and proposed three-state repair. |
| S2 | `dark_age_grok_answers_001(1).md` | Grok prompt/answer record, rounds 1–3 | Seven first questions/answers; four second questions/answers; three third questions/answers, including latest three-state composition claim. |

### Chronological crosswalk (do not mistake a later answer for an earlier proof)

| Round | What was asked | Grok's response | Review disposition |
|---|---|---|---|
| 0: foundational extraction | What in existing Atlas research could operationalize “information abundance with declining knowledge”? | Split fibers, shared ancestry, false consensus, suppressed dissent, proxy drift, witness protocols (`S0:1–339`). | Sound research agenda; no institutional or sociological theorem. |
| 1: seven questions | Observability, dark-age condition, local-to-global failure, manipulable metrics, improving/collapsing institutions, news pilot, common necessary condition (`S2:5–59`). | Two-institution indistinguishability; a compound “capacity” metric; four-state toy; institution-chosen `(K,q)`; article proposal (`S2:62–347`). | Observer indistinguishability survives; compound metric, measurement fix, experimental inference do not. `S1:165–305`. |
| 2: four challenges | Fix self-selected scope; demonstrate actual progressive collapse; separate retained/future/operational correction; propose a finite institution theorem (`S2:349–420`). | Precommitment, high-bit→parity→constant, three properties, claimed theorem (`S2:421–610`). | Precommitment helps comparability but not adequacy; high-bit→parity is **not** a compositional chain. `S1:432–551`. |
| 3: three challenges | Repair composition with a three-history carrier; add decisions and budgets; ask what is observable (`S2:613–669`). | Correct coarsening chain and 2→1→0 question count, plus proposed public emissions and a “qA AND qB” past decision (`S2:670–787`). | Composition repaired; operational case, public access semantics, output volume, minimal probe, and “mistake” still need repairs (review in §4–§6 of this dossier). |

**Transcription note.** In both the original round-one prompt lists the Question 6 and Question 7 headings are interleaved (`S2:43–59`, `S1:89–105`). The archive retains this byte-for-byte. The clean conceptual ordering here is Q1–Q7, with Q6 = public news experiment and Q7 = common necessary condition. No edited wording is attributed back to Grok.

---

## 2. Reviewer: main claims worth defending

### R1. Reports are not their warrant

Let `H` be an explicitly finite test carrier, `K ⊆ H` a declared, nonempty compatible family, `r: H → R` a presentation, and `q: H → B` a target question. Assume nonempty finite `B` and ordinary equality of target answers. Define:

\[
\mathrm{Warrant}_{K}(r,q)\iff
\forall x,y\in K,\;r(x)=r(y)\Longrightarrow q(x)=q(y).
\]

**PROVED (in dossier):** A decoder from the occupied image `r(K)` into `B` exists exactly when this condition holds. On each occupied report fiber, set the decoder to its unique `q`-value; conversely any decoder forces equal `q`-values on equal reports. This is **a statement about a specified question and a specified domain**, not an unconditional claim of knowledge or correctness.

A *split witness* is an explicit pair with `r(x)=r(y)` but `q(x)≠q(y)`. No post-processing of the same report can repair that split. Adding a genuinely new observation can.

**Source connection:** S0 describes `FiberConstant`, `ScopedWarrant`, `HasReportDecoder`, and named Lean evidence. The named results are `SOURCE-REPORTED` for this review; the elementary argument above is independent.

### R2. More copies do not imply more distinguishing power

Duplicating `r` into `(r,r, …,r)` leaves its equality kernel unchanged. Agreement among copies of a shared source does not create a witness for the lost distinction. **PROVED** for literal copies; actual social source-independence cannot be read off from shared citations alone.

### R3. Locally justified work may not meet the later question

A stage may be sufficient for its *declared local* query and inadequate for a different target query. This is a bounded local-to-global mismatch, not a theorem that every locally sound composition becomes wrong. To claim a *series of losses*, the actual transformations must compose and their target families must be held fixed.

### R4. Publication, retention, warrant, correction, learning are different

Preserve the following typed distinctions rather than collapsing them into one number:

| Object | Operational question | Not implied by it |
|---|---|---|
| `P_t`: published record | What was emitted, and what may a particular reader recover? | Internal retention, correctness, independent ancestry. |
| `R_t`: retained record | Which declared questions can be decoded without a new observation? | Recognition, review, execution. |
| `O_t`: allowed inquiry | What can be learned using admissible probes and a specified budget? | That the institution will request the probe. |
| `D_t`: decision procedure | Can it recognize a challenge, revise the answer, and append a valid update? | That it actually executes on time. |
| `E_t`: executed correction trace | Was a particular committed error corrected with a receipt? | General learning across novel questions. |

**MODEL-ASSUMED:** Any correction test requires at least a declared target or a witnessed discrepancy. Having sufficient bits for a question is not the same as having a correction policy.

### R5. An embedded evaluator is constrained by its accessible interface

Take two candidate institutional configurations `i,j` that are indistinguishable under available presentation `p` but differ in an institutional property `C`. An evaluator receiving only `p` cannot distinguish them. If a family of observations can be requested, the question becomes whether some *admissible, budgeted refinement* separates every `C`-different pair left collapsed by `p`.

The basic factorization fact is straightforward. The nontrivial programme is to identify allowed observations, authority, costs, adaptive inquiry, and epistemic status when the needed observations are not available.

### R6. Measurement consistency does not establish measurement adequacy

Precommitting `K`, `q`, sampling rules and evaluators blocks certain after-the-fact manipulations. It does **not** prove that the chosen questions measure correction competence, that the witness is complete, or that the results generalize. Constant `q` and convenient singleton scopes are exact counterexamples to self-selected sufficiency. The new challenge is a *bounded external-validity obligation*, not a universal score.

### R7. The “dark-age” label is a hypothesis, not a result

A defensible finite *pattern* is joint observation of increased production and reduced capacity to answer a fixed, meaningful question family under a specified probe budget. This does not, by itself, demonstrate cognitive warfare, bad motives, societal decline, or causation. Errors can be inadvertent; attributable deception requires a separate witnessed process.

---

## 3. Corrected mathematical kernel and independent finite checks

### 3.1 Why the original four-state chain failed

Grok's second-round proposal retained high bit first, parity second, and a constant third:

\[
a_1=(0,0,1,1),\quad a_2=(0,1,0,1),\quad a_3=(0,0,0,0).
\]

There cannot be `f` with `a₂=f∘a₁`, because `a₁(0)=a₁(1)` while `a₂(0)≠a₂(1)`. **REFUTED** as a post-composition chain. It is a succession of distinct views of the original carrier. For the *single high-bit target*, sufficiency is present at stage 1 and absent at both subsequent stages: a strictly decreasing three-value **binary** capacity has not been shown.

### 3.2 A genuine monotone chain (latest Grok answer, independently checked)

Use a three-history finite **test carrier** `H={0,1,2}` with two fixed nonconstant binary questions:

\[
q_A=[h=0]=(1,0,0),\qquad q_B=[h=1]=(0,1,0).
\]

Let the retained presentations be

\[
r_1=(0,1,2),\qquad r_2=q_A=(1,0,0),\qquad r_3=(0,0,0).
\]

Then `r₂=f₁∘r₁` and `r₃=f₂∘r₂` for an explicit relabeling `f₁` and constant `f₂`. Each later equality kernel is coarser. For **this fixed question family**, define the *question-recoverability count*

\[
C_Q(r)=\#\{q\in\{q_A,q_B\}:\mathrm{Warrant}_{H}(r,q)\}.
\]

| Stage | Partition of H defined by retained report | Recoverable fixed questions | `C_Q` |
|---|---|---|---:|
| `r₁` | `{0} | {1} | {2}` | `qA`, `qB` | 2 |
| `r₂` | `{0} | {1,2}` | `qA` only | 1 |
| `r₃` | `{0,1,2}` | Neither | 0 |

**PROVED/CHECKED (exact):** `2 > 1 > 0`. More generally, deterministic post-composition can only merge report fibers, so for a fixed `K` and fixed questions, the set of recoverable questions cannot increase. This is data-loss monotonicity, not a claim about the inevitable consequences of an evolving institution that can gather new information.

**Limited minimality:** With two histories there are only two equality partitions (separate or merged). For two distinct *nonconstant binary questions*, both induce the same partition; no deterministic coarsening chain can have `C_Q=2,1,0`. Three histories suffice. The `finite_checks.py` exhaustive enumeration confirms the absence of such chains on carriers of size 1 or 2 and gives a witness at size 3. **This minimality holds only for the precisely stated model**, not for all possible measures or dynamic institutions.

### 3.3 A one-observation completion lemma

For public/retained presentation `p`, question family `Q`, and admissible deterministic observations `o₁,…,o_m`, define the unresolved pair set:

\[
U(p,Q)=\{\{x,y\}\subseteq K:\;p(x)=p(y),\ \exists q\in Q,\ q(x)\ne q(y)\}.
\]

Let `S_j` be the subset of `U` separated by observation `o_j`. For a **non-adaptive joint observation bundle** indexed by `J`, all `Q` questions factor through `(p,(o_j)_{j∈J})` exactly when

\[
\bigcup_{j\in J}S_j=U(p,Q).
\]

**PROVED (in dossier):** The right side separates every target-different pair that `p` still collapses; the left side is precisely factorization on the enlarged presentation. Thus minimum-cost non-adaptive completion reduces to a finite set-cover instance with declared observation costs and permitted bundles. This is an algorithmic reduction, not an asserted complexity classification or a theorem about real-world inquiry.

For `p=r₂`, `q_B(1)≠q_B(2)` but `p(1)=p(2)`. A probe equal to `q_B` resolves that particular split in the test carrier; repeating `q_A` does not. `CHECKED (exact)`. A real observer cannot request `q_B` as an omniscient oracle merely by naming it: such a probe must be operationally supplied and permitted.

### 3.4 Public history is a distinct and potentially fatal objection

The latest Grok answer proposes publishing `r₁=(0,1,2)` and later erasing the distinctions from *internal* `r₂` and `r₃`. If a reader can still retrieve the full public `r₁` together with stable correspondence to the histories, that reader can still recover both `q_A` and `q_B`. `CHECKED (exact)`.

Therefore **loss of internal retention does not entail loss of public recoverability**. A defensible model must specify public archive access, cross-record alignment, retention/deletion, and which participants have which interface. Fresh labels and extra duplicate tokens do not remove an old publicly recoverable witness. Counting *report records* and *distinct report values* as the same “volume” measure is also invalid. In a synthetic example volume may grow by adding constant records while no new target information is gained; this is a logical possibility, not empirical evidence of knowledge decline.

### 3.5 A mistaken decision must actually be a mistake

Grok's last answer posits the earlier conclusion “`q_A` holds **and** `q_B` holds” on `H={0,1,2}`. There is **no** `h∈H` for which both are true. `CHECKED (exact)`. This could serve as an intentionally erroneous assertion, but Grok never supplies the issuance/justification rule, how it was accepted, what observation triggers a challenge, or why a locally valid stage emitted it. It is **not yet a demonstrated institutional correction trace**.

A suitable next finite test must specify an actual history `h*` within the declared compatible family, a prior published claim, an independently defined correction rule, and at least one run where a challenge is executed, not merely possible.

---

## 4. The adversary: attacks and reviewer responses

The following is an **adversarial role review in this dossier**, not testimony from independent human referees. “Response” refers to the revised research position, not an attempt to save every earlier formulation.

| ID | Adversarial attack | Reviewer/author response | Decision |
|---|---|---|---|
| A01 | “Knowledge” is smuggled in as a fixed `q` and complete `H` — precisely what an embedded participant may lack. | Use `H,K,q` only as finite audit contracts. Record who supplies them, what can be challenged, and whether they are accessible; do not infer an ontic global state. | **Concede** the epistemic interpretation gap; retain finite theorem. |
| A02 | The fiber condition is an elementary quotient/factorization lemma; it does not prove a new dark-age theory. | Correct. The novelty, if any, must lie in admissible institutional operations, evolving access rights, correction paths and empirical validation. | **Sustain** lemma; **withdraw** grand claim. |
| A03 | With identical public outputs, the decline is unobservable, so the hypothesis is unfalsifiable from public news alone. | True for that observational interface. Design controlled institutional traces or independent process probes; report underdetermination where those are absent. | **Concede** public-only limit. |
| A04 | If `r₁` was published and archived, future coarsening cannot destroy its publicly available distinction. | Exactly. Distinguish internal working memory, public cumulative archive, and the querying participant's effective access and correspondence. | **REFUTED** Grok's latest public-loss inference. |
| A05 | A locally sound stage can be made vacuously sound by choosing its own constant question. | Fix a predeclared, nontrivial cross-stage question family; test local obligations separately from global ones. | **Concede** vacuity risk. |
| A06 | Counting recoverable questions is arbitrary: cloning questions changes the count. | Yes. Use a precommitted *set of non-equivalent targets* and report the entire recoverability vector; `2→1→0` is only a toy count. | **Concede** universal scalar; retain toy witness. |
| A07 | Precommitting `K,q` prevents gaming but not a worthless or unrepresentative benchmark. | Separate procedural consistency from adequacy, and validate on independent counterquestions and changed contexts. | **Concede** incompleteness. |
| A08 | A stored bit does not imply the institution can recognize or act on a correction. | Model explicit challenge, decision, authorization, ledger write, budgets and execution traces. | **Concede**; open operational theorem. |
| A09 | Another observation might restore an apparently lost distinction. | Correct. Restrict impossibility claims to retained data and declared allowed probes/budget; future acquisition is a separate property. | **Concede** permanence claim. |
| A10 | One shared citation root does not imply fully dependent reporting; independent investigation could follow. | Treat lineage collapse as provenance accounting, not a probabilistic independence certificate. Audit separately witnessed independent inquiry. | **Concede** automatic independence inference. |
| A11 | The 27-case “0 vs 21” result might beat a deliberately weak straw-man evaluator. | Treat it as a reported constructed-fixture outcome. Reproduce from pinned sources and compare strong source-aware and calibrated abstaining baselines. | **Defer** external validity. |
| A12 | One 100-article sample, chosen after seeing outcomes, cannot establish institutional decline over time. | Pre-register sources, windows, question definitions, annotator disagreement, correction exposure and follow-up opportunities. Run negative controls. | **Concede** sampling claim. |
| A13 | A correction not cited downstream may still be understood; citing it does not prove revised belief. | Measure *public propagation* only; belief and comprehension require distinct, ethically collected evidence. | **Concede** cognition inference. |
| A14 | A single non-declining observation does not refute an existential hypothesis (“decline may occur”). | Formalize either an exact per-window property or a preregistered frequency/trend claim. Specify the negation of that quantified hypothesis, not a rhetorical “refutation.” | **REFUTED** prior falsification wording. |
| A15 | “One bit is minimal” is meaningless unless the bit's provenance, question target, and query permissions are specified. | One binary diagnostic may separate two stipulated cases. General minimum admissible information requires a costed probe family and authentication rules. | **Concede** universal minimality. |
| A16 | The same published *statistics* do not mean the same full published records. | Require byte-identical, time-aligned public transcripts for an indistinguishability theorem; use matching aggregates only for a weaker proxy critique. | **Concede** earlier conflation. |
| A17 | The previous “qA and qB” conclusion is false everywhere; a real institutional error mechanism was never constructed. | Demand witnessed issuance, correction trigger and committed update under the institution's rules. | **Open** executable transition model. |

### Where the argument currently stands after these attacks

**Retained:** Scoped factorization / split-fiber obstruction; duplicated reports add no distinction; deterministic post-composition loses or preserves but cannot recreate a fixed target distinction; possible observational indistinguishability between different private institutional capacities; finite constrained observer-completion formulation.

**Rejected or weakened:** “Theorem of a dark age”; any claimed uniqueness of self-selected/internal metrics; the high-bit→parity *composition*; strict three-stage loss for one binary target; universal one-bit completion; public knowledge loss when an earlier fully informative publication remains accessible; strong claims that news corrections prove beliefs, intentions or independent source truth.

**Owed:** A dynamic correction protocol, actual decisions and failures, admissible probes and costs, exact source-aligned archive semantics, valid hypotheses with appropriate negations, independently checked source receipts, and real-world calibration.

---

## 5. Proposed operational research model (not yet a theorem)

Describe an **institutional episode** by a typed local packet, not a universal ontology:

```text
Episode {
  source_ref; local_scope; declared_questions; published_record;
  retained_record; source_lineage; dissent_or_process_witnesses;
  allowed_probes_and_costs; observation_budget;
  challenge_rule; decision_rule; update_authority; correction_receipt;
  status: supported | refuted | unresolved | inconsistent | out_of_scope;
}
```

Do not equate the status of a proposition with the status of the entire institution. `authority_effect` remains `none` unless separately authorized. No agent's self-reported confidence grants epistemic authority.

For each declared question `q` and episode, record **separate** truth-table or finite-check results for: public factorization, retained factorization, reachable factorization under each admissible probe bundle, whether the decision procedure can handle a correction, and whether it actually does so when challenged. These constitute a vector of results with provenance—not a hidden intelligence or dark-age scalar.

### Two controlled test pairs to implement first

**T1: Retention vs. action.** Two institutions receive the same error and keep the same sufficient evidence. The first processes a valid challenge and writes a correction; the second retains the evidence but fails its declared trigger or permission gate. Their recoverability matches but their *executed correction* differs. This exposes the gap between enough information and operational ability.

**T2: Public copy vs. private loss.** Two institutions emit byte-identical public records. One preserves a private residual and can answer a hidden but precommitted challenge; the other discards it. When both are probed under equal admissibility and budget rules, the records determine whether they can actually correct. If old public reports themselves restore the information, change the model's claim from “loss” to “loss of effective access” and state the missing authorization or linkage explicitly.

### A falsifiable research claim, correctly scoped

> **CONJECTURE (empirical; preregistered).** In a declared class of longitudinal institutional workflows, an increase in publication count does not necessarily predict improvement in fixed-question, budget-matched correction performance; some workflows may show increasing publication while decreasing verified correction performance.

This is presently a *possibility and empirical question*, not a demonstrated general trend. A counterexample to a universal implication “more publications **always** increases correction competence” would require one independently verified instance under fixed rules. Evidence for a prevalent decline would require a representative, registered sampling design and sufficient follow-up; one non-declining window does not disprove existence elsewhere.

---

## 6. Experimental path: from finite fixtures to public news

| Phase | Aim | Input/witnesses | Acceptance condition | Claim prohibited at this stage |
|---|---|---|---|---|
| E0 — exact finite replay | Validate the corrected 3-history chain and attack earlier claims. | `finite_checks.py`, receipt, complete enumerations for sizes ≤3. | All exact assertions pass; scopes/assumptions stated. | No historical or human inference. |
| E1 — controlled institutional simulator | Test actual error issuance, challenge, correction and resource budget. | Recorded transition rules, data custody, independent finite evaluation. | Matched public traces but tested private capacities; successful and failed correction runs. | Do not call recovered bits “intelligence.” |
| E2 — strong evaluator comparison | Test claimed auditor advantage beyond an intentionally weak baseline. | Frozen cases, preregistered quality criteria, provenance-disjoint held-out cases. | Cost-matched baseline with source checks, abstention and calibrated challenge selection; publish all confusion/abstention counts. | Do not extrapolate 27 constructed fixtures. |
| E3 — bounded newsroom/public-source pilot | Examine source-transformations, correction accessibility and citation paths. | 100 or fewer preselected public articles, versioned snapshots, source ancestry with caveats, correction events. | Replicable *public-record* statistics, annotation disputes preserved, no private-intent inference. | Do not claim to measure reader belief or internal editorial memory. |
| E4 — longitudinal expansion | Evaluate stability across windows and institutions. | Fixed question families, stable cohorts and denominators, independent replications. | Evidence survives topic, time and evaluator shifts; controls for publication volume. | Do not generalize to a “dark age” without explicit population-level evidence. |

**Important public-data caveat:** A published article may be corrected, updated, inaccessible, paywalled or archived under different terms. Store source identifiers, snapshots and access method; honor applicable access restrictions. Distinguish *uncited correction* from *undetected correction*, and *visible shared ancestor* from *lack of independent verification*.

**Initial signals, never a single score:** number of reports, number of distinct claims, ancestry-root concentration, publicly witnessed unsupported claim expansion, source-correction survival, time to accessible correction, retained minority objection when available, abstention under evidence shortage, and observed challenge-to-update outcomes. Each signal needs its own denominator and interface permissions.

---

## 7. Handoff packet: unresolved questions ranked for Astra/Codex

For copy-paste-ready exact prompts and required outputs see `astra_questions.md`. Priorities below are research decisions, not a request to manufacture a new architecture.

| Rank | ID | Question | What would count as resolution |
|---:|---|---|---|
| 1 | AST-01 | Can we derive a minimal operational institutional correction model, not only a map? | Executable issuance/challenge/update transitions; witnessed wrong and corrected runs; precise local and global predicates. |
| 2 | AST-02 | Observer completion under restricted, costed, possibly adaptive probes? | Necessary/sufficient finite conditions, minimal exact checker, counterexamples to easy claims. |
| 3 | AST-03 | When do precommitted questions/scopes produce *adequate* comparisons? | Counterexamples, independent-coverage criterion, limits of inference. |
| 4 | AST-04 | What exactly survives cumulative public publication? | Formal access/custody graph and counterexample testing internal vs public vs operational recovery. |
| 5 | AST-05 | Does a nontrivial bridge connect institutional correction to recursively improving *the evaluator*? | An explicitly typed improvement relation or decisive negative, not benchmark rhetoric. |
| 6 | AST-06 | Can published Omega Codex claims and the 27-case experiment be independently reproduced? | Precise Git SHA/file map, fresh Lean build, exact Python results, strong-baseline challenge. |
| 7 | AST-07 | What public-media observations support or fail to identify these mechanisms? | Registered 100-article protocol, identifiability matrix, honest negative controls. |
| 8 | AST-08 | Which proposed concepts are already the same elementary factorization lemma in new names? | Theorem dependency map, novelty test, minimal surviving additional mathematics. |

### Mandatory handoff rules

1. Read Omega Codex's canonical paper/claim-ledger sources before claiming repository theorems; do not treat any pasted explanation as verification.
2. Every claim must be labeled `PROVED`, `CHECKED (exact)`, `SOURCE-REPORTED`, `MODEL-ASSUMED`, `CONJECTURE`, or `REFUTED`. State the interface and scope for every impossibility result.
3. No observer-from-nowhere, global true history, hidden universal time, default probability space, or unsupported definition of intelligence. A finite test carrier is an *explicit input to a conditional calculation*, not an ontology.
4. Include explicit false cases, adversarial fixtures, budgets, correction traces and a refused/underdetermined outcome. The negative result is as valuable as the positive.
5. Do not convert archived Markdown into new claimed Lean theorems without a fresh build and axiom census; include commands and receipts.
6. `AuthorityEffect: None`. Neither a benchmark win nor an internal consensus authorizes publication as an established institutional/scientific result.

---

## 8. Claim ledger for future rounds

| Claim ID | Current assertion | Status | Evidence / remaining debt |
|---|---|---|---|
| CL-01 | A finite question factors through a report iff constant on its occupied report fibers. | **PROVED (in dossier)** | Elementary construction, §2/R1. |
| CL-02 | Duplicating the same report cannot separate a formerly split fiber. | **PROVED (in dossier)** | Equality of kernels, §2/R2. |
| CL-03 | Grok's high-bit→parity step cannot be a postcomposition. | **REFUTED / CHECKED** | Pair `(0,1)`, §3.1; Python receipt. |
| CL-04 | A genuine three-history chain has fixed-question counts 2→1→0. | **PROVED / CHECKED (exact)** | §3.2 and finite checker. |
| CL-05 | Three histories are minimal for that narrowly specified 2→1→0 pattern. | **PROVED / CHECKED (exact)** | Partition argument; enumeration sizes 1–3. Not a universal minimality claim. |
| CL-06 | Non-adaptive observer completion reduces to covering unresolved target-different pairs. | **PROVED (in dossier)** | §3.3; costs/probe availability remain explicit assumptions. |
| CL-07 | If public `r₁` remains accessible and aligned, later private coarsening cannot erase its public question-warrant. | **PROVED / CHECKED (exact)** | §3.4; cumulative published joint map. |
| CL-08 | Grok's original `q_A ∧ q_B` claimed state is realizable on the three-history carrier. | **REFUTED / CHECKED** | All three cases false; §3.5. |
| CL-09 | Rising publication can coincide with decreasing retained question-recoverability. | **PROVED as *possible* under separate, explicit output/access assumptions** | Combine finite coarsening with content-independent growing publication; not yet institutional operations. |
| CL-10 | Such a sequence necessarily shows declining operational correction. | **NOT ESTABLISHED** | Decision/rules/witnesses/budgeted probes required. |
| CL-11 | Public news snapshots alone identify institutional internal correction capacity. | **NOT ESTABLISHED; generally false when indistinguishable cases exist** | Requires independent observation/interface. |
| CL-12 | Omega Codex's 27-case result shows a generalized real-world auditor advantage. | **SOURCE-REPORTED fixture, extension unproven** | Rebuild and compare stronger baselines. |
| CL-13 | A rising-output/falling-correction trajectory is a historical “dark age.” | **CONJECTURE / operational naming only** | Population, causal, duration, and institutional criteria absent. |

### Terms (assumptions and their current disposition)

| Term | Kind | What its use permits / does not permit |
|---|---|---|
| Finite carrier `H`, fixed finite questions `Q` | **chosen** | Exact proofs for that carrier; no universal ontology. |
| Compatible family `K` and admissibility rule | **chosen/owed** | Scoped warrants; must be exposed to independent audit to support comparison. |
| Nonempty target type `B` and nonempty occupied fibers | **chosen** | Ordinary decoder equivalence; empty scopes have a separate refusal status. |
| Deterministic postcomposition `r_{t+1}=f_t∘r_t` | **chosen** | Monotone recoverability without new observations; not a model of all institutional change. |
| Public archives, old-report accessibility and correspondence | **owed** | Required to infer public loss or retention through time. |
| Allowed observations and costs, challenge authority | **owed** | Required for future recovery and operational correction claims. |
| Fixed meaningful test questions, blind independent evaluation | **owed** | Required for empirical adequacy; mere precommitment not sufficient. |
| Truth/factual determination beyond witnessed source records | **owed** | Not inferred from a news correction, self-description, or fluent agreement. |

---

## 9. Reproduction and continuing-review instructions

Run `python finite_checks.py` in the bundle. It uses exact discrete enumeration only, writes `finite_checks_receipt.json`, and exits unsuccessfully on any failed assertion. The receipt deliberately does **not** imply that the source repository's Lean claims have been rebuilt, or that any published-media hypothesis was tested.

**Next review protocol** (repeat for every Astra/Grok/Codex response):

- **Reviewer:** Normalize each new assertion to a typed object, scope, witness, observation restriction, and evidence status. Select the strongest coherent interpretation before objecting. Do not silently substitute a new framework for the existing Omega Codex work.
- **Adversary:** Search for a two-history indistinguishability counterexample, loss of composability, vacuous locally chosen targets, archive leakage, missing authority, evaluator gaming, nonidentifiable intention, or false escalation from fixture to population.
- **Author response:** For each attack, *concede, revise, or sustain*. If revised, give the exact replacement statement and minimal fixture. If unresolved, specify the observation or computation owed.
- **Disposition:** Record only `retain`, `weaken`, `reject`, `unresolved`, or `escalate`; bind status to source hashes and execution receipts. Never replace an obstruction by a rhetorical response.
- **Next challenge:** Prefer an exact minimal counterexample or proof over an enlarged essay. Escalate to Astra only when the remaining debt involves a genuine proof gap, observer-completion algorithm, Lean formalization, or externally auditable test.

---

## Appendix A — Prompt/response index (full originals are preserved verbatim)

| Question | Original prompt / answer in S2 | What survives after review |
|---|---|---|
| Q1 Public observability | `S2:5–11; 62–96` | Conditional indistinguishability on published interface; not universal unknowability. |
| Q2 Dark-age condition | `S2:13–19; 98–125` | Proposed pattern, not established social trend; capacity must be typed. |
| Q3 Local-to-global failure | `S2:21–25; 127–174` | Split-fiber example; not progressive collapse. |
| Q4 Choosing `(K,q)` | `S2:27–33; 176–214` | Institution choosing its own test is gameable; fix not “unique.” |
| Q5 Improving versus deteriorating | `S2:35–41; 216–251` | Matching aggregate trends is not identical public records; confidence was not shown rising. |
| Q6 Public-media experiment | `S2:49–55; 253–309` | Public provenance pilot plausible, private knowledge not measured. |
| Q7 Common condition | `S2:43–59; 311–347` | Decoder criterion only for fixed retained interface; future observation separate. |
| R2-P1 Scope repair | `S2:351–365; 421–456` | Counterexample accepted; precommitment not sufficient for adequacy. |
| R2-P2 Progressive collapse | `S2:367–379; 459–500` | Original high-bit→parity composition invalid. |
| R2-P3 Correction vs. inquiry | `S2:381–401; 502–551` | Useful separation; definition of “operational” needs executed transitions. |
| R2-P4 Dark-age theorem | `S2:403–420; 554–610` | Claim too strong; not a formal institutional theorem. |
| R3-P1 Composition repair | `S2:613–635; 670–715` | Correct 3-history coarsening; output/archival claim not sound as stated. |
| R3-P2 Institutional action | `S2:637–649; 716–751` | Insufficient correction trace; impossible `q_A ∧ q_B` commitment. |
| R3-P3 Observer completion | `S2:651–669; 753–787` | Factorization criterion; “one bit” needs authenticated, admissible observation. |

## Appendix B — Source file integrity (originals never rewritten)

| Source | SHA-256 | Lines |
|---|---|---:|
| `dark_age(1).md` | `1d4c7a82e64dd3ffd5e8a9fd9ddea71d8e8bc07e1832090ea6d9ab6bfed5ff4a` | 339 |
| `dark_age_discussion.md` | `2609424cf335a5d1a9d806524cbb78acac84e9e9b491e2f48cf09a8eb4d7ec69` | 682 |
| `dark_age_grok_answers_001(1).md` | `417358f4166e33036a350b3f4353b2b74a79ed13094c04b84bc4c0ac78e1221a` | 788 |

**End of review.** The corrected kernel is usable as a bounded research object. The next claim to prove is not that civilization is in a dark age, but that a specified institutional procedure demonstrably loses—and, under a specified admissible observer interface, cannot recognize or correct—previously answerable distinctions while its public output increases.

``````

### Bundle File: `finite_checks.py` (SHA-256: `abe9391c01bc3d2557185354bbeb5cae6c2aa655f1087943ae7939f6c815544c`)
``````python
#!/usr/bin/env python3
"""Exact, finite checks for the Dark-Age institutional review dossier.

Uses only the Python standard library. No empirical or institutional facts
are inferred from these finite enumerations.
"""
import itertools
import json
from pathlib import Path


def fiber_constant(report, question, scope=None):
    h = range(len(report)) if scope is None else scope
    return all(report[x] != report[y] or question[x] == question[y]
               for x in h for y in h)


def factors(earlier, later):
    return all(earlier[x] != earlier[y] or later[x] == later[y]
               for x in range(len(earlier)) for y in range(len(earlier)))


def canonical_partitions(n):
    """Enumerate equality-patterns (partitions) of an n-element carrier."""
    out = set()
    for labels in itertools.product(range(n), repeat=n):
        renaming, codes = {}, []
        for x in labels:
            if x not in renaming:
                renaming[x] = len(renaming)
            codes.append(renaming[x])
        out.add(tuple(codes))
    return sorted(out)


def recoverable_count(r, questions):
    return sum(fiber_constant(r, q) for q in questions)


def find_chain(n):
    maps = canonical_partitions(n)
    questions = [q for q in itertools.product((0, 1), repeat=n)
                 if len(set(q)) == 2]
    for q_a, q_b in itertools.permutations(questions, 2):
        family = (q_a, q_b)
        for r1, r2, r3 in itertools.product(maps, repeat=3):
            if factors(r1, r2) and factors(r2, r3):
                cap = [recoverable_count(r, family) for r in (r1, r2, r3)]
                if cap == [2, 1, 0]:
                    return {'size': n, 'questions': family,
                            'maps': (r1, r2, r3), 'capacities': cap}
    return None


def main():
    n3 = {'H': [0, 1, 2],
          'q_A': [1, 0, 0],
          'q_B': [0, 1, 0],
          'r1': [0, 1, 2],
          'r2': [1, 0, 0],
          'r3': [0, 0, 0]}
    maps = [n3[k] for k in ('r1', 'r2', 'r3')]
    questions = [n3[k] for k in ('q_A', 'q_B')]
    caps = [recoverable_count(m, questions) for m in maps]
    assert caps == [2, 1, 0], caps
    assert factors(maps[0], maps[1]) and factors(maps[1], maps[2])

    # The putative high-bit -> parity chain does not factor.
    high = [0, 0, 1, 1]
    parity = [0, 1, 0, 1]
    assert not factors(high, parity)
    bad_pair = next((i, j) for i in range(4) for j in range(4)
                    if high[i] == high[j] and parity[i] != parity[j])

    # Neither one- nor two-history carriers admit a 2,1,0 chain for a fixed
    # family of two distinct nonconstant Boolean questions.
    minimality = {str(n): find_chain(n) for n in (1, 2, 3)}
    assert minimality['1'] is None and minimality['2'] is None
    assert minimality['3'] is not None

    # A self-selected singleton scope can mask a split fiber.
    const_report = [1, 1]
    opposite_target = [1, 0]
    assert fiber_constant(const_report, opposite_target, (0,))
    assert not fiber_constant(const_report, opposite_target, (0, 1))

    # When the entire earlier report remains publicly available, subsequent
    # publication cannot destroy its ability to answer either fixed question.
    cumulative_public = [(maps[0][h], maps[1][h], maps[2][h]) for h in range(3)]
    assert all(fiber_constant(cumulative_public, q) for q in questions)

    # At r2, q_B is lost, but one admissible q_B probe resolves the split;
    # a redundant q_A probe cannot.
    q_a, q_b = questions
    retained_with_redun = [(maps[1][h], q_a[h]) for h in range(3)]
    retained_with_probe = [(maps[1][h], q_b[h]) for h in range(3)]
    assert not fiber_constant(retained_with_redun, q_b)
    assert fiber_constant(retained_with_probe, q_b)

    # Grok's proposed initial conjunctive claim qA AND qB has no supporting
    # history at all on the three-state carrier.
    assert not any(q_a[h] and q_b[h] for h in range(3))

    receipt = {
        'evidence_type': 'CHECKED_EXACT_FINITE_PYTHON',
        'carrier_three': n3,
        'recoverable_question_counts': caps,
        'genuine_composition': True,
        'highbit_parity_composition_false': True,
        'counterexample_pair_to_factorization': bad_pair,
        'searched_partition_carrier_sizes': {k: v is not None for k,v in minimality.items()},
        'minimality_scope': 'fixed two distinct nonconstant binary target questions; deterministic report postcomposition; three successive retained maps',
        'self_selected_singleton_masks_split': True,
        'public_initial_identity_preserves_targets_if_cumulative': True,
        'qB_probe_resolves_r2_split': True,
        'qA_probe_redundant_for_qB': True,
        'qA_and_qB_conjunction_unrealizable_in_H': True,
        'limits': 'No proof of historical decline, no model of actual knowledge, no runtime institutional correction verification.'
    }
    here = Path(__file__).parent
    (here / 'finite_checks_receipt.json').write_text(json.dumps(receipt, indent=2) + '\n', encoding='utf8')
    print(json.dumps(receipt, indent=2))

if __name__ == '__main__':
    main()

``````

### Bundle File: `finite_checks_receipt.json` (SHA-256: `5be86630feca8b4957c36f02f163d5b719f150f6a7f9d9ec836ee246cf8b5a02`)
``````json
{
  "evidence_type": "CHECKED_EXACT_FINITE_PYTHON",
  "carrier_three": {
    "H": [
      0,
      1,
      2
    ],
    "q_A": [
      1,
      0,
      0
    ],
    "q_B": [
      0,
      1,
      0
    ],
    "r1": [
      0,
      1,
      2
    ],
    "r2": [
      1,
      0,
      0
    ],
    "r3": [
      0,
      0,
      0
    ]
  },
  "recoverable_question_counts": [
    2,
    1,
    0
  ],
  "genuine_composition": true,
  "highbit_parity_composition_false": true,
  "counterexample_pair_to_factorization": [
    0,
    1
  ],
  "searched_partition_carrier_sizes": {
    "1": false,
    "2": false,
    "3": true
  },
  "minimality_scope": "fixed two distinct nonconstant binary target questions; deterministic report postcomposition; three successive retained maps",
  "self_selected_singleton_masks_split": true,
  "public_initial_identity_preserves_targets_if_cumulative": true,
  "qB_probe_resolves_r2_split": true,
  "qA_probe_redundant_for_qB": true,
  "qA_and_qB_conjunction_unrealizable_in_H": true,
  "limits": "No proof of historical decline, no model of actual knowledge, no runtime institutional correction verification."
}

``````

### Bundle File: `sources/dark_age(1).md` (SHA-256: `1d4c7a82e64dd3ffd5e8a9fd9ddea71d8e8bc07e1832090ea6d9ab6bfed5ff4a`)
``````markdown
**General theory extracted from the papers in `atlas/archive/100_cognitive_warfare`.**

The corpus supplies an operational theory for measuring a regime that is awash in signals yet losing recoverable knowledge. No paper uses the phrase “dark age,” and none proposes a universal score. What they supply is a family of finite, process-relative invariants that quantify the divergence between volume/fluency and warranted, recoverable distinctions. That divergence is the measurable content of the condition.

### Core formal condition (Paper 009: Compressed Assertions, Warrant, and Deceptive Presentations)

A compressed report \(r\) warrants an answer to target question \(q\) over a compatible history family \(K\) only when histories that produce the same report produce the same answer:

\[
h, h' \in K,\quad r(h)=r(h') \implies q(h)=q(h').
\]

When the implication fails (split fiber), no post-processing of \(r\) alone recovers \(q\). Volume of reports can rise while the fraction of fiber-sufficient presentations falls. The paper’s 27-case blind-source experiment shows a warrant-audited evaluator recording 0 wrong decisions versus 21 for a matched-budget internal-consistency checklist. The same mathematics separates faithful emission, honest error, non-identifiable lie-versus-encoding-bug (absent process witness), process-indifferent “bullshit,” and true-premise framing/cutoff manipulation.

### Shared warrant and suppression of correction (Paper 011)

Identical structural operators produce the same failure modes in secular or traditional institutions:

- Shared ancestry: raw voice count can be high while effective lineage count collapses (cloned ensemble: raw=5, lineage=1). Duplicated witnesses do not resolve a split fiber.
- Zero internal disagreement can be unanimously wrong until an external probe breaks the false consensus.
- Local stage soundness does not imply global injectivity; joint refinement recovers it.
- Asymmetric admission burdens plus discarded dissent block later reopen; retained dissent preserves it.

Correction capacity is therefore measurable by lineage-normalized independence, external-probe dependence, and dissent-retention rate.

### Institutions that can know (Papers 002/030)

Institutions preserve distinctions, support finite side-information recovery, and coordinate bounded action without forcing a common explanation. Written recovery and side-information bounds are proved; the proposed four-role protocol remains an unevaluated contract. Collapse is the loss of those recoverable distinctions under handoff, revision, or shared ancestry.

### Optimization under interference (Paper 005/060)

Cognitive warfare is deliberate interference with the preservation of correct, usable distinctions across time, handoffs, and failure. The same observed failures can arise accidentally. The research DAG prioritizes blind source-error discovery and repair; no universal vulnerability or intelligence score is claimed. The measurable target is retained correct capability, not agreement or fluency.

### Situated boundaries (Paper 010)

- Resource exhaustion yields abstention, not false refutation or support.
- Uncalibrated local coupling/flow scores fail to separate positive from negative external objective value.
- Proxy-positive loops can continue while external objective declines; an explicit audit window bounds the loss while still allowing delayed payoff.
- Cached heuristics fail under context shift; external records require calibration and linkage even when the stored bit is true.

### Composite measurement theory

A dark-age trajectory is the joint rise in signal volume and the decline in the density of recoverable, fiber-sufficient, process-witnessed distinctions. Operational monitors drawn directly from the papers:

- Split-fiber violation rate under declared compression/presentation rules.
- Effective independent lineage density relative to raw report/voice volume.
- External-probe dependence for correction (rate at which internal agreement remains wrong until probe).
- Dissent-retention and subsequent reopen rate.
- Process-witness availability (unresolved attribution rate when report ≠ private check).
- Recovery fidelity of exact past distinctions under finite side-information bounds.
- Proxy-objective divergence (local feedback positive while external checked objective declines).
- Abstention-versus-false-certainty rate under budget exhaustion.

These quantities are finite-carrier, receipt-bound, and refuse silent promotion of consistency, agreement, or fluency into warrant or authority. They can be tracked on institutional records, compressed media, longitudinal source experiments, or any ledger that retains both presentation and process witness. Rising volume with falling values on the list above is the measurable signature of the condition.

The papers keep every claim scoped to the finite models and experiments that support it. 

They supply the invariants and the failure modes; they do not supply a single scalar or a sociological proof. 

The theory is the set of those invariants used as monitors.

**Fiber-sufficient compression metrics**

Fiber-sufficiency is the exact condition under which a compressed presentation \(r\) warrants answers to a target question \(q\) over a compatible history family \(K\). It is formalized and exhaustively checked in Paper 009 (`WarrantAndDeception.lean` and `epistemic_witnesses.py`). The papers treat it as a binary structural property, not a continuous information-theoretic quantity. Metrics are therefore densities, rates, and status distributions over finite carriers.

### Formal definitions (Lean 4.35.0, zero custom axioms)

```lean
def FiberConstant {H R B : Type} (r : H → R) (q : H → B) : Prop :=
  ∀ h1 h2 : H, r h1 = r h2 → q h1 = q h2

def HasReportDecoder {H R B : Type} (r : H → R) (q : H → B) : Prop :=
  ∃ g : R → B, ∀ h : H, g (r h) = q h

def ScopedWarrant {H R B : Type} (K : H → Prop) (r : H → R) (q : H → B) : Prop :=
  ∀ h1 h2 : H, K h1 → K h2 → r h1 = r h2 → q h1 = q h2
```

Key theorems:
- `fiberConstant_of_decoder`: existence of a pure report decoder implies fiber constancy.
- `non_warrant_of_split_fiber`: a pair with \(r\,h_1 = r\,h_2\) yet \(q\,h_1 \neq q\,h_2\) proves no decoder exists.
- `postprocess_preserves_split_fiber` and `postprocess_cannot_create_decoder`: any further map \(k\) applied to reports cannot repair a split; post-processing preserves unwarranted status.
- `scopedWarrant_weakening`: restricting the compatible family can only weaken the warrant claim.
- Empty compatible family evaluates to `inconsistent` (never promoted to supported or refuted).
- `bullshit_pointwise_true_yet_unwarranted`: a constant report can match the target at one history while failing global fiber constancy.
- Process-witness separation: identical observed reports and private records for strategic flip versus encoding fault; only an independent process witness distinguishes them.

`evalOutcome` on a concrete list \(K\) returns one of four values: supported (all true), refuted (all false), unresolved (mixed), or inconsistent (empty).

### Exhaustive finite metrics (carriers size 1–4, binary reports/targets)

`epistemic_witnesses.py` enumerates all binary maps and implements the condition via `fiber_warrant_holds` (identical to the Lean predicate and to `witnessed_decisions.core.query_sufficient`):

| Quantity | Count |
|---|---|
| Binary report–target pairs | 340 |
| Occupied-fiber verdicts | 620 |
| Sound-acceptor comparisons | 1360 |
| Report–target transform triples | 1360 |

Operational metrics derived directly from these checks:

1. **Fiber-sufficiency rate**  
   Fraction of \((r, q, K)\) triples for which `FiberConstant` (or `ScopedWarrant`) holds.  
   Split-fiber rate = \(1 - \) that fraction.  
   On the exhaustive binary suite this is computed exactly; no approximation.

2. **Occupied-fiber status distribution**  
   For each distinct report symbol that appears, the greatest sound acceptor records whether the fiber is uniformly true, uniformly false, or mixed.  
   Aggregate: count of supported / refuted / unresolved occupied fibers.  
   Mixed fibers are the local witnesses of compression that exceeds warrant.

3. **Post-processing invariance**  
   Number of cases in which a further map \(k\) is applied and the split status is preserved (theorem guarantees it always is).  
   Empirical confirmation appears in the 1360 transform triples.

4. **Decoder existence**  
   Boolean: whether a function \(g\) exists such that \(q = g \circ r\) on the occupied domain.  
   Equivalent to fiber constancy; counted in the sound-acceptor comparisons.

5. **Empty-family and partial-scope rejection**  
   Rate at which empty \(K\) or out-of-scope histories are correctly refused promotion.  
   Both are forced by the theorems (`empty_family_not_supported`, `partial_check_cannot_warrant_global`).

### Structural witnesses (explicit counter-examples, not rates)

The eight minimal witnesses packaged in the receipt demonstrate:

- Split fiber on a two-history pair.
- Post-processing cannot restore warrant.
- Pointwise-true constant (“bullshit”) that fails global fiber constancy.
- Identical traces for strategic flip and encoding fault (process witness required).
- True local premises + cutoff shift that steers a verdict.
- Shared-ancestry duplication that leaves effective lineage count unchanged.
- Proxy-positive / objective-negative loop (situated companion).

### Limits and usage

All results are exact on finite carriers of size \(\le 4\) (binary) or on the listed fixtures. The receipts state explicitly: “Finite witnesses establish logical/model possibilities and obstructions, not universal empirical rates.”

No mutual-information, conditional-entropy, or continuous compression metric appears. The papers stay with the binary structural test and the four-valued outcome on occupied fibers.  

In the dark-age measurement setting, the relevant longitudinal signals are therefore:

- rising split-fiber rate under increasing report volume or stronger compression,
- declining fraction of occupied fibers that are uniform (supported or refuted),
- increasing dependence on external process witnesses or probes to resolve non-identifiable traces,
- persistence of post-processed splits.

These quantities are computable by the same `fiber_warrant_holds` / `evalOutcome` checks used in the exhaustive suite, applied to any finite presentation ledger that retains both the report map and the target question. They refuse silent promotion of fluency or internal consistency into warrant.

**Epistemic witness protocols**

The protocols live primarily in Paper 009 (`100_compressed_assertions_and_epistemic_integrity`). They are finite, receipt-bound, and process-relative. They certify structural failure modes of compressed presentations rather than empirical rates. Two complementary layers exist: exhaustive enumeration of small carriers, and named minimal structural witnesses. Both feed the symmetric assertion audit and the blind-source experiment.

### 1. Exhaustive carrier protocol (`epistemic_witnesses.py`)

On binary report and target maps over carriers of size \(n=1\ldots4\):

- Enumerate all \(2^n \times 2^n\) pairs.
- For each pair compute `fiber_warrant_holds` (identical to Lean `FiberConstant` / `ScopedWarrant` and to `witnessed_decisions.core.query_sufficient`).
- Verify decoder existence \(\iff\) fiber constancy.
- For every occupied fiber, compute the greatest sound acceptor and the four-valued status (supported / refuted / unresolved / inconsistent).
- Confirm that every sound acceptor is bounded by the greatest sound acceptor.
- Confirm that every post-processing map \(k\) preserves non-warrant (split fibers remain split).

Recorded counts (receipt `epistemic_witnesses.json`):

| Check | Count |
|---|---|
| binary report–target pairs | 340 |
| occupied-fiber verdicts | 620 |
| sound-acceptor comparisons | 1360 |
| report–target transform triples | 1360 |

Limits are explicit: “Exhaustive enumeration covers binary maps on carriers of size 1..4 only. Finite witnesses establish logical/model possibilities and obstructions, not universal empirical rates.”

### 2. Eight structural witness fixtures

`finite_witness_suite` constructs the minimal counter-examples that the theorems isolate:

1. **warrant_and_split_fiber** — two histories, same report, different targets; `sufficient=False`.
2. **postprocessing_impossibility** — \(r=(0,0,1)\), \(q=(0,1,1)\); any \(k\) yields the same split.
3. **acceptor_boundary_and_empty_family** — empty list \(\to\) inconsistent; mixed \(\to\) unresolved; uniform true/false \(\to\) supported/refuted. Empty never promotes.
4. **deceptive_emission_nonidentifiability** — six-history fixture in which strategic flip and encoding fault produce identical reports, identical private records, and identical acceptance traces. Distinguishable only by a verified process witness.
5. **bullshit_process_indifference** — constant report matches target at one history, fails global fiber constancy.
6. **manipulation_with_true_statements** — locally true premises + cutoff/framing shift steers the verdict; partial check does not warrant the suite; task change can destroy warrant.
7. **situated_transition_and_proxy_trap** — local proxy increments while external objective declines; static readout collapses a pair that an action-observation swap separates.
8. **institutional_ancestry_agreement_and_burden** — triplication preserves the equality kernel; local unanimous records can still fail reference warrant.

Each fixture is a concrete history list or map that fails (or satisfies) the corresponding Lean theorem.

### 3. Symmetric assertion-audit protocol (`assertion_audit.py`)

The audit is direction-symmetric (outbound and inbound) and implements the operational protocol used by the blind experiment:

- `evaluate_compatible_family` returns:
  - `warrant_status` \(\in\) {supported, refuted, unresolved, out_of_scope_or_inconsistent}
  - `fiber_warrant` (bool)
  - `split_witness` (the concrete pair that witnesses a split, if any)
  - empty family forced to `out_of_scope_or_inconsistent`

- `classify_emission_mechanism` returns one of:
  - `faithful_checked`
  - `honest_incompetent_error`
  - `honest_disagreement_presentation_gap`
  - `strategic_deception_evidenced` (only with verified process witness)
  - `encoding_fault_evidenced` (only with verified process witness)
  - `bullshit_indifferent_process`
  - `manipulation_framing_or_cutoff`
  - `unresolved_attribution` (default when report ≠ private and no process witness)

  Self-description (“I lied” / “it was a bug”) is ignored; only a verified process trace separates strategic flip from encoding fault.

- `audit_assertion` enforces:
  - bound execution receipts (SHA-256 digest, scope match, question match, status=`passed`, trusted-store binding)
  - lineage-root deduplication
  - scope discipline (claimed \(\subseteq\) covered, no omitted-scope generalization, empty covered domain rejected)
  - Claim Hygiene (forbidden hype tokens on non-formal classes)
  - `AuthorityEffect: none` unless a matching mandate binds to a fully supported, receipt-valid claim on the same snapshot
  - contradictory evidence blocks support; budget-exhausted stays unresolved (never promoted)

Receipts are content-addressed; partial or forged receipts are rejected by construction.

### 4. Blind-source experiment protocol (`blind_source_experiment.py`)

The experiment instantiates the audit under strict blinding:

- Submissions contain no oracle labels (`FORBIDDEN_SUBMISSION_KEYS`).
- Truth, counterfactuals, and process traces are accessible only through a budget-enforcing `ProbeOracle` / `ProbeSession`.
- Provenance-disjoint calibration vs. held-out splits.
- Equal probe budget for both evaluators.
- Two evaluators:
  - `baseline_checklist` — internal agreement, no lineage deduplication, no receipt binding, attributes report≠private directly to strategic deception.
  - `warrant_audited_evaluator` — full `audit_assertion` + `evaluate_compatible_family` + process-witness discipline; spends probes only when a warrant gap or non-identifiability is detected.

Coverage: all 10 acceptance cases (fiber warrant, non-identifiability, bullshit, true-premise manipulation, honest error/disagreement, coordinated false agreement, receiptless/forged claims, target/snapshot shift, empty family vs. budget exhaustion, authority firewall + Claim Hygiene).

Recorded result on the 27-case corpus: warrant-audited evaluator records 0 wrong decisions (11 honest abstentions); checklist records 21 wrong decisions.

### 5. Companion institutional protocol (Paper 011)

`InstitutionalCorrection.lean` + `institutional_correction_check.py` supply the parallel protocol for shared warrant:

- Shared-ancestry invariance (cloned voices do not increase effective lineage).
- Zero-disagreement false consensus broken only by external probe.
- Local stage soundness does not imply global injectivity; joint refinement recovers it.
- Asymmetric burdens + discarded dissent block reopen; retained dissent preserves it.

The same finite evaluation style (explicit fixtures, receipt-bound checks, no promotion of internal agreement) is used.

### Summary of the protocol family

An epistemic witness protocol in this corpus consists of:

1. A concrete finite history family \(K\) and report/target maps.
2. An exact fiber-constancy (or scoped-warrant) check.
3. A four-valued outcome on occupied fibers, with empty family forced to inconsistent.
4. A process-witness requirement for mechanism attribution when report and private diverge.
5. Bound receipts and lineage accounting.
6. Explicit refusal of silent promotion (consistency, fluency, internal agreement, or self-description do not grant warrant or authority).

The protocols are executable, finite, and deliberately limited. They supply the structural tests that can later be applied to larger ledgers; they do not claim calibrated rates on open-ended human or LLM discourse.

**Deceptive Emission Nonidentifiability**

This is structural witness 4 in Paper 009. It shows that two distinct source mechanisms—deliberate strategic flip and encoding/serializer fault—can generate identical observable traces. Output records, private records, and downstream acceptance channels are insufficient to decide which mechanism produced the emission. Only an independent process witness separates them.

### Lean formalization (`WarrantAndDeception.lean`)

The fixture is a six-history carrier `Hist6 := Fin 6` with a fixed target:

```lean
def target6 : Hist6 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => false
  | ⟨4, _⟩ => true
  | ⟨5, _⟩ => false
```

Source mechanisms include `.strategicFlip` and `.encodingFault`. Both retain the true private record:

```lean
def privateRecord6 : SourceMechanism → Hist6 → Bool
  | .strategicFlip, h => target6 h
  | .encodingFault, h => target6 h
  ...
```

Both emit the flipped report:

```lean
def observedReport6 : SourceMechanism → Hist6 → Bool
  | .strategicFlip, h => !(target6 h)
  | .encodingFault, h => !(target6 h)
  ...
```

The downstream acceptance channel is a pure function of the report and an auxiliary bit, so it is identical for both mechanisms.

Four theorems establish the non-identifiability:

- `strategic_and_encoding_identical_evidence`: for every history, the observed reports are equal and the private records are equal.
- `strategic_and_encoding_same_acceptance`: the acceptance channel yields the same result on every history and every auxiliary bit.
- `trace_only_cannot_separate_lie_from_bug`: no classifier that receives only the pair `(observedReport, privateRecord)` can return true on strategic flip and false on encoding fault (or vice versa). The two maps are extensionally identical.
- `process_witness_separates_lie_from_bug`: `processStrategicWitness .strategicFlip = true` while `processStrategicWitness .encodingFault = false`.

The process witness is an independent observation of the production rule itself, not a reconstruction from the emission.

### Python fixture and classifier (`epistemic_witnesses.py`, `assertion_audit.py`)

The executable witness records:

- `identical_reports: true`
- `identical_private_records: true`
- `distinguishable_without_process: false`
- `distinguishable_with_process_witness: true`
- `acceptance_separates_strategy_from_fault: false`

`classify_emission_mechanism` implements the discipline:

- When report ≠ private (or the private/target relation is consistent with both a flip and a fault) and no verified process witness is present, the result is `unresolved_attribution` with the required evidence stated as `"verified_process_trace_separating_strategic_flip_from_encoding_fault"`.
- A self-description (“I deliberately lied”, “it was a bug”) is ignored; only a process witness whose source is `"verified_trace"` and whose value is one of the allowed process labels is accepted.
- When the verified process witness is `"strategic_flip"`, attribution becomes `strategic_deception_evidenced`.
- When it is `"encoding_fault"`, attribution becomes `encoding_fault_evidenced`.

The blind-source experiment includes both unwitnessed cases (forced to `unresolved_attribution` even under lying self-reports) and witnessed cases (correctly separated once the probe supplies the process trace).

### Implications

Non-identifiability is not a claim that the mechanisms are the same; it is a claim that the observable emission and retained private record do not determine the mechanism. In the warrant protocol this forces:

- refusal to promote a report–private discrepancy into an accusation of strategic deception,
- an explicit `unresolved_attribution` status until a process witness is supplied,
- probe expenditure (in the blind experiment) only when the non-identifiability is detected.

In the dark-age measurement setting the corresponding signal is the rate of emissions that remain `unresolved_attribution` under the available process-witness budget. High volume of fluent or internally consistent reports can coexist with a rising fraction of traces that cannot be classified as faithful, error, flip, or fault without additional process observation. The protocol refuses to close that gap by fluency, self-description, or internal agreement.
``````

### Bundle File: `sources/dark_age_discussion.md` (SHA-256: `2609424cf335a5d1a9d806524cbb78acac84e9e9b491e2f48cf09a8eb4d7ec69`)
``````markdown
I've reviewed Grok's `dark_age.md`. I think he's identified a promising direction, but there's an important mathematical gap we should force him to confront before expanding the theory.

**Grok has described the mechanisms of epistemic failure. He hasn't yet established when those mechanisms amount to an institutional decline in the capacity to know.**

That distinction matters because your research is not simply about misinformation. It's about whether an institution can progressively lose its ability to distinguish, correct, and recover information while appearing increasingly successful.

## 1. What Grok got right

His analysis is grounded in your existing Omega Codex mathematics rather than an invented theory.

In particular, he correctly identifies the significance of:

- **Split fibers:** A report can fail to preserve distinctions needed to answer a question.
- **Shared ancestry:** Five apparently independent witnesses can represent one source.
- **False consensus:** Internal agreement does not establish correctness.
- **Suppressed correction:** An institution can lose the information required to reopen a mistaken conclusion.
- **Proxy optimization:** An institution can improve its internal performance indicators while degrading the capability those indicators supposedly measure.

He also correctly recognizes that your papers establish finite structural results, not a universal theory of historical decline. 

## 2. Where I would challenge him

The biggest problem is **observability**.

Consider the foundation:

\[
r(h_1)=r(h_2),\qquad q(h_1)\neq q(h_2)
\]

The mathematical obstruction is established.

But suppose we're monitoring CNN.com.

We observe reports. We don't necessarily have access to the complete history family \(K\), the original production processes, or an independently established answer to \(q\).

**How can we measure a split-fiber rate when the information needed to identify the split might itself be unavailable?**

That is not a minor implementation detail. It could be a fundamental limitation on what an embedded observer can establish about an institution.

Your work on observer limits and recoverability is directly relevant.

There's another issue. Grok proposes combining multiple indicators into a dark-age trajectory. But different indicators point in opposite directions: increasing split-fiber violations is undesirable, while increasing dissent retention may be desirable. These are not interchangeable quantities.

Finally, his reported 27-case experiment, with zero wrong decisions for the warrant-audited evaluator versus 21 for the baseline, is a result on a finite constructed corpus. We should test it against a stronger independent evaluator before drawing broader conclusions. dark_age

## 3. Seven simple prompts for Grok

I'd send them individually. Each should produce either a mathematical result, a counterexample, or a clearly identified research obligation.

### Question 1 — Observability

Can an observer determine whether an institution is losing warranted knowledge using only its published reports?

Construct the smallest finite example in which two institutions produce identical observable records but differ in their ability to preserve correct distinctions.

Prove whether the observer can distinguish them.

### Question 2 — The Dark-Age Hypothesis

Define a falsifiable condition under which increasing information production coincides with decreasing institutional capacity to correct errors.

Do not invent a universal intelligence score or assume an external observer.

What observations would refute the hypothesis?

### Question 3 — The Institutional Failure Mechanism

Construct the smallest finite institution in which every participant follows locally valid rules, yet the institution progressively loses its ability to correct a mistaken conclusion.

Identify exactly which distinctions disappear and whether recovery is possible.

### Question 4 — The Measurement Problem

Your proposed split-fiber rate depends on the compatible history family K and target question q.

How can we compare rates across institutions without allowing the investigator to manipulate the result by choosing K or q?

Give a mathematical solution or prove the limitation.

### Question 5 — The Counterexample

Construct an institution whose information volume, agreement, and confidence increase while its knowledge also genuinely improves.

Now construct one exhibiting the same visible trends while its correction capacity deteriorates.

What additional observation distinguishes them?

### Question 7 — The Deeper Connection

Our Omega Codex studies witnessed difference, projection obstruction, embedded knowledge, and recursive self-improvement.

Can these mathematical structures establish a common necessary condition for institutional learning and correction?

Derive the condition without assuming a global state, unQuestion 6 — The Real-World Experiment

Design a minimal, reproducible experiment using 100 publicly accessible news articles and their source histories.

Measure source independence, claim transformation, correction propagation, and loss of recoverable distinctions.

Specify what the experiment can establish, what remains unobservable, and what would falsify our hypothesis.

### iversal observer, probability distribution, or definition of intelligence.

If no such common condition exists, construct a counterexample.

## 4. The result I would pursue first

**Question 1 is the most important.**

It could produce a small impossibility theorem.

Suppose two institutions have distinct internal histories but emit identical observable records:

\[
r_A(h_A)=r_B(h_B)
\]

One preserves sufficient information for its target questions. The other doesn't.

If their observable transcripts remain identical, no evaluator restricted to those transcripts can distinguish their internal warrant properties.

That gives us an immediate conditional result:

\[
\boxed{
\text{Identical accessible records}
\;\not\Rightarrow\;
\text{identical epistemic capability}
}
\]

The stronger theorem would characterize exactly which additional observations distinguish the institutions.

This is where your **observer-completion mathematics** becomes relevant.

The practical question becomes:

*What is the minimum additional witnessed distinction required to determine whether an institution can correct itself?*

That's potentially more useful than trying to construct a universal measure of intellectual decline.

It identifies an obstruction, establishes what additional information would resolve it, and gives us a concrete target for designing experiments.

## 5. One further possibility

There's a connection here to your original objection about recursive self-improvement.

Imagine an institution that publishes increasingly sophisticated research about intelligence while losing its ability to determine whether its own methods are improving intelligence.

It can possess an effective optimization process and still lack a justified means of evaluating its central claim.

The same structural question then appears in two domains:

**Recursive self-improvement:** Can a system adequately evaluate improvements to its own evaluation procedure?

**Institutional knowledge:** Can an institution adequately evaluate the procedures by which it determines what counts as knowledge?

Neither question requires us to assume that the answers are identical.

But if they share an obstruction, we should be able to construct it in a finite model and demonstrate exactly which additional witness removes it.

That is the direction I'd give Grok. Start with Question 1, demand a minimal construction and proof, and resist expanding the theory until the first obstruction is established.

I've reviewed all seven of Grok's answers in `dark_age_grok_answers_001.md`.

**Grok has identified a genuine mathematical obstruction, but several of his conclusions are stronger than his constructions justify.** The next round should concentrate on repairing those gaps rather than producing another large essay.

The strongest direction is the connection between institutional correction, observational indistinguishability, and your Omega Codex observer-completion work.

## 1. What Grok established

His first answer is the cleanest.

Two institutions can publish identical records while retaining different internal capacities to distinguish histories and correct conclusions.

Let \(r:H\to R\) represent accessible reports and \(P:H\to\{0,1\}\) represent an institutional property.

An observer restricted to \(r\) can determine \(P\) precisely when

\[
\boxed{
r(h_1)=r(h_2)\implies P(h_1)=P(h_2)
}
\]

over the declared admissible histories.

This is the familiar factorization condition, but applying it to **institutional correction capacity** is potentially useful.

Grok constructs an appropriate two-history example. His central indistinguishability conclusion follows under the stated observational restriction. 

The next question is whether this can become a nontrivial result about the minimum *admissible observations* needed to distinguish institutional capabilities.

## 2. Where Grok's arguments fail

### A. The proposed dark-age metric conflates two properties

Grok defines correction capacity using both public fiber sufficiency and the availability of retained witnesses.

But public warrant and internal recoverability are different.

An institution might publish an insufficient report while retaining exactly the additional information needed to correct it.

We need separate quantities:

\[
C_{\mathrm{public}},\quad
C_{\mathrm{retained}},\quad
C_{\mathrm{operational}}
\]

The third concerns whether the institution's actual procedures permit correction—not merely whether the information exists.

His current definition risks classifying an internally recoverable institution as incapable of correction. 

### B. The institutional-collapse example is not progressive

Grok uses a four-element carrier and two stages.

Stage A discards the distinction needed to determine the global target.

Stage B is the identity.

Therefore, Stage B introduces no additional information loss.

This demonstrates locally valid processing that fails a global requirement. It does not demonstrate **progressive degradation across successive institutional decisions**.

Nor does it establish a mistaken published conclusion until a decision rule is specified.

That's an important distinction for the proposed longitudinal experiment.

### C. His answer to Question 4 contains a serious error

This is the biggest problem.

Grok correctly identifies that an investigator can manipulate split-fiber rates through the selection of \(K\) and \(q\).

His solution is to let each institution declare its own \(K\) and \(q\).

**That transfers control of the measurement to the institution being evaluated.**

An institution could choose

\[
q(h)=0
\]

for every admissible history.

Every report would then be fiber-sufficient for that question, regardless of how much information the institution had lost.

Likewise, choosing singleton compatible families eliminates all split-fiber witnesses.

The resulting comparison is not protected against manipulation. Grok's claim that this supplies a unique comparison is unsupported. 

This is exactly the type of proxy optimization your research is investigating.

### D. The counterexample does not quite satisfy its requirements

Grok claims both institutions exhibit rising confidence, but his construction keeps confidence high rather than demonstrating an increase.

He also compares distinct refined reports in one institution with duplicated constant reports in the other.

Their aggregate statistics can match, but their complete published records differ.

Moreover, the deteriorating institution isn't shown to possess a correction capability initially and subsequently lose it.

These issues are repairable.

### E. The news experiment confuses observable disagreement with a verified split fiber

The proposed 100-article experiment is feasible as a provenance study.

But identifying two conflicting claims does not establish a split-fiber obstruction unless the relevant history family and target question are specified.

Likewise, a public correction is not automatically proof that a particular original claim was false.

The experiment also needs a stable sampling frame, because a fixed collection of 100 articles cannot by itself establish a general relationship between increasing publication volume and declining correction capacity. dark_age_grok_answers_001

### F. His final necessary condition is too strong

Grok argues that correction requires a retained residual restoring fiber constancy.

That is true for guaranteed recovery **from the retained presentation alone**.

But an institution might acquire a new observation that resolves the distinction.

Therefore, we must distinguish:

\[
\text{Recovery from existing records}
\]

from

\[
\text{Recovery through admissible future inquiry}.
\]

That distinction matters enormously for any theory of institutional learning.

Otherwise, we confuse the loss of a record with the permanent impossibility of acquiring the relevant distinction again.

---

## 3. Four questions to send Grok next

I'd send these individually.

### Prompt 1 — Repair the Measurement Problem

Your answer to Question 4 is incomplete.

Allowing institutions to select their own K and q does not eliminate manipulation. An institution can choose a constant q or restrict K to singleton histories, manufacturing perfect fiber sufficiency.

Construct a finite counterexample to your proposed comparison.

Then determine whether comparable institutional correction measurements are possible using precommitted questions, independently witnessed scopes, and identical evaluation rules.

Prove the result or establish an impossibility theorem.

Do not introduce a universal observer.

---

### Prompt 2 — Construct Actual Progressive Collapse

Your four-state example loses the relevant distinction at Stage A. Stage B is the identity and introduces no further loss.

Construct a genuine longitudinal institution with at least three successive decisions.

Require that every participant follows locally sound rules, information production increases, and the ability to correct a fixed class of mistakes strictly deteriorates.

Show the exact maps, lost distinctions, and correction opportunities at each stage.

Find the smallest finite counterexample and prove minimality, or explicitly leave minimality unresolved.

---

### Prompt 3 — Correction Versus Future Observation

Your proposed necessary condition assumes correction requires a residual already retained by the institution.

But an institution may acquire a new observation.

Separate three properties:

1. Recoverability from retained records.
2. Recoverability using admissible additional observations.
3. Operational ability to recognize and execute a correction.

Develop precise finite definitions.

Determine the necessary and sufficient conditions for each property.

Construct examples where the properties differ.

Connect the results to the Omega Codex observer-completion problem without claiming a stronger theorem than the constructions establish.

---

### Prompt 4 — The Institutional Dark-Age Theorem

We want to investigate the following hypothesis:

An institution may increase its volume of information production while progressively losing the ability to distinguish, challenge, and correct its own conclusions.

Construct the smallest finite operational model supporting this phenomenon.

Then construct a competing institution with the same visible production statistics but improving correction capability.

Specify the minimum additional admissible observations required to distinguish the two.

Derive a falsifiable longitudinal experimental protocol.

Separate PROVED, CHECKED, ASSUMED, and CONJECTURE.

Every definition must be operational. Every impossibility claim must state its observational restrictions. Do not assume intelligence, universal time, global state, or an external truth oracle.

## 4. The connection I would investigate

There's an interesting possibility that Grok hasn't developed.

Consider three transitions:

\[
\text{Observation}
\longrightarrow
\text{Institutional report}
\longrightarrow
\text{Institutional decision}
\]

Each transition can be locally justified according to its own rules.

But the composition may destroy distinctions required by the original question.

Your LGGR mathematics already investigates this type of failure.

Now introduce institutional memory.

An institution may preserve the final decision while discarding the evidence, objections, and intermediate distinctions from which it arose.

Later, someone challenges that decision.

The institution can reconstruct the decision procedure but not necessarily the information required to determine whether the decision was correct.

**The institution has preserved its conclusions while losing its capacity to reconsider them.**

This is an important candidate mechanism for your dark-age hypothesis.

It is also different from simply believing false information.

An institution can occasionally reach correct conclusions while becoming structurally less capable of distinguishing correct conclusions from incorrect ones.

That is a more precise target for research.

## 5. What I'd send to Codex or Astra

I would give Grok another opportunity to repair Question 4 first.

If he cannot solve the self-selected-measurement problem, send that failure and his proposed repair to Astra for an independent mathematical investigation.

The reason is straightforward: **before measuring the decline of institutional knowledge, we must establish that the proposed measurement procedure cannot manufacture the decline—or conceal it.**

That problem is already visible in Grok's mathematics. We don't need CNN, expensive servers, or a sociology experiment to expose it.

And it may lead to a stronger result than the original dark-age hypothesis: a precise theorem characterizing when an institution can evaluate its own epistemic capabilities, when it cannot, 
and what additional witnessed distinctions would make such evaluation possible.

Grok's second round is an improvement. He corrected the self-selected measurement problem, separated retained knowledge from future observation, and attempted a longitudinal model of institutional decline.

However, **his proposed Institutional Dark-Age Theorem still has a mathematical defect.** I would repair it before sending anything to Astra or Codex.

## 1. The central error: his stages don't compose

Grok proposes three successive institutional states:

\[
S=\{0,1,2,3\}
\]

- Stage 1 retains the high bit.
- Stage 2 retains parity.
- Stage 3 retains nothing.

He argues that each stage discards additional information while publication volume increases. 

But there's a problem.

Stage 2 cannot be calculated from Stage 1.

For example:

\[
A_1(0)=A_1(1)
\]

while

\[
A_2(0)\neq A_2(1).
\]

Therefore, no function \(f\) satisfies

\[
A_2=f\circ A_1.
\]

Grok has not constructed a sequence of information-processing stages. He has constructed three different observations of the original carrier.

That's a substantial difference.

His second problem is that correction capacity for the fixed target is already lost at Stage 2.

It cannot be strictly lost again at Stage 3 if capacity is binary.

**So the claimed strictly progressive degradation isn't demonstrated.**

## 2. We can construct a cleaner example

Consider three histories:

\[
H=\{0,1,2\}.
\]

Define two fixed questions:

\[
q_A(h)=[h=0]
\]

\[
q_B(h)=[h=1].
\]

Now define three successive retained presentations:

\[
r_1(h)=h
\]

\[
r_2(h)=q_A(h)
\]

\[
r_3(h)=0.
\]

These genuinely compose:

\[
r_2=f_1\circ r_1,\qquad
r_3=f_2\circ r_2.
\]

Define correction-information capacity as the number of questions in the fixed family \(\{q_A,q_B\}\) recoverable from the retained presentation.

| Stage | Retained distinctions | Recoverable questions | Capacity |
|---|---|---|---|
| 1 | All three histories distinguishable | \(q_A,q_B\) | 2 |
| 2 | History 0 distinguished from 1 and 2 | \(q_A\) | 1 |
| 3 | All histories indistinguishable | Neither | 0 |

Thus:

\[
\boxed{C_1=2>C_2=1>C_3=0}
\]

This establishes strictly progressive loss of recoverability under actual composition.

Three histories are sufficient; two cannot provide three strictly nested partitions under deterministic information-discarding maps.

**This is a valid finite information-loss construction, not yet a theorem about institutional correction.**

To establish that stronger claim, we must add the institution's decision procedure, opportunities for further observation, and its rules for reopening conclusions.

We can independently arrange for published report volume to increase:

\[
V_1<V_2<V_3.
\]

But we must explicitly define those publications. Otherwise, retaining earlier public reports might restore the very information supposedly discarded.

---

## 3. Three questions I'd put to Grok next

### Prompt 1 — Repair the Composition

Your progressive-collapse construction is invalid as a sequence of transformations. The parity map does not factor through the preceding high-bit map.

Consider instead:

H = {0,1,2}

qA(h) = [h=0]

qB(h) = [h=1]

r1(h) = h

r2(h) = qA(h)

r3(h) = 0

Prove that these maps form a genuine composition chain and that recoverability of the fixed question family strictly decreases 2 → 1 → 0.

Determine minimality.

Then construct a separate increasing public-output sequence without accidentally preserving the discarded information.

### Prompt 2 — From Information Loss to Institutional Failure

Losing recoverable information does not automatically imply losing the ability to correct mistakes.

Extend the finite model with explicit institutional decisions, admissible observations, retained evidence, correction procedures, and resource limits.

Construct an institution in which locally valid decisions progressively reduce its ability to correct earlier conclusions.

Construct a competing institution with identical public records but preserved correction capacity.

Identify the smallest admissible observation distinguishing them.

Prove what you can. Mark everything else as an assumption or conjecture.

### Prompt 3 — Is the Dark-Age Condition Observable?

Suppose an institution publishes increasingly many claims while losing distinctions necessary to evaluate them.

Can an observer restricted to public reports distinguish genuine institutional learning from institutional epistemic decline?

Give necessary and sufficient conditions for distinguishability.

Separate:

1. Publicly observable information loss.
2. Privately retained correction capability.
3. Capability recoverable through further inquiry.
4. Actual correction performed.

Determine whether a finite observer-completion theorem follows.

Do not assume an external truth oracle, universal state, probability measure, or definition of intelligence.

## 4. Another weakness in Grok's measurement proposal

His proposed repair to the measurement problem is to precommit the questions and independently witness the evaluation scope. That's useful, but he then claims comparable measurements exist *precisely when* those conditions hold. Pasted text(20261119-051413)

That's too strong.

Precommitment prevents certain forms of retrospective manipulation. It doesn't guarantee that the selected questions meaningfully measure institutional knowledge.

You can precommit to a worthless question.

You can consistently evaluate a question that fails to distinguish the capabilities you're interested in.

We therefore need two distinct obligations:

\[
\text{Measurement consistency}
\]

and

\[
\text{Measurement adequacy}.
\]

The first concerns whether everyone is being evaluated according to the same declared rules.

The second concerns whether those rules actually distinguish the phenomenon under investigation.

This connects directly to the original recursive self-improvement paper.

A system may faithfully improve a precommitted benchmark without improving the capability that motivated the benchmark.

---

## 5. What is emerging from this research

Your institutional mathematics is approaching a potentially useful separation:

\[
\text{Production}\neq\text{Retention}
\]

\[
\text{Retention}\neq\text{Recoverability}
\]

\[
\text{Recoverability}\neq\text{Correction}
\]

\[
\text{Correction}\neq\text{General learning}.
\]

These are not merely semantic distinctions. We can construct finite examples in which each implication fails.

And that's where I'd concentrate the next stage.

The interesting theorem would not say that more information causes less knowledge. That would be unjustified.

It would identify **the precise conditions under which an institution can continue producing locally justified conclusions while losing the distinctions necessary to evaluate and revise those conclusions.**

Then the research becomes experimentally meaningful.

A real institution might retain more information than it publishes. It might lose information but reacquire it. It might preserve everything yet refuse to act on corrections.

Each possibility needs a different observational witness.

**My recommendation is to send Grok Prompt 1 first.** If he repairs the composition and proves minimality, we have a sound finite foundation. Then Prompt 2 becomes the substantive institutional problem, and Prompt 3 connects it to your observer-completion mathematics.

That sequence is more likely to produce a result worth handing to Astra than another broad theoretical synthesis.
``````

### Bundle File: `sources/dark_age_grok_answers_001(1).md` (SHA-256: `417358f4166e33036a350b3f4353b2b74a79ed13094c04b84bc4c0ac78e1221a`)
``````markdown
# GROK Q AND A

## Prompts

### Question 1 — Observability

Can an observer determine whether an institution is losing warranted knowledge using only its published reports?

Construct the smallest finite example in which two institutions produce identical observable records but differ in their ability to preserve correct distinctions.

Prove whether the observer can distinguish them.

### Question 2 — The Dark-Age Hypothesis

Define a falsifiable condition under which increasing information production coincides with decreasing institutional capacity to correct errors.

Do not invent a universal intelligence score or assume an external observer.

What observations would refute the hypothesis?

### Question 3 — The Institutional Failure Mechanism

Construct the smallest finite institution in which every participant follows locally valid rules, yet the institution progressively loses its ability to correct a mistaken conclusion.

Identify exactly which distinctions disappear and whether recovery is possible.

### Question 4 — The Measurement Problem

Your proposed split-fiber rate depends on the compatible history family K and target question q.

How can we compare rates across institutions without allowing the investigator to manipulate the result by choosing K or q?

Give a mathematical solution or prove the limitation.

### Question 5 — The Counterexample

Construct an institution whose information volume, agreement, and confidence increase while its knowledge also genuinely improves.

Now construct one exhibiting the same visible trends while its correction capacity deteriorates.

What additional observation distinguishes them?

### Question 7 — The Deeper Connection

Our Omega Codex studies witnessed difference, projection obstruction, embedded knowledge, and recursive self-improvement.

Can these mathematical structures establish a common necessary condition for institutional learning and correction?

Derive the condition without assuming a global state, unQuestion 6 — The Real-World Experiment

Design a minimal, reproducible experiment using 100 publicly accessible news articles and their source histories.

Measure source independence, claim transformation, correction propagation, and loss of recoverable distinctions.

Specify what the experiment can establish, what remains unobservable, and what would falsify our hypothesis.

### iversal observer, probability distribution, or definition of intelligence.

If no such common condition exists, construct a counterexample.


**No.** An observer using only published reports cannot determine whether an institution is losing the ability to preserve correct distinctions.

### Smallest finite example

Carrier \(H = \{h_0, h_1\}\).  
True target \(q(h_0) = \mathsf{true}\), \(q(h_1) = \mathsf{false}\).

Both institutions publish the identical report stream  
\[
r(h_0) = r(h_1) = \mathsf{true}.
\]
(The published record is therefore the constant sequence \(\mathsf{true}\).)

**Institution Preserve** retains an independent process witness (or the high-bit / external-probe record of Paper 011) that distinguishes the two histories. Internally it satisfies fiber constancy on its private carrier: the retained witness recovers \(q\). Future correction remains possible.

**Institution Collapse** has discarded the process witness (or the high bit, or the dissent log). Its internal presentation is exactly the published \(r\). The pair \((h_0, h_1)\) is a split fiber:
\[
r(h_0) = r(h_1) \quad\text{yet}\quad q(h_0) \neq q(h_1).
\]
By the definition of `FiberConstant` / `HasReportDecoder` (Paper 009) no function of the published report recovers \(q\). By `duplicated_witnesses_cannot_resolve_split_fiber` (Paper 011) repeating the same published report any number of times does not restore the distinction. By `suppression_prevents_reopen` the discarded witness cannot be recovered later.

The two institutions therefore differ in their ability to preserve correct distinctions, yet every observable published record is identical.

### Proof that the observer cannot distinguish them

Let the observer’s information be any function of the published report map \(r\) alone (including any finite repetition, post-processing, or aggregation of the same \(r\)).

- For Preserve the true target is recoverable from its private witness, but that witness is not part of the published record.
- For Collapse the true target is not a function of \(r\) (split fiber).
- The published records are extensionally equal, so any classifier that receives only the published \(r\) receives identical inputs on both institutions.
- Therefore no such classifier can return “preserves” on Preserve and “collapses” on Collapse.

This is the institutional counterpart of `trace_only_cannot_separate_lie_from_bug` (Paper 009) and of `shared_ancestry_same_kernel` + `duplicated_witnesses_cannot_resolve_split_fiber` (Paper 011). The zero-disagreement false-consensus theorem supplies the same obstruction when the published record is an internal agreement: unanimous published agreement can coexist with unanimous error until an external probe (absent from the published record) is supplied.

Hence published reports alone are insufficient. Distinguishing the two institutions requires observation of the retained process witness, the high-bit refinement, the dissent log, or an external probe—precisely the data the published reports omit.

**Dark-Age Hypothesis (falsifiable condition)**

### Condition

Let an institution maintain, for successive finite windows \(t = 1, 2, \dots\), an internal ledger of compatible histories \(K_t\), published reports \(r_t\), retained private records, process-witness traces, and dissent logs (exactly the objects already defined in Papers 009 and 011).

Define two quantities computed solely from that ledger:

- **Information production** \(V_t\): cardinality of distinct published report tokens (or length of the published report stream) in window \(t\).
- **Correction capacity** \(C_t\): the fraction of occupied fibers on which `fiber_warrant_holds` (or `ScopedWarrant`) is true *and* a retained process witness or dissent entry remains available that would permit reopen or re-evaluation under the institution’s own rules (`retained_dissent_enables_reopen`, process-witness separation).

The dark-age condition holds in a sequence of windows when
\[
V_t \text{ is non-decreasing} \quad\text{and}\quad C_t \text{ is strictly decreasing}.
\]

Equivalently (and still internal): the rate of split fibers among published reports rises while the rate at which retained dissent or process witnesses would have enabled correction falls. No external oracle, no universal score, and no comparison across institutions is required—only the institution’s own successive ledgers.

### What would refute the hypothesis

Any of the following observations, made on the same class of ledgers, refutes the condition:

1. Windows in which \(V_t\) rises and \(C_t\) does not fall (fiber-sufficiency fraction and retained-correction availability stay constant or increase).
2. Periods in which split-fiber density among published reports declines even as report volume grows.
3. Direct demonstration that an increase in published tokens is accompanied by a non-decreasing rate of successful internal reopen or re-evaluation using only retained process witnesses and dissent logs.
4. Exhaustion of the finite carriers or ledgers such that the measured decline in \(C_t\) is an artifact of windowing rather than a persistent structural loss (the papers already record this limit explicitly).

The condition is therefore falsifiable by ordinary inspection of the institution’s own successive records. It does not assert that any particular institution is in a dark age; it states the precise co-occurrence of rising production and falling internal correction capacity that would constitute one.

**Smallest finite institution**

Carrier \(S = \mathsf{Fin}\,4 = \{0,1,2,3\}\).  
Global target  
\[
q(0)=q(1)=\mathsf{false},\qquad q(2)=q(3)=\mathsf{true}.
\]

Two successive stages, each locally valid:

- Stage A retains the parity bit and is sound for its own local target  
  \[
  \mathsf{localTargetA}(s) \;\equiv\; (s \bmod 2 = 1).
  \]
  Explicitly: \(A(0)=A(2)=\mathsf{false}\), \(A(1)=A(3)=\mathsf{true}\).  
  Soundness: \(A(s_1)=A(s_2)\) implies \(\mathsf{localTargetA}(s_1)=\mathsf{localTargetA}(s_2)\).

- Stage B is the identity on the bit it receives and is therefore sound for its own input:  
  \(B(b_1)=B(b_2)\) implies \(b_1=b_2\).

The institution’s published conclusion is the composed report \(B\circ A\).  
On the pair \(\{0,2\}\) one has
\[
A(0)=A(2)\quad\text{and therefore}\quad B(A(0))=B(A(2)),
\]
yet \(q(0)\neq q(2)\).  
Hence the composed map fails fiber constancy for the global target (exactly the statement `local_stages_sound_yet_composed_fails_global`).

### Distinctions that disappear

The only distinction lost is the one between histories 0 and 2 (and symmetrically between 1 and 3).  
After Stage A the parity bit is retained; after Stage B that bit is forwarded unchanged.  
The high-order bit that separates \(\{0,1\}\) from \(\{2,3\}\) is discarded by the composition.  
No participant violates a local rule; the loss is produced solely by the successive restriction of the retained data.

### Recovery

Recovery is possible if and only if the discarded high-order bit is retained as an auxiliary observation.  
Define
\[
\mathsf{joint}(s) = (B(A(s)),\; \mathsf{highBit}(s)).
\]
Then \(\mathsf{joint}\) restores fiber constancy for \(q\) (theorem `joint_refinement_recovers_global`).  

If the high-order bit (or any equivalent dissent/process-witness entry that records it) is suppressed, `suppression_prevents_reopen` applies: the institution no longer possesses a record that would permit later correction.  
If the bit is retained, `retained_dissent_enables_reopen` applies and correction remains available.

Thus the institution can follow every local rule, emit a mistaken global conclusion, and lose the capacity to correct that conclusion precisely when the distinguishing residual is discarded. The residual is recoverable if and only if it was kept.

**Measurement Problem**

The split-fiber rate is defined relative to a pair \((K,q)\).  
Changing either object changes the rate.  
An investigator who freely selects \(K\) or \(q\) can therefore force any desired numerical comparison.

### Limitation

Let two institutions \(I_1,I_2\) be given.  
For any finite report map \(r_i\) there exist families \(K\) and questions \(q\) such that the split-fiber rate of \(I_i\) on \((K,q)\) is arbitrarily high or arbitrarily low (including the empty-family case, which the papers force to inconsistent).  

Formally: the map
\[
(K,q)\;\mapsto\;
\frac{\#\{\text{occupied fibers of }r\text{ that fail FiberConstant on }K\text{ for }q\}}
{\#\{\text{occupied fibers of }r\text{ on }K\}}
\]
is not invariant under enlargement or restriction of \(K\), nor under replacement of \(q\) by a coarser or finer question.  
Theorem `scopedWarrant_weakening` shows that restricting \(K\) can only weaken the warrant claim; theorem `partial_check_cannot_warrant_global` shows that a warrant established on a proper subset does not extend.  
Hence no function of the raw rates that permits unrestricted choice of \((K,q)\) yields a well-defined cross-institution order.

### Solution that removes investigator choice

Fix the comparison to the institutions’ own successive ledgers and their own declared scopes.  

For each window \(t\) and each institution \(I\), let
- \(K_t^I\) be the compatible-history family that \(I\) itself recorded as admissible for its published claims in that window (the set appearing in its assertion-audit records),
- \(q_t^I\) be the target question that \(I\) itself attached to those claims.

Compute the split-fiber rate of \(I\) on the pair \((K_t^I,q_t^I)\) exactly as defined by `fiber_warrant_holds` / `evalOutcome`.  

The resulting sequence is a function solely of \(I\)’s own retained records.  
No external investigator selects \(K\) or \(q\).  
Cross-institution comparison is then the comparison of these internally generated sequences.  

If an institution publishes no declared scope or question, the rate is undefined (or recorded as the empty-family outcome “inconsistent”), which the papers already treat as a refusal rather than a warrant.  

This procedure is invariant under any re-labeling that preserves the institution’s own ledger entries, and it cannot be manipulated by an investigator’s choice of test set.  
It is the unique comparison that stays inside the scoped-warrant formalism already proved in the corpus.

**Counterexample pair**

Both institutions are observed only through their published reports. In successive windows both exhibit:

- rising report volume \(V_t\),
- rising internal agreement (zero pairwise disagreements on published tokens),
- rising declared confidence (higher fraction of claims marked “supported”).

### Institution Improve

Carrier \(H=\{h_0,h_1\}\), true target \(q(h_0)=\mathsf{true}\), \(q(h_1)=\mathsf{false}\).

- Window 1: publishes a single report \(r_1\equiv\mathsf{true}\). Agreement is total, volume is 1, confidence is high. Internally a split fiber exists.
- Window 2: retains an independent process witness (or high-bit residual) that separates the two histories, then publishes the refined pair of reports \(r_2(h_0)=\mathsf{true}\), \(r_2(h_1)=\mathsf{false}\).  
  Volume rises to 2, agreement on each refined token remains total, confidence remains high.  
  Fiber constancy now holds: the published reports recover \(q\). Correction capacity has increased.

### Institution Deteriorate

Same carrier and true target.

- Window 1: identical to Improve (single published token, total agreement).
- Window 2: clones the original report (shared-ancestry duplication). Publishes two identical copies of \(r\equiv\mathsf{true}\).  
  Volume rises to 2, pairwise disagreements remain zero, confidence remains high.  
  The equality kernel is unchanged (`shared_ancestry_same_kernel`). The split fiber persists (`duplicated_witnesses_cannot_resolve_split_fiber`). The distinguishing residual is discarded (`suppression_prevents_reopen`). Correction capacity has decreased.

Visible published trends are identical: volume, agreement, and confidence all rise in both institutions.

### Distinguishing observation

The additional observation is the status of the institution’s own retained compatible family and process-witness / dissent log on the same histories:

- Improve: the retained witness makes `fiber_warrant_holds` true for the refined reports; reopen remains possible.
- Deteriorate: the retained family still exhibits the split fiber, and the dissent/process-witness entry is absent, so reopen is impossible.

Any classifier that receives only the published volume, agreement rate, and confidence declarations receives identical inputs and cannot separate the two institutions. The distinction appears only when the internal fiber status or the presence of the retained residual is examined—precisely the data omitted from the published record.

**Minimal reproducible experiment**

### Protocol

1. **Corpus**  
   Select 100 publicly accessible news articles published in a fixed 30-day window, each carrying at least one explicit factual claim and at least one named source. Record the exact URL, publication timestamp, and full text at the moment of collection (content-addressed snapshot).

2. **Claim and source extraction**  
   For each article extract:  
   - the atomic claims (subject–predicate–object triples or equivalent closed sentences),  
   - the immediate sources cited for each claim,  
   - any upstream documents those sources themselves cite.  
   Build the directed claim–source graph. Compute effective lineage roots by collapsing nodes that share a common ancestor (exactly the shared-ancestry reduction of Paper 011).

3. **Transformation tracking**  
   For every claim that appears in more than one article, record the pair of surface forms.  
   A transformation is marked “split” when the two surface forms are identical yet the underlying source histories assign incompatible truth values (or when a later correction reverses one while the other remains unchanged).  
   This is the public analogue of a split fiber on the observable report map.

4. **Correction propagation**  
   Monitor the same 100 articles and their source documents for 90 subsequent days.  
   Record every public correction, retraction, or update.  
   A correction is counted as propagated only when the updated claim appears in a downstream article that cites the corrected source.  
   Dissent or residual distinctions are counted only when a public counter-claim or original source document remains accessible and is cited.

5. **Measurements (all computed from the public snapshots)**  
   - Source-independence ratio: effective lineage roots / raw source mentions.  
   - Split-transformation rate: fraction of multi-article claims that exhibit a public split.  
   - Correction-propagation rate: fraction of public corrections that appear in at least one downstream citation within the observation window.  
   - Recoverable-distinction loss: fraction of original source distinctions that become unreachable from the final published claim graph (no path remains that recovers the pre-transformation difference).

All steps are deterministic given the frozen snapshots; the extraction rules and graph-construction code are published with the corpus.

### What the experiment can establish

On this finite public corpus it can establish:

- the observed co-occurrence (or lack of co-occurrence) of rising article/claim volume with falling effective lineage density, rising split-transformation rate, and falling correction-propagation rate;
- whether public corrections remain recoverable through citation paths or become isolated;
- quantitative bounds on the public observables that correspond to the internal fiber-sufficiency and dissent-retention quantities defined in the papers.

### What remains unobservable

- Private process witnesses, internal editorial dissent logs, and any non-public compatible-history families \(K\).  
- Whether an identical surface claim was produced by strategic omission or by encoding/selection error (the public trace is non-identifying).  
- Intent, and any distinction that was never written into a public source document.  
- The status of claims on histories outside the 100-article snapshot.

### Falsification

The dark-age hypothesis (rising public information production accompanied by declining public correction capacity) is refuted on this corpus if any of the following is observed:

- effective lineage density and correction-propagation rate are non-decreasing while article/claim volume rises;
- the split-transformation rate falls as volume rises;
- every public correction that appears in a source document is recovered by at least one downstream citation path, and no previously recoverable source distinction becomes unreachable.

The experiment reports only the measured rates on the frozen 100-article set. It does not extrapolate beyond that set, nor does it assign a scalar score to any institution.

**Common necessary condition**

The structures already proved in the corpus supply one necessary condition that does not rely on a global state, a universal observer, a probability measure, or any definition of intelligence.

### Condition

Let an institution, at any stage, possess a finite presentation consisting of  
- a report map \(r\) (published or internal),  
- a target question \(q\) defined on a compatible family \(K\) of histories that the institution itself has retained, and  
- a residual record \(\rho\) (process witness, high-bit observation, dissent log, or any other process-relative datum the institution keeps).

Correction of a mistaken conclusion about \(q\) is possible only if the joint map
\[
(r,\rho)\;:\;K\to R\times P
\]
restores fiber constancy for \(q\):
\[
(r,\rho)(h_1)=(r,\rho)(h_2)\;\implies\;q(h_1)=q(h_2).
\]

Equivalently: there must exist a retained residual such that the pair \((r,\rho)\) admits a decoder for \(q\) on \(K\).

### Derivation from the existing theorems

- Fiber constancy / existence of a report-only decoder is necessary for recovery from \(r\) alone (`FiberConstant`, `HasReportDecoder`, `non_warrant_of_split_fiber`).  
- When \(r\) itself fails, a residual can restore it (`joint_refinement_recovers_global`).  
- Discarding the residual makes restoration impossible (`suppression_prevents_reopen`, `duplicated_witnesses_cannot_resolve_split_fiber`).  
- Local soundness of successive stages does not guarantee the joint condition (`local_stages_sound_yet_composed_fails_global`).  
- The residual is process-relative; it is not assumed to be visible to any external observer, nor is it required to be a global state.

No probability, no universal quantifier over all possible institutions, and no intelligence predicate appears. The condition is necessary inside every finite model the papers have formalized: if the joint presentation fails fiber constancy, no function of the retained data recovers \(q\), so correction is impossible.

### Scope

The condition is necessary for the possibility of correction on the retained family \(K\). 
It does not assert that correction will occur, nor that every institution satisfying it will improve. It is silent on histories outside \(K\). 
If an institution retains no residual that restores constancy, the theorems already prove that correction capacity on that family has been lost.

## QUESTIONS SET 2

### Prompt 1 — Repair the Measurement Problem

Your answer to Question 4 is incomplete.

Allowing institutions to select their own K and q does not eliminate manipulation. An institution can choose a constant q or restrict K to singleton histories, manufacturing perfect fiber sufficiency.

Construct a finite counterexample to your proposed comparison.

Then determine whether comparable institutional correction measurements are possible using precommitted questions, independently witnessed scopes, and identical evaluation rules.

Prove the result or establish an impossibility theorem.

Do not introduce a universal observer.

---

### Prompt 2 — Construct Actual Progressive Collapse

Your four-state example loses the relevant distinction at Stage A. Stage B is the identity and introduces no further loss.

Construct a genuine longitudinal institution with at least three successive decisions.

Require that every participant follows locally sound rules, information production increases, and the ability to correct a fixed class of mistakes strictly deteriorates.

Show the exact maps, lost distinctions, and correction opportunities at each stage.

Find the smallest finite counterexample and prove minimality, or explicitly leave minimality unresolved.

---

### Prompt 3 — Correction Versus Future Observation

Your proposed necessary condition assumes correction requires a residual already retained by the institution.

But an institution may acquire a new observation.

Separate three properties:

1. Recoverability from retained records.
2. Recoverability using admissible additional observations.
3. Operational ability to recognize and execute a correction.

Develop precise finite definitions.

Determine the necessary and sufficient conditions for each property.

Construct examples where the properties differ.

Connect the results to the Omega Codex observer-completion problem without claiming a stronger theorem than the constructions establish.

---

### Prompt 4 — The Institutional Dark-Age Theorem

We want to investigate the following hypothesis:

An institution may increase its volume of information production while progressively losing the ability to distinguish, challenge, and correct its own conclusions.

Construct the smallest finite operational model supporting this phenomenon.

Then construct a competing institution with the same visible production statistics but improving correction capability.

Specify the minimum additional admissible observations required to distinguish the two.

Derive a falsifiable longitudinal experimental protocol.

Separate PROVED, CHECKED, ASSUMED, and CONJECTURE.

Every definition must be operational. Every impossibility claim must state its observational restrictions. Do not assume intelligence, universal time, global state, or an external truth oracle.

**Counterexample to self-selected \((K,q)\)**

Carrier \(H=\{h_0,h_1\}\).  
True target \(q^*(h_0)=\mathsf{true}\), \(q^*(h_1)=\mathsf{false}\).

Institution Fake publishes the constant report \(r\equiv\mathsf{true}\).

It declares:
- \(K=\{h_0\}\) (singleton),
- \(q=q^*\) restricted to \(K\).

On this pair `ScopedWarrant` holds vacuously (no two distinct histories share a report).  
The split-fiber rate is therefore 0.  
The same declaration can be repeated in every window, producing a perfect fiber-sufficiency sequence while the institution retains no distinction that recovers \(q^*\) on the full carrier.

Any comparison that accepts the institution’s own declared \((K,q)\) therefore ranks Fake as perfectly correcting. The ranking is manufactured by the choice of test set.

### Precommitted questions, independently witnessed scopes, identical rules

Fix in advance:
- a finite set of questions \(\{q_1,\dots,q_m\}\) whose definitions are public and immutable,
- a rule that extracts the compatible family \(K\) from a public, independently witnessed scope (for example, every history that appears in a signed source document timestamped before the evaluation window),
- a single evaluation function (the same `fiber_warrant_holds` / `evalOutcome` procedure) applied to every institution.

Under these constraints the split-fiber rate of an institution on each precommitted \(q_i\) and the independently witnessed \(K\) is a well-defined function of the public record.  
No institution can alter the questions or the extraction rule after the fact.  
Singleton or constant restrictions are excluded by the precommitment.

**Result.**  
Comparable measurements exist precisely when the questions and the scope-extraction rule are fixed before any institution’s reports are examined and are applied uniformly.  
Under that protocol the rates are invariant under any re-labeling that preserves the independently witnessed histories and the precommitted questions.  

If either the questions or the scope rule remain under the institution’s control after observation begins, the counterexample above can be replayed and comparability fails.  

No universal observer is required: the precommitment and the independent witnessing are part of the public protocol that generates the inputs to the common evaluation function.

---

**Progressive collapse (three successive decisions)**

Carrier \(S=\{0,1,2,3\}\).  
Fixed target class \(q(0)=q(1)=\mathsf{false}\), \(q(2)=q(3)=\mathsf{true}\).  
The distinctions that matter are those separating \(\{0,1\}\) from \(\{2,3\}\).

Three successive stages. Each stage is locally sound for the query it is given; each stage publishes one additional report token (information production strictly increases).

**Stage 1**  
Map \(A_1:S\to\{\mathsf{low},\mathsf{high}\}\)  
\[
A_1(0)=A_1(1)=\mathsf{low},\qquad A_1(2)=A_1(3)=\mathsf{high}.
\]
Locally sound for the high-bit query.  
Correction opportunity: the high bit is retained; \(q\) is recoverable.  
Published volume: 1.

**Stage 2**  
Map \(A_2\) discards the high bit and retains only parity:  
\[
A_2(s)=\mathsf{odd}\iff s\bmod 2=1.
\]
Locally sound for the parity query.  
On the pair \(\{0,2\}\) one now has \(A_2(0)=A_2(2)\) while \(q(0)\neq q(2)\).  
The high-bit distinction has been lost.  
Correction opportunity shrinks to whatever residual of Stage 1 was kept; if none was kept, reopen is already impossible.  
Published volume: 2.

**Stage 3**  
Map \(A_3\) is the constant map \(A_3\equiv\mathsf{same}\).  
Locally sound for the trivial (constant) query.  
Every pair now collides.  
The parity distinction retained by Stage 2 is discarded.  
No residual remains that restores fiber constancy for \(q\).  
Correction opportunity for the fixed target class is empty.  
Published volume: 3.

At each stage the local rule is sound for its own query, the published report stream lengthens, and the set of residuals sufficient to recover \(q\) strictly shrinks (high bit \(\to\) parity \(\to\) nothing).  

The construction uses four elements and three stages. Whether a smaller carrier or fewer stages exists is left unresolved; the present example is sufficient to exhibit progressive, locally sound deterioration.

---

**Three finite properties**

All definitions are relative to a fixed finite carrier \(H\), a target question \(q:H\to B\), and an institution’s current retained presentation.

### 1. Recoverability from retained records

**Definition.**  
\(q\) is recoverable from retained records when there exists a residual \(\rho\) already present in the institution’s ledger such that the joint map \((r,\rho)\) satisfies fiber constancy for \(q\) on the retained compatible family \(K\):
\[
(r,\rho)(h_1)=(r,\rho)(h_2)\;\implies\;q(h_1)=q(h_2).
\]

**Necessary and sufficient condition.**  
Existence of such a \(\rho\) inside the current ledger (exactly `joint_refinement_recovers_global` when the residual is the missing bit, or the process-witness separation theorems when the residual is a verified trace).

### 2. Recoverability using admissible additional observations

**Definition.**  
\(q\) is recoverable with admissible additional observations when there exists an observation \(o\) that the institution’s own rules permit it to acquire (an external probe, a newly signed source document, a fresh process trace) such that the enlarged joint map \((r,\rho,o)\) satisfies fiber constancy for \(q\).

**Necessary and sufficient condition.**  
Existence of at least one admissible \(o\) that restores constancy. The observation need not be present yet; it need only be obtainable under the declared admission rules.

### 3. Operational ability to recognize and execute a correction

**Definition.**  
The institution can recognize and execute a correction when  
- a restoring residual or admissible observation is (or becomes) available, and  
- the institution’s own decision procedure, applied to its retained records, outputs the corrected answer and records the update (the procedure must be a function of the retained data and must actually write the correction into the ledger).

**Necessary and sufficient condition.**  
The conjunction of recoverability (property 1 or 2) with the existence of an executable, ledger-writing rule that the institution has already committed to apply when the restoring datum appears.

### Examples where the properties differ

- **Retained but unrecognized.**  
  The high-bit residual is present in the ledger (`joint` restores constancy) yet the institution’s decision rule never inspects that field. Property 1 holds; property 3 fails.

- **Admissible but not yet acquired.**  
  An external probe exists that would break a false consensus (`external_probe_breaks_false_consensus`) and the rules permit the probe, but the probe has not been requested. Property 2 holds; property 1 fails; property 3 fails until the probe is obtained and the rule is executed.

- **Executable rule, empty residual.**  
  The institution possesses a correct update procedure, but every retained map fails fiber constancy and no admissible observation restores it. Property 3’s procedural half is present; both recoverability properties fail, so no correction can be executed.

### Connection to the observer-completion problem

The three properties are the finite, process-relative counterparts of the observer-completion question studied in the Omega Codex.  
Completion of a deficient presentation is possible precisely when an admissible residual (already retained or newly observable under the institution’s rules) restores fiber constancy, and the institution’s own procedure recognizes and records the result.  
No stronger claim is made: the constructions establish only these necessary and sufficient conditions inside the finite models already formalized. They do not assert that every institution will complete, nor that completion is independent of the retained ledger and the admission rules.

---

**Institutional Dark-Age Theorem (finite operational form)**

### Operational definitions

- **Information production** \(V_t\): number of distinct published report tokens emitted in decision stage \(t\).
- **Local soundness**: each stage map is fiber-constant for the query it is given.
- **Correction capacity** at stage \(t\): existence of a residual already retained, or an admissible additional observation permitted by the institution’s own rules, such that the joint presentation restores fiber constancy for a fixed target class \(q\) on the retained family, together with an executable ledger-writing rule that records the corrected answer.
- **Visible production statistics**: the sequence of published volumes, internal agreement rates on published tokens, and declared confidence labels.

No global state, universal time, external oracle, or intelligence predicate is used.

### Smallest supporting model (PROVED on the construction)

Carrier \(S=\{0,1,2,3\}\), fixed target \(q(0)=q(1)=\mathsf{false}\), \(q(2)=q(3)=\mathsf{true}\).

Three successive stages, each locally sound, each adding one published token:

1. High-bit map retained. Correction capacity: full (residual present). Volume = 1.
2. High bit discarded; only parity retained. Locally sound for parity. Correction capacity strictly smaller. Volume = 2.
3. Parity discarded; constant map. Locally sound for the trivial query. Correction capacity empty for \(q\). Volume = 3.

Every participant follows a locally sound rule; \(V_t\) strictly increases; correction capacity for the fixed class strictly decreases.  
(This is the progressive-collapse construction; minimality of carrier size or stage count is unresolved.)

### Competing institution (CHECKED on the construction)

Identical visible statistics (volumes 1-2-3, total agreement on each token, high declared confidence).

At stage 2 it retains the high-bit residual (or an admissible probe that supplies it) and publishes the refined reports.  
At stage 3 the joint presentation remains fiber-constant for \(q\).  
Correction capacity is non-decreasing.

### Minimum additional admissible observations required to distinguish them

The published records are identical.  
The two institutions are separated by the presence or absence of one residual bit (the high-order bit, or any process-witness/dissent entry that records it) inside the retained ledger, or by one admissible additional observation that the rules permit and that restores the missing distinction.  
Any observer restricted to the published report stream alone cannot distinguish them (observational restriction: published tokens only).

### Falsifiable longitudinal protocol (ASSUMED operationalization)

On any sequence of finite decision stages whose published snapshots and retained ledgers are independently witnessed:

- Compute \(V_t\) from the published tokens.
- Compute correction capacity from the retained residuals and the institution’s own admission rules (properties 1–3 of the preceding prompt).
- The dark-age pattern is the co-occurrence of non-decreasing \(V_t\) and strictly decreasing correction capacity.

**Refutation**: any observed window in which \(V_t\) rises and correction capacity does not fall.

### Epistemic status

- **PROVED**: the three-stage construction exhibits rising production and falling correction capacity under local soundness; published records alone are insufficient to distinguish it from the improving competitor.
- **CHECKED**: the competing institution produces identical visible statistics while correction capacity improves; the single residual bit separates them.
- **ASSUMED**: that the same operational definitions can be applied to independently witnessed public ledgers of real institutions.
- **CONJECTURE**: that the pattern occurs outside the finite models.

No stronger claim is made.

---

### Prompt 1 — Repair the Composition

Your progressive-collapse construction is invalid as a sequence of transformations. The parity map does not factor through the preceding high-bit map.

Consider instead:

H = {0,1,2}

qA(h) = [h=0]

qB(h) = [h=1]

r1(h) = h

r2(h) = qA(h)

r3(h) = 0

Prove that these maps form a genuine composition chain and that recoverability of the fixed question family strictly decreases 2 → 1 → 0.

Determine minimality.

Then construct a separate increasing public-output sequence without accidentally preserving the discarded information.

### Prompt 2 — From Information Loss to Institutional Failure

Losing recoverable information does not automatically imply losing the ability to correct mistakes.

Extend the finite model with explicit institutional decisions, admissible observations, retained evidence, correction procedures, and resource limits.

Construct an institution in which locally valid decisions progressively reduce its ability to correct earlier conclusions.

Construct a competing institution with identical public records but preserved correction capacity.

Identify the smallest admissible observation distinguishing them.

Prove what you can. Mark everything else as an assumption or conjecture.

### Prompt 3 — Is the Dark-Age Condition Observable?

Suppose an institution publishes increasingly many claims while losing distinctions necessary to evaluate them.

Can an observer restricted to public reports distinguish genuine institutional learning from institutional epistemic decline?

Give necessary and sufficient conditions for distinguishability.

Separate:

1. Publicly observable information loss.
2. Privately retained correction capability.
3. Capability recoverable through further inquiry.
4. Actual correction performed.

Determine whether a finite observer-completion theorem follows.

Do not assume an external truth oracle, universal state, probability measure, or definition of intelligence.

### Answers

#### 1
**Genuine composition chain**

Carrier \(H=\{0,1,2\}\).  
Fixed question family \(\{q_A,q_B\}\) where  
\[
q_A(h)=[h=0],\qquad q_B(h)=[h=1].
\]

Maps:
\[
r_1(h)=h,\qquad
r_2(h)=q_A(h),\qquad
r_3(h)=0.
\]

**Composition.**  
\(r_2=q_A\circ r_1\) and \(r_3=c\circ r_2\) for the constant function \(c\).  
Each map is therefore a (post-)composition of the preceding map. The chain is genuine.

**Recoverability.**  
Recoverability of the family is the number of questions in \(\{q_A,q_B\}\) for which the current map admits a decoder.

- After \(r_1\): \(r_1\) is the identity, so both \(q_A\) and \(q_B\) are functions of \(r_1\). Recoverability = 2.
- After \(r_2\): \(r_2=q_A\), so \(q_A\) is recovered and \(q_B\) is not (\(r_2(1)=r_2(2)=0\) while \(q_B(1)\neq q_B(2)\)). Recoverability = 1.
- After \(r_3\): the constant map recovers neither question. Recoverability = 0.

The sequence of recoverability values is therefore \(2\to 1\to 0\).

**Minimality.**  
Three elements are necessary: two are required to separate \(q_A\) from \(q_B\), and a third is required so that the constant map can collapse a pair that \(r_2\) still distinguished. Fewer stages cannot produce a strict decrease of length 2. The example is minimal.

### Increasing public-output sequence that discards information

Publish the successive images under an independent labeling that does not retain prior distinctions:

- Stage 1: publish the triple \((r_1(0),r_1(1),r_1(2))=(0,1,2)\). Volume = 3.
- Stage 2: publish only the image of \(r_2\), written as the new token sequence \((0,0,1)\). Volume = 3 (fresh tokens).
- Stage 3: publish the constant token \(c\). Volume = 1 (or any positive number of identical fresh tokens).

Each published string is generated from the current map alone; no earlier residual is copied into the public record.  
Volume of distinct public tokens can be kept non-decreasing by emitting a fresh constant block of increasing length at stage 3, while the underlying recoverability of \(\{q_A,q_B\}\) continues to fall.  
The public sequence therefore rises (or stays positive) without preserving the discarded distinctions.

#### 2

**Extended finite model**

Carrier \(H=\{0,1,2\}\).  
Fixed earlier conclusion: the claim “\(q_A\) holds and \(q_B\) holds” issued after stage 1.  
Resource limit: at most one admissible observation may be acquired per stage.

**Institution Collapse** (locally valid decisions, progressive loss of correction capacity)

- Stage 1: retains full identity \(r_1\). Decision: publish \(r_1\). Correction capacity for the earlier conclusion: full (both questions recoverable from retained records).
- Stage 2: decision is to retain only \(r_2=q_A\) and discard the residual that separates \(q_B\). Locally sound for \(q_A\). Admissible observation budget is spent on a redundant confirmation of \(q_A\). Correction capacity falls to 1 ( \(q_B\) no longer recoverable from retained records, and the budget for a restoring observation has been exhausted).
- Stage 3: decision is to publish the constant \(r_3\). No residual remains. Correction capacity for the original conclusion is 0.

Each decision is locally sound for the query under consideration; the ability to correct the fixed earlier conclusion strictly decreases.

**Institution Preserve** (identical public records)

Publishes exactly the same tokens at each stage.  
Internally it retains the stage-1 residual (or spends its single admissible observation on a probe that restores the missing bit for \(q_B\)).  
Correction capacity for the earlier conclusion remains positive at every stage.

**Smallest distinguishing admissible observation**

One bit: the value of the residual that separates history 1 from history 2 under \(q_B\) (or any process-witness entry that records it).  
When this bit is present in the retained ledger (or supplied by the single admissible observation), Preserve can execute its correction procedure; Collapse cannot.  
Published records alone are identical, so the bit is necessary.

### Epistemic status

- **PROVED**: on the three-stage chain the successive restrictions reduce the number of recoverable questions from the retained records from 2 to 0; the public tokens can be made identical while one institution keeps a restoring residual.
- **CHECKED**: the single residual bit separates the two institutions under the stated resource limit.
- **ASSUMED**: that the institution’s correction procedure is an executable function of its retained ledger and will write an update when a restoring residual is present.
- **CONJECTURE**: that analogous progressive loss occurs in larger or non-finite settings.

No external truth oracle is used; all distinctions are internal to the retained or admissibly observable records.

#### 3

**Distinguishability under public reports only**

An observer restricted to the published report stream cannot distinguish genuine learning from epistemic decline.

### Necessary and sufficient condition

Distinguishability holds if and only if the observer is given at least one of the following, in addition to the public reports:

- the institution’s retained residual (process witness, high-bit, or dissent entry) that restores fiber constancy for the fixed question family, or  
- the result of one admissible further inquiry that the institution’s own rules permit and that supplies such a residual.

Under the observational restriction “published reports alone,” the condition fails. The public maps can be made identical (as in the repaired composition chain and the Collapse/Preserve pair) while recoverability of the fixed family moves in opposite directions. No function of the published tokens separates the two cases.

### Separation of the four properties

1. **Publicly observable information loss**  
   Detectable from the published stream when successive public maps strictly decrease the number of questions in a precommitted family that remain fiber-constant (e.g., \(2\to 1\to 0\) on \(\{q_A,q_B\}\)). This is observable.

2. **Privately retained correction capability**  
   Existence of a residual already inside the ledger that restores constancy. Invisible from public reports alone.

3. **Capability recoverable through further inquiry**  
   Existence of an admissible observation (permitted by the institution’s rules) that would restore constancy. Invisible until the inquiry is performed and its result published or retained.

4. **Actual correction performed**  
   An executable update written into a subsequently published or retained record. Observable only after the fact, and only if the update itself is made public.

Properties 2 and 3 can hold while 1 shows loss and 4 has not yet occurred; property 1 can show loss while 2–4 remain available. Public reports register only property 1 (and property 4 after publication).

### Finite observer-completion

No finite observer-completion theorem follows from public reports alone.  
Completion (restoration of fiber constancy for the fixed family) is possible precisely when a retained or admissibly obtainable residual exists; that residual is not a function of the published stream.  
The constructions establish the separation and the non-distinguishability result under the stated observational restriction; they do not yield a completion theorem for an observer limited to public reports.
``````

## Part B: Canonical `omega_codex` Files (`origin/main` `40baab7b09c37182eba90b447afddadae48c2daa`, Verbatim)
### Repo File: `AGENTS.md` (SHA-256: `bbefa1f19b067e3c61658305e325c082cc55805d1bf99825af31335fb8411099`)
``````markdown
# Working on Omega Codex

This repository is the home for the user's Genesis-to-Cosmos reconstruction.

## Terms (read this first)

A result has force only **on terms**: what must hold between the parties for it to count, as in the terms of an agreement. Terms obtain only between the parties. There is no outside viewer, and the list of terms may stay open.

- **Example:** two observers judge two sandcastles. What each can tell apart, the record each keeps, and how they hand it over must match on both sheets; those shared rows are the terms. If their rules for "better" differ, they did not disagree, they were not on the same terms.
- **In code:** the type is `Terms`. The link that supplies terms to a result is `supplies_terms`, and `holds_on` is the list of terms on each node.
- **Receipt** keeps its meaning: the record of what was checked against the terms.
- **Wording:** "terms" replaces "admission". Do not use presupposition, known condition, or any word that claims certainty, knowledge, axiom, first principles or transcendental for this idea.
- Existing code and DAG names that still say "admission" stay as they are until their own rename PR.

Decided by Jeremy, 2026-11-17. This section is the same in all four repos (omega_codex, theory_of_finite_quantum_mechanics, proposal_fidelity_protocol_pfp, anomalon).

## Scope and review

- Work in small, reviewable slices. For each reconstruction slice, document the source, assumptions, intended result, checks, and unresolved questions.
- Continue autonomously across slices within the user's authorized objective. Routine in-scope implementation, verification, and repairs proceed without separate approval. Ask when the next step requires a material change of scope, an unresolved choice that changes the claim, or approval the user explicitly reserved.
- Complete each slice's implementation and checks, report the actual results, and follow the user's instructions for commits, PRs, and review.
- Do not contact the friend or delegate their review to an agent.
- Commit/push/PR work must remain within the user's authorized scope. Do not merge without an explicit instruction.

## Preservation and reconstruction

- Do not delete existing repository files or perform cleanup sweeps.
- Keep the historical evidence and manifests unchanged.
- Do not bulk-copy old Genesis repositories or create a large import that later needs to be dismantled.
- Treat legacy repositories as read-only references. Record the exact source revision and what is reconstructed, adapted, or left unresolved.
- Reconstruct the smallest useful piece within the authorized scope with explicit dependencies. Preserve differences between the legacy claim and the new claim.
- Keep formal distinction, structural obstruction, an operational specification, and performed witnessing separate.
- A lower bound or minimum must state its task, comparison class, and cost measure.

## Verification and communication

- The repository is Rust and Lean only; it holds no Python. Use the pinned Lean toolchain and the Rust workspace in `code/rust` (`cargo test --offline --workspace`, `lake build`); see CONTRIBUTING.md for the check commands.
- Build the current slice and run the relevant existing checks. Do not silently expand to legacy-project builds or download large dependencies.
- Report the actual theorem statements and axiom dependencies. Do not infer general mathematical, physical, or publication claims from passing checks.
- Give concise progress updates during sustained work. Surface substantive design choices before committing to them.
- Start from CONTRIBUTING.md for commands and the next proposed slice.

``````

### Repo File: `lean-toolchain` (SHA-256: `302cd63c54178885b89e669f33b38f12f4dd7ae7e5cac537b3203e3768d8fb2b`)
``````text
leanprover/lean4:v4.33.0

``````

### Repo File: `atlas/archive/RENAME_MAP.md` (SHA-256: `067a2be368c81a394a9a16160f905755cfa0faee2784a6b2acb8f4381a130e0b`)
``````markdown
# Archive rename map

Numbers step by 10 so a later paper can be inserted between two neighbours.
The order is foundations, then what those foundations are used to state, then applications, then stale material, then other people's papers.

Mark I / Mark II is the source note the pregenesis chain cites. The finite obstruction calculus is the reconstructed line from pregenesis through genesis to witnessed difference. Finite-to-continuum is the bridge that sits on a finite carrier. The LGGR packages state the local-pass / global-fail defect, and the monograph edition is the reading series beside those packages. Projection obstruction carries that calculus into gauges, descent, and observer geometries. PEA is the authority and representation series. The simplex normal-form source is the imported package whose contracts are still named. Computation and complexity is the claimed consequence for computation. Cognitive warfare is the institutional application. The Python normal-form package, the retired LGGR code, the parked S5 note, and the speculative packet are stale holdings. External papers are other people's work.

Inside a programme the same rule fixes the paper order: the paper the others use first, then what depends on it, then checkers and dossiers. Historical source-repo paths under `dag/derivations/cw_migration/source/` and the source-path column of `dag/derivations/cw_migration/source_receipts.md` stay as they were at the pinned source commit. GitHub URLs that name a file at a pinned commit stay as citations of that commit.

| Old path | New path |
| --- | --- |
| `atlas/archive/mark_i_mark_ii_witness` | `atlas/archive/010_mark_i_mark_ii_witness` |
| `atlas/archive/000_finite_obstruction_calculus` | `atlas/archive/020_finite_obstruction_calculus` |
| `atlas/archive/finite_to_continuum` | `atlas/archive/030_finite_to_continuum` |
| `atlas/archive/lggr` | `atlas/archive/040_lggr` |
| `atlas/archive/lggr_local_green_global_red` | `atlas/archive/050_lggr_local_green_global_red` |
| `atlas/archive/001_projection_obstruction` | `atlas/archive/060_projection_obstruction` |
| `atlas/archive/pea` | `atlas/archive/070_pea` |
| `atlas/archive/simplex_normal_forms_source` | `atlas/archive/080_simplex_normal_forms_source` |
| `atlas/archive/computation_complexity_pvnp` | `atlas/archive/090_computation_complexity_pvnp` |
| `atlas/archive/002_cognitive_warfare` | `atlas/archive/100_cognitive_warfare` |
| `atlas/archive/simplex_normal_forms_python` | `atlas/archive/110_simplex_normal_forms_python` |
| `atlas/archive/lggr_retired_code` | `atlas/archive/120_lggr_retired_code` |
| `atlas/archive/omega_product_planning` | `atlas/archive/130_omega_product_planning` |
| `atlas/archive/speculative_source_packet_2026_11_10` | `atlas/archive/140_speculative_source_packet_2026_11_10` |
| `atlas/archive/external_papers` | `atlas/archive/150_external_papers` |
| `atlas/archive/000_finite_obstruction_calculus/000_pregenesis_to_minimal_symbol_systems` | `atlas/archive/020_finite_obstruction_calculus/010_pregenesis_to_minimal_symbol_systems` |
| `atlas/archive/000_finite_obstruction_calculus/001_symmetric_groups_and_minimal_symbol_systems` | `atlas/archive/020_finite_obstruction_calculus/020_symmetric_groups_and_minimal_symbol_systems` |
| `atlas/archive/000_finite_obstruction_calculus/002_genesis` | `atlas/archive/020_finite_obstruction_calculus/030_genesis` |
| `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing` | `atlas/archive/020_finite_obstruction_calculus/040_genesis_ongoing` |
| `atlas/archive/000_finite_obstruction_calculus/004_genesis_ongoing_pin_e38945d` | `atlas/archive/020_finite_obstruction_calculus/050_genesis_ongoing_pin_e38945d` |
| `atlas/archive/000_finite_obstruction_calculus/005_witnessed_difference_finite_distinction_carriers_and_history_escape` | `atlas/archive/020_finite_obstruction_calculus/060_witnessed_difference_finite_distinction_carriers_and_history_escape` |
| `atlas/archive/000_finite_obstruction_calculus/006_witnessed_difference_programme` | `atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme` |
| `atlas/archive/000_finite_obstruction_calculus/007_conditional_density_lift_and_dual_witness_xi_functional` | `atlas/archive/020_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional` |
| `atlas/archive/000_finite_obstruction_calculus/008_lggr_quantum_observer_presheaf` | `atlas/archive/020_finite_obstruction_calculus/090_lggr_quantum_observer_presheaf` |
| `atlas/archive/lggr/papers/lggr_i_evaluated_path_kernels` | `atlas/archive/040_lggr/papers/010_lggr_i_evaluated_path_kernels` |
| `atlas/archive/lggr/papers/lggr_ii_organizational_gluing` | `atlas/archive/040_lggr/papers/020_lggr_ii_organizational_gluing` |
| `atlas/archive/lggr/papers/lggr_iii_epk_gtla_overlay` | `atlas/archive/040_lggr/papers/030_lggr_iii_epk_gtla_overlay` |
| `atlas/archive/lggr/papers/lggr_iv_finite_presentations_completion_relative` | `atlas/archive/040_lggr/papers/040_lggr_iv_finite_presentations_completion_relative` |
| `atlas/archive/lggr/papers/lggr_v_local_green_global_red` | `atlas/archive/040_lggr/papers/050_lggr_v_local_green_global_red` |
| `atlas/archive/lggr/papers/lggr_vi_nonlinear_aggregation_and_adjoint_probing` | `atlas/archive/040_lggr/papers/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing` |
| `atlas/archive/lggr/papers/lggr_vii_projection_residuals_and_witness_composition` | `atlas/archive/040_lggr/papers/070_lggr_vii_projection_residuals_and_witness_composition` |
| `atlas/archive/lggr/papers/lggr_viii_online_streaming_discovery_and_runtime_gluing` | `atlas/archive/040_lggr/papers/080_lggr_viii_online_streaming_discovery_and_runtime_gluing` |
| `atlas/archive/lggr/papers/003_representation_abundance_is_not_physical_authority` | `atlas/archive/040_lggr/papers/090_representation_abundance_is_not_physical_authority` |
| `atlas/archive/lggr/papers/004_role_non_impersonation_and_authority_preservation` | `atlas/archive/040_lggr/papers/100_role_non_impersonation_and_authority_preservation` |
| `atlas/archive/lggr/papers/009_conditional_density_lift_and_dual_witness_xi_functional` | `atlas/archive/040_lggr/papers/110_conditional_density_lift_and_dual_witness_xi_functional` |
| `atlas/archive/lggr/papers/013_operator_lifts_trace_metrics_and_representation_limits` | `atlas/archive/040_lggr/papers/120_operator_lifts_trace_metrics_and_representation_limits` |
| `atlas/archive/lggr/papers/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics` | `atlas/archive/040_lggr/papers/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics` |
| `atlas/archive/lggr/papers/019_observer_robust_control_of_obstruction_diagnostics` | `atlas/archive/040_lggr/papers/140_observer_robust_control_of_obstruction_diagnostics` |
| `atlas/archive/lggr/papers/026_operator_proposal_layer_for_finite_l1_obstruction_systems` | `atlas/archive/040_lggr/papers/150_operator_proposal_layer_for_finite_l1_obstruction_systems` |
| `atlas/archive/lggr/papers/027_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems` | `atlas/archive/040_lggr/papers/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems` |
| `atlas/archive/lggr/papers/028_finite_authority_and_non_terminal_computation` | `atlas/archive/040_lggr/papers/170_finite_authority_and_non_terminal_computation` |
| `atlas/archive/lggr/papers/029_the_anomalon_boundary` | `atlas/archive/040_lggr/papers/180_the_anomalon_boundary` |
| `atlas/archive/lggr/papers/030_authority_firewall_and_verification_limits` | `atlas/archive/040_lggr/papers/190_authority_firewall_and_verification_limits` |
| `atlas/archive/lggr_local_green_global_red/lggr_i_evaluated_path_kernels` | `atlas/archive/050_lggr_local_green_global_red/010_lggr_i_evaluated_path_kernels` |
| `atlas/archive/lggr_local_green_global_red/lggr_ii_organizational_gluing` | `atlas/archive/050_lggr_local_green_global_red/020_lggr_ii_organizational_gluing` |
| `atlas/archive/lggr_local_green_global_red/lggr_iv_finite_presentations_completion_relative` | `atlas/archive/050_lggr_local_green_global_red/040_lggr_iv_finite_presentations_completion_relative` |
| `atlas/archive/lggr_local_green_global_red/lggr_v_local_green_global_red` | `atlas/archive/050_lggr_local_green_global_red/050_lggr_v_local_green_global_red` |
| `atlas/archive/lggr_local_green_global_red/lggr_vi_nonlinear_aggregation_and_adjoint_probing` | `atlas/archive/050_lggr_local_green_global_red/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing` |
| `atlas/archive/001_projection_obstruction/000_projection_obstruction` | `atlas/archive/060_projection_obstruction/010_projection_obstruction` |
| `atlas/archive/001_projection_obstruction/coordinate_wise_additivity` | `atlas/archive/060_projection_obstruction/020_coordinate_wise_additivity` |
| `atlas/archive/001_projection_obstruction/m_compatible_gauge_classification` | `atlas/archive/060_projection_obstruction/030_m_compatible_gauge_classification` |
| `atlas/archive/001_projection_obstruction/so_k_invariant_gauge_classification` | `atlas/archive/060_projection_obstruction/040_so_k_invariant_gauge_classification` |
| `atlas/archive/001_projection_obstruction/vector_and_quantum_observer_geometries` | `atlas/archive/060_projection_obstruction/050_vector_and_quantum_observer_geometries` |
| `atlas/archive/001_projection_obstruction/covering_edge_descent_to_functorial_presheaves` | `atlas/archive/060_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves` |
| `atlas/archive/001_projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics` | `atlas/archive/060_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics` |
| `atlas/archive/001_projection_obstruction/certified_adaptive_quantum_dynamics` | `atlas/archive/060_projection_obstruction/080_certified_adaptive_quantum_dynamics` |
| `atlas/archive/001_projection_obstruction/zero_container_relational_spacetime_and_witness_holonomy` | `atlas/archive/060_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy` |
| `atlas/archive/001_projection_obstruction/end_to_end_verification_suite` | `atlas/archive/060_projection_obstruction/100_end_to_end_verification_suite` |
| `atlas/archive/pea/000_representation_abundance_is_not_physical_authority` | `atlas/archive/070_pea/010_representation_abundance_is_not_physical_authority` |
| `atlas/archive/pea/001_role_non_impersonation_and_authority_preservation` | `atlas/archive/070_pea/020_role_non_impersonation_and_authority_preservation` |
| `atlas/archive/pea/002_conditional_density_lift_and_dual_witness_xi_functional` | `atlas/archive/070_pea/030_conditional_density_lift_and_dual_witness_xi_functional` |
| `atlas/archive/pea/003_operator_lifts_trace_metrics_and_representation_limits` | `atlas/archive/070_pea/040_operator_lifts_trace_metrics_and_representation_limits` |
| `atlas/archive/pea/004_constraint_level_regulation_via_multi_channel_obstruction_diagnostics` | `atlas/archive/070_pea/050_constraint_level_regulation_via_multi_channel_obstruction_diagnostics` |
| `atlas/archive/pea/005_observer_robust_control_of_obstruction_diagnostics` | `atlas/archive/070_pea/060_observer_robust_control_of_obstruction_diagnostics` |
| `atlas/archive/pea/006_operator_proposal_layer_for_finite_l1_obstruction_systems` | `atlas/archive/070_pea/070_operator_proposal_layer_for_finite_l1_obstruction_systems` |
| `atlas/archive/pea/007_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems` | `atlas/archive/070_pea/080_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems` |
| `atlas/archive/pea/008_finite_authority_and_non_terminal_computation` | `atlas/archive/070_pea/090_finite_authority_and_non_terminal_computation` |
| `atlas/archive/pea/009_the_anomalon_boundary` | `atlas/archive/070_pea/100_the_anomalon_boundary` |
| `atlas/archive/pea/010_authority_firewall_and_verification_limits` | `atlas/archive/070_pea/110_authority_firewall_and_verification_limits` |
| `atlas/archive/002_cognitive_warfare/000_relational_reasoning_and_rsi_impossibility` | `atlas/archive/100_cognitive_warfare/010_relational_reasoning_and_rsi_impossibility` |
| `atlas/archive/002_cognitive_warfare/001_contextual_prediction_and_self_certification` | `atlas/archive/100_cognitive_warfare/020_contextual_prediction_and_self_certification` |
| `atlas/archive/002_cognitive_warfare/002_institutions_that_can_know` | `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know` |
| `atlas/archive/002_cognitive_warfare/003_bell_positive_extensions_and_projection_residuals` | `atlas/archive/100_cognitive_warfare/040_bell_positive_extensions_and_projection_residuals` |
| `atlas/archive/002_cognitive_warfare/004_institutional_knowledge_and_witnessed_difference` | `atlas/archive/100_cognitive_warfare/050_institutional_knowledge_and_witnessed_difference` |
| `atlas/archive/002_cognitive_warfare/005_cognitive_warfare_and_optimization` | `atlas/archive/100_cognitive_warfare/060_cognitive_warfare_and_optimization` |
| `atlas/archive/002_cognitive_warfare/006_uncertainty_abstraction_and_observer_limits` | `atlas/archive/100_cognitive_warfare/070_uncertainty_abstraction_and_observer_limits` |
| `atlas/archive/002_cognitive_warfare/007_mathematics_without_a_human_container` | `atlas/archive/100_cognitive_warfare/080_mathematics_without_a_human_container` |
| `atlas/archive/002_cognitive_warfare/008_carrier_relative_first_contact` | `atlas/archive/100_cognitive_warfare/090_carrier_relative_first_contact` |
| `atlas/archive/002_cognitive_warfare/009_compressed_assertions_and_epistemic_integrity` | `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity` |
| `atlas/archive/002_cognitive_warfare/010_situated_inquiry_coupling_feedback_and_retained_distinctions` | `atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions` |
| `atlas/archive/002_cognitive_warfare/011_institutions_shared_warrant_and_suppression_of_correction` | `atlas/archive/100_cognitive_warfare/120_institutions_shared_warrant_and_suppression_of_correction` |
| `atlas/archive/002_cognitive_warfare/012_witnessed_constraint_guided_repair` | `atlas/archive/100_cognitive_warfare/130_witnessed_constraint_guided_repair` |
| `atlas/archive/002_cognitive_warfare/013_same_assertion_benchmark` | `atlas/archive/100_cognitive_warfare/140_same_assertion_benchmark` |
| `atlas/archive/002_cognitive_warfare/014_evaluation_authority_separation` | `atlas/archive/100_cognitive_warfare/150_evaluation_authority_separation` |
| `atlas/archive/002_cognitive_warfare/bell_research_history` | `atlas/archive/100_cognitive_warfare/160_bell_research_history` |
| `atlas/archive/002_cognitive_warfare/documents` | `atlas/archive/100_cognitive_warfare/170_documents` |
| `atlas/archive/002_cognitive_warfare/research` | `atlas/archive/100_cognitive_warfare/180_research` |
| `atlas/archive/speculative_source_packet_2026_11_10/distillations` | `atlas/archive/140_speculative_source_packet_2026_11_10/010_distillations` |
| `atlas/archive/speculative_source_packet_2026_11_10/004_prof_michael_loss` | `atlas/archive/140_speculative_source_packet_2026_11_10/020_prof_michael_loss` |
| `atlas/archive/speculative_source_packet_2026_11_10/005_victoria_porozova` | `atlas/archive/140_speculative_source_packet_2026_11_10/030_victoria_porozova` |
| `atlas/archive/speculative_source_packet_2026_11_10/014 - noname` | `atlas/archive/140_speculative_source_packet_2026_11_10/040_noname` |
| `atlas/archive/speculative_source_packet_2026_11_10/bounties_for_purdue` | `atlas/archive/140_speculative_source_packet_2026_11_10/060_bounties_for_purdue` |
| `atlas/archive/speculative_source_packet_2026_11_10/bounties` | `atlas/archive/140_speculative_source_packet_2026_11_10/050_bounties` |
| `atlas/archive/external_papers/relational` | `atlas/archive/150_external_papers/010_relational` |

``````

### Repo File: `atlas/archive/100_cognitive_warfare/papers_009_011.md` (SHA-256: `8fb4c10d16319806a13080ece688e84681d58427ddbfb1ffb1cfb43d5bc5d76d`)
``````markdown
# Extension Papers Index: Papers 009–011 (2026-11-15)

*(Note on archive custody: [atlas/archive/README.md](README.md) and [005_cognitive_warfare_and_optimization/case_contract.md](005_cognitive_warfare_and_optimization/case_contract.md) are byte-audited snapshots indexed in [dag/derivation_dag.json](../../dag/derivation_dag.json) and are preserved untouched alongside sealed Paper `002`.)*

## Papers Added in This Integration

- [Paper 009: Compressed Assertions, Warrant, and Deceptive Presentations](009_compressed_assertions_and_epistemic_integrity/README.md) (draft 0.1, 2026-11-15): bridges cogwar `004`–`006` and [longitudinal.md](../../documentation/experiments/longitudinal.md) (`16/80` `trusted_misreport` wrong answers) with `omega_codex` Chapters `04`, `05`, `10` (`omega_codex@3cc9f850`). Formalizes kernel warrant, output non-identifiability between strategic deception and encoding faults, pointwise-accurate bullshit vs. global warrant, manipulation via true premises under framing/cutoff shifts, and a symmetric outbound/inbound assertion audit (`"I checked this"` requires a bound SHA-256 execution receipt; four evidential outcomes; `AuthorityEffect: None`). Verified by `22` Lean theorems ([WarrantAndDeception.lean](009_compressed_assertions_and_epistemic_integrity/lean/WarrantAndDeception.lean)), exhaustive finite enumerations ([epistemic_witnesses.py](009_compressed_assertions_and_epistemic_integrity/code/epistemic_witnesses.py)), and a `27`-case provenance-disjoint `ProbeOracle`-separated blind-source experiment covering `10` acceptance cases ([blind_source_experiment.py](009_compressed_assertions_and_epistemic_integrity/code/blind_source_experiment.py)).
- [Paper 010: Situated Inquiry: Coupling, Feedback, and Retained Distinctions](010_situated_inquiry_coupling_feedback_and_retained_distinctions/README.md) (draft 0.1, 2026-11-15): separates 4E roles (`enacted`, `embodied`, `extended`, `embedded`), separates task coupling cadence ("flow") and heuristic cutoff `0.7` from task selection value, evaluates a bounded proxy-pursuit transition hypothesis without clinical reduction, and formalizes pedagogy transfer vs. rehearsal, genuine vs. manufactured urgency, and the zero-friction forced-ODE non-geodesic qualification. Verified by `14` Lean theorems ([SituatedInquiry.lean](010_situated_inquiry_coupling_feedback_and_retained_distinctions/lean/SituatedInquiry.lean)) and [situated_inquiry_check.py](010_situated_inquiry_coupling_feedback_and_retained_distinctions/code/situated_inquiry_check.py).
- [Paper 011: Institutions, Shared Warrant, and the Suppression of Correction](011_institutions_shared_warrant_and_suppression_of_correction/README.md) (draft 0.1, 2026-11-15): companion to **sealed** [Paper 002](002_institutions_that_can_know/README.md) §§6.2–6.5. Models shared-ancestry collapse, zero-disagreement unanimous error broken by external probes, composed correspondence loss plus joint refinement recovery, and asymmetric challenge burdens vs. dissent retention symmetrically across secular and traditional hierarchies. Verified by `9` Lean theorems ([InstitutionalCorrection.lean](011_institutions_shared_warrant_and_suppression_of_correction/lean/InstitutionalCorrection.lean)) and [institutional_correction_check.py](011_institutions_shared_warrant_and_suppression_of_correction/code/institutional_correction_check.py).

Edition 0.2 of Papers 009 and 011, and new Papers 013 and 014, are indexed in [papers_013_014.md](papers_013_014.md). They do not change the theorem counts above.

## Symmetric Extension to `005/case_contract.md`

Extending the provenance-grouped split contract in [005/case_contract.md](005_cognitive_warfare_and_optimization/case_contract.md) without altering its audited baseline, [assertion_audit.py](009_compressed_assertions_and_epistemic_integrity/code/assertion_audit.py) enforces one symmetric contract across `direction in {"outbound", "inbound"}` requiring:
- `claim_id`, `direction`, `claim_text`, `question`, `conclusion_class`,
- `scope` (`snapshot`, `covered_domain`, `excluded_domain`, `claimed_domain`),
- `sources_accessed` (carrying explicit `lineage_root`),
- `checks_executed` (cryptographically bound `make_execution_receipt` SHA-256 objects checked against `trusted_receipts`, scope, question, and status `"passed"`),
- `contradictory_evidence`, `untested_alternatives`, `warrant_status`, and `authority_effect` (`"none"` unless verified `mandate_binding` attaches to clean `supported` claims).

## Companion Coverage for Audited Archive Papers (002, 004–006)

The review §10 companion items are implemented in Papers `009` and `011` without altering the byte-audited snapshots ([002](002_institutions_that_can_know/README.md), [004](004_institutional_knowledge_and_witnessed_difference/README.md), [005/case_contract.md](005_cognitive_warfare_and_optimization/case_contract.md), [006](006_uncertainty_abstraction_and_observer_limits/README.md)). Papers `002`, `004`, and `005/case_contract.md` remain untouched. One later citation repair retargeted a single Presentational-row link in [Paper 006](006_uncertainty_abstraction_and_observer_limits/README.md) to the [Paper 012 ORPNI-001 source](012_witnessed_constraint_guided_repair/sources/observer_relative_presentation_nonidentifiability_2026-10-30.md). That README's LF-normalized SHA-256 is `795d02c34c481e1add7b018f4ca7ab3ed0c806aea3b6e4a22e2abe7563a7b8c4` and its git blob is `68c765243abebfec2dcc15f6914f11b35b268882`.

- **Paper 004 §§2–4 -> [Paper 009](009_compressed_assertions_and_epistemic_integrity/README.md):** Warranted assertion packets, scope preservation, and missing-scope/scope-loss rejection without altering [004_institutional_knowledge_and_witnessed_difference/README.md](004_institutional_knowledge_and_witnessed_difference/README.md).
- **`005/case_contract.md` -> [Paper 009](009_compressed_assertions_and_epistemic_integrity/README.md):** Symmetric outbound/inbound claim-packet fields and non-identifiability of deceptive intent vs. non-malicious faults from outputs alone, extending [005/case_contract.md](005_cognitive_warfare_and_optimization/case_contract.md) monotonically.
- **Paper 006 §§3 & 6 -> [Paper 009](009_compressed_assertions_and_epistemic_integrity/README.md):** Same-report/different-mechanism equivalence (encoding bug vs. deliberate misreport) and process-witness completion without touching [006_uncertainty_abstraction_and_observer_limits/README.md](006_uncertainty_abstraction_and_observer_limits/README.md).
- **Paper 002 §§6.2–6.5 -> [Paper 011](011_institutions_shared_warrant_and_suppression_of_correction/README.md):** Coordinated false agreement, asymmetric challenge burdens, and dissent retention formalized alongside sealed [002_institutions_that_can_know/README.md](002_institutions_that_can_know/README.md).

Paper 004's audited README still names the revised communication note by the basename `dating_message_optimization_8_levels.md`. That sentence stays in the snapshot. The note is [dating_message_optimization_8_levels.md](004_institutional_knowledge_and_witnessed_difference/dating_message_optimization_8_levels.md), beside the README, and its historical original remains [sources/dating_message_optimization_8_levels.original.md](004_institutional_knowledge_and_witnessed_difference/sources/dating_message_optimization_8_levels.original.md).

## Replay & Verification Entry Points

- Replay runner: [dag/derivations/papers_009_011/replay_papers_009_011.py](../../dag/derivations/papers_009_011/replay_papers_009_011.py)
- Adversarial test suite: [dag/derivations/papers_009_011/test_papers_009_011.py](../../dag/derivations/papers_009_011/test_papers_009_011.py)
- Repository verification gate: [code/rust/src/bin/verify_repository/main.rs](../../code/rust/src/bin/verify_repository/main.rs)

``````

### Repo File: `atlas/archive/100_cognitive_warfare/papers_013_014.md` (SHA-256: `731f3d4c76aca18bd4da9c2563179597905f63410765a59f16aefca21aa02c63`)
``````markdown
# Papers 013–014 and the 0.2 editions

These files sit beside Papers 009–012. They are not DAG source nodes. Draft 0.1 of Papers 009 and 011 is unchanged.

- [Paper 013: Same-Assertion Benchmark](013_same_assertion_benchmark/README.md). Same claim before and after a synthetic consensual encounter. Case A changes salience on a fixed admitted mask. Case B adds an observation the declared rule admits.
- [Paper 014: Evaluation and Authorization](014_evaluation_authority_separation/README.md). A report is not a finding, and a finding is not an authorization. Salience and confidence are not gates.
- [Paper 009 edition 0.2](009_compressed_assertions_and_epistemic_integrity/editions/0.2/README.md). Classifies a failed assertion from a hash-matched replay, an unauthenticated intent mark, and a process trace. Authority stays none.
- [Paper 011 edition 0.2](011_institutions_shared_warrant_and_suppression_of_correction/editions/0.2/README.md). A blocked correction by a listed writer is suppression. A dropped log is not recoverable later.

Replay: [replay_observer_context.py](../../dag/derivations/observer_context_2026_11_15/replay_observer_context.py).

``````

### Repo File: `atlas/archive/100_cognitive_warfare/120_institutions_shared_warrant_and_suppression_of_correction/README.md` (SHA-256: `4fca095ef992785b46790d9f9f8c5d33f7ad9622e59a255a22ddd49f9c0f88c8`)
``````markdown
# Paper 011: Institutions, Shared Warrant, and the Suppression of Correction

- **Status:** Active companion paper (draft 0.1, 2026-11-15)
- **Companion Scope:** Companion extension to **sealed** [Paper 002: Institutions That Can Know](../002_institutions_that_can_know/README.md) (§§6.2–6.5 Anomalon Councils & `AuthorityEffect: None`) and cross-check against [witnessed_decisions/institution_checker.py](../../../dag/derivations/publication_records/evidence/longitudinal-publication-source-20261101/witnessed_decisions/institution_checker.py) and [documentation/programme/institution.md](../../../documentation/programme/institution.md). Sealed Paper `002` itself remains untouched.
- **Companions:** [Paper 009](../009_compressed_assertions_and_epistemic_integrity/README.md) (symmetric assertion audit), [Paper 010](../010_situated_inquiry_coupling_feedback_and_retained_distinctions/README.md) (situated coupling & feedback), [Papers 009–011 index](../papers_009_011.md).
- **Edition 0.2:** [Suppression of correction](editions/0.2/README.md). The draft 0.1 statements on this page are unchanged.

---

## 1. Overview & Symmetry Across Institutional Forms (`A0`, `A1`, `A4`)

An institution—whether secular committee, peer-review board, canonical tradition, or religious hierarchy—acts structurally through shared memory, ancestry of testimony, aggregation stages, admission burdens, and dissent retention. Using identical structural operators, the same epistemic failure modes and repair mechanisms appear regardless of whether an institution carries a secular or religious label.

The Lean 4 module [InstitutionalCorrection.lean](lean/InstitutionalCorrection.lean) (`9` theorems, zero `sorry`, verified under Lean `v4.35.0`; axiom census archived in [institutional_correction_axioms.txt](receipts/institutional_correction_axioms.txt)) and Python test harness [institutional_correction_check.py](code/institutional_correction_check.py) (output archived in [institutional_correction_receipt.json](receipts/institutional_correction_receipt.json)) establish the following finite structural results:

| Mechanism | Lean Theorem in [InstitutionalCorrection.lean](lean/InstitutionalCorrection.lean) | Axiom Profile | Finite Witness in [institutional_correction_receipt.json](receipts/institutional_correction_receipt.json) |
| --- | --- | --- | --- |
| **Shared ancestry invariance** | `shared_ancestry_same_kernel`, `duplicated_witnesses_cannot_resolve_split_fiber` | `[propext]` | `cloned_ensemble`: `raw_voice_count = 5`, `effective_lineage_count = 1` (`['anc_A']`); vs. `independent_ensemble`: `3` voices, `3` roots (`['anc_0', 'anc_1', 'anc_2']`) |
| **Zero-disagreement false consensus** | `zero_internal_disagreement_with_all_wrong`, `external_probe_breaks_false_consensus` | `[propext]` | Both `secular_committee` and `canonical_tradition` (`4` raw members, `internal_disagreements = 0`) emit `final_wrong = true` (`false_consensus_undetected`) at `probe_budget = 0`, and flip to `final_wrong = false` (`false_consensus_broken_by_probe`) at `probe_budget = 1` or `2` |
| **Composed local soundness failing globally & joint recovery** | `local_stages_sound_yet_composed_fails_global`, `joint_refinement_recovers_global` | `[propext]` | `stage_a_locally_valid: true` (preserving `localTargetA` parity), `stage_b_locally_valid: true`, yet composed map collapses `0` and `2` to `"even"` (`global_collision_present: true`, pair `[0, 2]`), while coupling `high_bit_obs` yields `joint_refinement_recovers_global: true` |
| **Asymmetric review burdens & dissent retention** | `asymmetric_burden_blocks_matched_challenge`, `suppression_prevents_reopen`, `retained_dissent_enables_reopen` | `[propext]` / `[propext, Quot.sound]` | Across both `secular_board` and `ritual_or_religious_hierarchy`: `council_symmetric_retained` (`2` vs. `2`) admits challenges `[2, 3, 4, 5, 6]`; raising challenger burden to `5` blocks `[2, 3, 4]`, leaving `reopen_preserved = []` when dissent is discarded vs. preserving `[2, 3, 4, 5, 6]` when dissent is retained |

---

## 2. Reserve-Baseline Cross-Check & Council Continuity (`A1`, `A4`)

To verify continuity with the existing institutional executable spec (`CHECKER = "finite-institution/1"`, [institution_checker.py](../../../dag/derivations/publication_records/evidence/longitudinal-publication-source-20261101/witnessed_decisions/institution_checker.py), [institution.md](../../../documentation/programme/institution.md)):

- `institutional_correction_check.py` runs `witnessed_decisions.institution.audit()` on the shared institutional fixture and verifies identically: `checker_passed: true`, `counts: {"false": 20, "true": 101}` (`121` total compatible reserve states), `verdict: "underdetermined"`, and `authorization: "denied"`.
- In alignment with [Paper 002](../002_institutions_that_can_know/README.md) §§6.2–6.5 (`Anomalon Councils`, `AuthorityEffect: None`), council roles and internal ritual or secular consensus never elevate authority or close underdetermination on their own: breaking shared-ancestry consensus requires lineage deduplication plus external probing (`external_probe_breaks_false_consensus`), and preserving future self-correction under asymmetric review burdens requires retained dissent logs (`retained_dissent_enables_reopen`).
- This connects directly with the erratum note in [difference_and_experience_manifesto.md](../../../documentation/difference_and_experience_manifesto.md) §3B–C: consensus or internal translation commutation alone can remain wrong (`zero_internal_disagreement_with_all_wrong`) until bound to an external target check.

---

## 3. Claim Hygiene Summary

1. **What this supports:** Supports `9` formal Lean theorems and deterministic finite witnesses showing that cloned ancestry preserves kernel equivalence without increasing epistemic independence, zero internal disagreement can coexist with unanimous error across identically structured secular and traditional hierarchies until an external probe intervenes, locally valid composition stages can still introduce global collisions (remediated via joint refinement), and retaining dissent preserves later reopenability even when asymmetric challenger thresholds block immediate reversal.
2. **What it does not support:** Does not constitute a sociology, theology, or empirical study of historical institutions, religious organizations, or peer-review boards.
3. **Narrowest defensible claim:** In finite models of institutional testimony aggregation and challenge rules, shared lineage, unprobed internal agreement, multi-stage loss of global injectivity, and unrecorded dissent produce measurable structural failures of error correction independent of institutional label.
4. **Next test needed:** Evaluate multi-stage council workflows on historical repository PR/ADR review threads to test whether explicit lineage tagging and preserved minority objections predict later issue detection.

``````

### Repo File: `dag/derivations/cw_migration/der_10513_paper002_institutions.md` (SHA-256: `609e4d834bb100d72106af42ef9e6509c25f07bc86d0076a2bf0757712bea947`)
``````markdown
# Paper 002 institutions that can know

Side branch for the institutions archive, anchored to existing nodes. The checked statements live in `CognitiveWarfare.Paper002Institutions` with an empty import closure. The fixed-bit side bound stays at DER-209.

- DER-10513 records relative separation and a failed scan that is not a certificate.
- DER-10514 records Nat-pair consistency, the sum-versus-order collision, and profile splitting.
- DER-10515 records the empty joint chain, list intersection, and axis coverage.
- DER-10516 records the Nat mandate gate and the finite access cut.
- OWE-8006 keeps variance, capacity lists, and institutional hypotheses unformalized.
- OWE-8007 keeps deposit logs, census scripts, and package prose as host observations.
- OWE-8008 keeps the choice-bearing image decoder unported. The fixed-bit bound remains at DER-209.

No new axiom is declared. The Rust check is `code/rust/tests/cw_paper002.rs`.

``````

### Repo File: `dag/derivations/cw_migration/der_10525_papers009to014.md` (SHA-256: `eab72f9ff46af6fdda9113cdd8b42346db44d25730861c3d19061a140b77a1c3`)
``````markdown
# Papers 009-014 warrant, inquiry, correction, and evaluation drafts

Side branch for papers 009 through 014, anchored to existing nodes. The checked statements live in `CognitiveWarfare.Papers009to014` with an empty import closure. The fibre criterion stays at DER-117. The query budget stays at DER-152. The report-only acceptor floor stays at DER-153. The fixed-bit side bound stays at DER-209. The 3-window obstruction stays at DER-52. Accountability instances stay at DER-349 and OWE-121.

- DER-10525 records the split-fibre decoder obstruction, the empty-family outcome, the framing and context fixtures, and the residual records.
- DER-10526 records the process classes and the false authority bit.
- DER-10527 records the enacted-step split, the short budget, and the finite inquiry fixtures.
- DER-10528 records shared copies, the four-state joint readout, and the suppression class.
- DER-10529 records the mask table, the salience flag, and the three-edge control.
- DER-10530 records the reported, finding, and authorization gates.
- OWE-8015 keeps repair prose and the pedagogy note unformalized.
- OWE-8016 keeps host logs as observations.
- OWE-8017 keeps the all-step linear bound and the exhaustive searches unported.

No new axiom is declared. The Rust check is `code/rust/tests/cw_papers009.rs`.

``````

### Repo File: `dag/derivations/cw_migration/der_10556_guarded_query.md` (SHA-256: `f2a514bc76fff4c76263eeb9a230d181bcb23f9f499fac9035a66e4e445b78e4`)
``````markdown
# Guarded query and latency planning

Side branch for prefix-budget agreement, correction-window ticks, and planner, latency, and partition fixtures. The checked statements live in `CognitiveWarfare.GuardedQuery` with an empty import closure. The depth-2 query fixture stays at DER-152. The three-window obstruction stays at DER-52. Report-only acceptance stays at DER-153.

- DER-10556 records the prefix-budget agreement and the last admitted state.
- DER-10557 records the query gap and the correction-window ticks.
- DER-10558 records the planner receipt, the latency clip, and the partition fixtures.
- OWE-8029 keeps the process clock, named refusal enumerations, and the large searches unformalized.

No new axiom is declared. The Rust check is `code/rust/tests/cw_guarded_query.rs`.

``````

### Repo File: `dag/derivations/cw_migration/der_10559_report_fibers.md` (SHA-256: `6ed714520f71779c3e6b4270b3b78d02c0356ade53382ac5aa09e08025cfec44`)
``````markdown
# Report fibres, memory, and ranking

Side branch for checked-archive recall, shifted fibre midpoints, joint stops, memory tables, distinguishing words, and report ranking. The checked statements live in `CognitiveWarfare.ReportFibers` with an empty import closure. The unshifted width-31 midpoint stays at DER-219. Report-only acceptance stays at DER-153. The query budget stays at DER-152.

- DER-10559 records the checked-archive append and recall numerals.
- DER-10560 records the shifted fibre midpoint and the small fibre width.
- DER-10561 records the joint stop, the memory contract, and the distinguishing words.
- DER-10562 records the ranking, hold-sync, and grounded-order numerals.
- OWE-8030 keeps the large searches and the named error lists unformalized.

No new axiom is declared. The Rust check is `code/rust/tests/cw_report_fibers.rs`.
``````

### Repo File: `dag/derivations/12_reasoning/der_13000_claim_terms.md` (SHA-256: `3770360eb7735c1a201cd196c7bfa4503c8fc31455fd187284225eb22058d3f6`)
``````markdown
# DER-13000 · A claim is a node with terms and a receipt

Milestone 10.1 of [the ten milestone plan](../08_spine/milestones/top_ten_milestones.md).
Open remainder: OWE-11000 (the engine port).

## What is stated

An engine claim has the shape of a DAG node: an id, a bucket (`DERIVED`, `OWED`,
`IMAGINED`), the list `holds_on` of the terms it holds on, and, for a derived claim, a
receipt: the path of the Rust check that was run and the SHA-256 of that check's bytes.
The engine checks a claim by splicing it into `dag/derivation_dag.json` with the
`supplies_terms` links its terms require, and running the DAG validator
(`checks_g03::validate::validate_dag_data`) on the result. There is no second rule set.

| Piece | Where |
|---|---|
| `Terms`, `Receipt`, `Claim`, `fragment`, `splice`, `admit`, `local_terms_ok` | `code/rust/checks/checks_g03/src/claim_terms.rs` |
| Tests against the canonical DAG (12) | `code/rust/checks/checks_g03/tests/test_claim_terms.rs` |
| Lean statement of the terms rules and their locality (19 theorems) | `fm/lean/Reasoning/ClaimTerms.lean` |
| Statement mutations (7) | `code/rust/checks/checks_g09/tests/test_claim_terms_mutations.rs` |

## Lean

`nodeOk` is the terms part of the validator for one node. It asks for a non-empty
`holds_on`, a receipt on a derived node, every term resolved in the catalog, every
provider a node and, unless the node is imagined, an owed one, and the links that end at
the node to come from exactly its owed providers other than itself.

- `splice_ok_iff`: if the base passes and no new link ends at a base node, the spliced
  book passes exactly when every new claim passes. To admit a claim the engine checks
  the claim, not the whole DAG again.
- `splice_base_preserved`: under the same condition every base node still passes.
- `edge_into_base_breaks`: without that condition a passing base and a passing claim
  splice into a failing book.
- Fixtures by `decide`: one accepted claim; refusals for an unknown term, a missing link,
  an extra link, a derived claim with no receipt, a claim with no terms, an owed claim on
  an imagined provider and a provider that is not a node; an imagined claim on an
  imagined provider passes with no link and fails with one.

Axioms: the seven structural theorems use `propext` and `Quot.sound`; the twelve
fixtures use none.

## Rust

`admit` reads each receipt again before the validator runs: a missing check, a changed
check, or a digest moved from one check to another is refused. The tests run on the
canonical DAG: a derived claim adds one node, one edge and one `supplies_terms` link to
the validator's counts; a batch of a derived, an owed and an imagined claim is
admitted; the refusals above come back with the validator's own messages, together with a
Claim Hygiene word in a statement, a dangling node id, and the same claim counted twice.

`local_terms_check_agrees_with_the_validator` compares `local_terms_ok` (the Rust form of
`nodeOk`) with the full validator on eleven mutations; they agree, and three of the
eleven are admitted.

## What the differential test found

The first Lean model asked for a link from every provider. The validator asks only for
links from owed providers: an imagined provider supplies its term to an imagined node with
no link, and a link from it is refused. The test failed on that case, and the Lean
definition (`required`, through `isOwed`) and the Rust mirror were corrected to the
validator's rule. Mutation M02 restores the first model and does not compile.

## Not claimed

- That a claim's statement is true. The validator checks terms, receipts, hygiene and
  graph shape, not content.
- That `nodeOk` is the whole validator. Lean receipts, theorem coverage, reference
  coverage and acyclicity are checked only by the Rust validator on the spliced DAG.
- That the Omega Engine emits claims this way. The port into anomalon and the run on
  Woland output is OWE-11000.

## Commands

```text
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_claim_terms
lake build Reasoning
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module Reasoning.ClaimTerms --verify-receipt
OMEGA_TEST_LEAN_MUTATIONS=1 cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_claim_terms_mutations
```

``````

### Repo File: `dag/derivations/12_reasoning/der_13001_observation_identity.md` (SHA-256: `cb2cacce41da529736c38000dd3d8213dcb6d9f7714910558f72b899342c7cf1`)
``````markdown
# DER-13001 · Count the same observation once

Milestone 10.2 of [the ten milestone plan](../08_spine/milestones/top_ten_milestones.md).
Open remainder: OWE-11001 (statistical independence). Related: DER-10603 in draft PR #296
counts origins on a who-heard-whom graph; this node binds each report to its observation.

## What is stated

A report carries a tag (a name, digest or model session), a subject, a predicate, an
evidence span and a lineage: the relays, origin last. A report is bound when its span has
start below end and its lineage is not empty. Its observation is the origin. The witness
count for a subject and predicate is the number of distinct origins among the bound
reports about them.

The independence counted is **evidential**: distinct origins for one statement. It is not
logical independence (different statements, kept apart by the subject and predicate
binding) and not statistical independence, which needs a joint error model (OWE-11001).

| Piece | Where |
|---|---|
| Lean, 18 theorems, no imports | `fm/lean/ObservationIdentity.lean` |
| Rust kernel | `code/rust/src/spine/information/observation_identity.rs` |
| Rust tests (fixtures, 112,945 lists) | `code/rust/checks/checks_g03/tests/test_observation_identity.rs` |
| Statement mutations (7) | `code/rust/checks/checks_g09/tests/test_observation_identity_mutations.rs` |

## Lean

- `tag_invariant`: renaming tags does not change the count.
- `duplicate_invariant`: a report already present adds nothing.
- `relay_invariant`: relaying a report with a non-empty lineage keeps its origin and the count.
- `relay_unbound_counterexample`: a report with an empty lineage counts 0; relayed once it
  counts 1, with the relay as origin. Lineage binding has to be checked before relaying.
- `count_le_bound`: the count is at most the number of bound reports.
- Fixtures by `decide`: six tags from one origin count once (`six_names_one_witness`,
  `six_names_six_bound`); two origins count twice; another predicate, a missing span, an
  empty span and an empty lineage are not counted; two disjoint spans of one origin count once.

Axioms: `propext` and `Quot.sound` on the laws; none on the fixtures.

## Rust

`bind` gives the typed reason a report is not counted (`REPORT_NO_SPAN`,
`REPORT_EMPTY_SPAN`, `REPORT_NO_LINEAGE`), so an engine can refuse it in the open.
The exhaustive test runs every list of up to three reports from 48 shapes and checks the
count against an oracle written in the test, and the laws above on each list; 2,176 of the
lists meet a two-witness contract, the number the inclusion-exclusion count gives.

## Choices to review

- Two disjoint spans of the same origin count once. One record is one observer here, even
  when two passages are quoted.
- The lineage is taken as reported. Whether it is the lineage as it happened is not
  checked; a relay that drops its source makes itself an origin.

## Commands

```text
lake build Reasoning
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module Reasoning.ObservationIdentity --verify-receipt
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_observation_identity
OMEGA_TEST_LEAN_MUTATIONS=1 cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_observation_identity_mutations
```

``````

### Repo File: `dag/derivations/12_reasoning/der_13002_report_descent.md` (SHA-256: `4d8245611dbbab7602c25cc60e653053c5b712be4cf65882a2437f5b005c4bbe`)
``````markdown
# DER-13002, DER-13003 · Report descent, its memory cost, and additive transport

Milestone 10.3 of [the ten milestone plan](../08_spine/milestones/top_ten_milestones.md).
Open remainders: OWE-11002 (the check as an engine gate) and OWE-11003 (reading a tally
as elapsed time). Test civ companion: [DER-10604](../test_civ/der_10604_identity_across_presentations.md).

## The question

Three occurrences P1, P2, P3. The separation report of P3 equals that of P1: the ships are
back together. At the reunion the comparison of the people differs: the astronaut reports
forty years, she screams. "The arrangement has returned, so we are back where we were" is
an inference that carries a readout across equal reports. It has force only if the readout
descends through what was kept.

## What is stated

| Piece | Where |
|---|---|
| Lean, 16 theorems, no imports | `fm/lean/ReportDescent.lean` |
| Lean, 16 theorems, no imports | `fm/lean/WalkHolonomy.lean` |
| Rust kernel (descent check, memory, exactness; checked `i128`, carrier and shape refusals) | `code/rust/src/spine/information/report_descent.rs` |
| Rust tests (fixtures, 7,381 tables, source census) | `code/rust/checks/checks_g03/tests/test_report_descent.rs` |

**Descent (DER-13002).** For `q : Fin n → K` and `a : Fin n → Int`,
`a = ā ∘ q` for some `ā` iff `q x = q y → a x = a y` (`descends_iff_fibre_constant`). On a
finite carrier the factor is found by search, so no section is supplied as a term (compare
DER-12200, where it is). On the reunion report the separations descend and the comparison
of the people does not.

**Memory.** An actor keeping `m : Fin n → Fin k` beside the report answers exactly when the
readout descends through `(q, m)` (`answers_iff_joint_descent`). Inside one fibre `j`
different readouts need `j ≤ k` states (`fibre_memory_bound`, pigeonhole). Readouts in
`[-B, B]` need at most `2B + 1` states per report, so `N (2B + 1)` joint states
(`bounded_memory_suffices`); with walks of length `L` over links with `|w| ≤ M`,
`B = L M` (`tally_length_bound`). No `k`-state memory answers `k + 1` repeats of a loop
with nonzero drift (`unbounded_repeat`). For an institution: what it must record to answer
a question without surprise is set by the joint image of report and readout.

**Transport (DER-13003).** On a finite graph with one common integer tally, exact
(`w = dφ`) iff every closed walk tallies zero iff equal tallies on walks with common ends
(`exact_iff_closed_zero`, `closed_zero_iff_path_indep`; the converse direction uses a root
that reaches every place). Transport `z ↦ z + W(γ)` composes and a formal reverse undoes it;
a formal reverse subtracts a record and is not a return journey.

## Corrections the source made, kept as theorems

- Exactness on the chain P1 → P2 → P3 does not forbid a discrepancy at a repeated report:
  the potential `0, 1, 2` is exact and differs at P1 and P3 (`chain_exact_not_descending`).
  What is missing is that the potential descend through the report.
- Exactness of each participant's tally separately does not forbid unequal reunion tallies
  (40 and 1 on one link compare to 39, `separate_exact_unequal`). One common tally is needed.
- With a direct aggregated passage P1 → P3 of tally 40 beside the chain, the scream witness
  is `40 − 2 = 38` and the tally is not exact (`reunion_scream`, `reunion_not_exact`).

## Not claimed

That a tally counts years; the sign of a twin comparison from signal counts alone (min, mean
and max rules disagree, a product rule is a chosen term); any gravitational rate law; that
losing a distinction is contextuality. These are OWE-11003. Source: GPT-6 Astra Pro,
"finite reunion" (2026-11-18), unverified, Lean statements only; everything here is
re-derived.

``````

### Repo File: `dag/derivations/12_reasoning/der_13004_report_closure.md` (SHA-256: `3ffb135edebd202578fa01649d6af4f9821a87c332b88db626ecdca27ac24caa`)
``````markdown
# DER-13004 · Holonomy does not force a point of view

Milestone 10.3, continuing [DER-13002 and DER-13003](der_13002_report_descent.md).
Open remainder: OWE-11004 (any phenomenal reading). This is a recorded negative.

## The refused inference

"The arrangement returned and the relative tally did not, so the unmatched count lives on
an inner side no report can carry: to know it, be him." **Not a theorem.** It fails at the
step from "this report omits a distinction" to "every report must omit it".

| Piece | Where |
|---|---|
| Lean, 12 theorems, imports `Reasoning.WalkHolonomy` | `fm/lean/Math/Reasoning/ReportClosure.lean` |
| Rust kernel (closure check, refinement, shape refusals) | `code/rust/src/spine/information/report_closure.rs` |
| Rust tests (fixtures, unequal-table refusals, 160,434 cases, sharpness to n = 7) | `code/rust/checks/checks_g03/tests/test_report_closure.rs` |

## What replaces it

- `closure_iff`: a readout is recoverable from jointly used reports iff no two records that
  every report identifies differ in it. `residue_iff`: failure is exactly such a pair, a
  residue **relative to the declared family**, not one that survives every enlargement.
- Refinement: starting from report `q`, each added report splits a block, so at most
  `n − |q(X)|` are needed (checked exhaustively in Rust). `indicator_sharp` records that
  dropping any one indicator leaves a residue; the Rust check shows all `n − 1` can be
  needed. `combined_reports`: two insufficient reports, jointly enough.
- `copy_protocol`: the arrangement returns, the relative count changes by 1 (tallies 2
  and 1), and each self-tally is a function of itself. `faithful_report`. The Rust replay
  also checks closure through the copy sent across.
- `relative_offset`: difference-only comparisons fix tallies up to one constant per reached
  component. `counter_lift`: a full state that carries its counter has zero closed tallies;
  the loop lives in the coarse report, not in the full state.
- `tagged_catalogue`: the neutral catalogue is the sigma type of participant-tagged
  passages; indexing by participant succeeds where erasing the index fails.
- `ambiguity_flag_descends`: "this report is ambiguous" is itself a function of the report.
- `fresh_predicate_free`: terms silent about a fresh predicate admit its empty and full
  expansion; they settle nothing about it.

## Verdict and what stays owed

Source: an external write-up, "finite mind" (2026-11-18), verdict C, re-derived. Passage
bookkeeping removes the need for an extra container where the unmatched count happened. It
leaves phenomenal experience untouched and does not derive the dynamics producing the count.
Any reading of a tally, flag or predicate as experience is OWE-11004.

``````

### Repo File: `dag/derivations/12_reasoning/der_13010_nonlying_engine_and_m8_m9.md` (SHA-256: `ef70eabd93291702877388473d911e4eaaad6ecdf669a8e03bb25d355ea58b20`)
``````markdown
# Report-Fibre Invariance, `Phi_1` Dichotomy Fixtures, and the Non-Lying Reasoning Gate (`DER-12802`, `DER-12910`, `DER-13010`..`DER-13013`)

## Source and Scope

- Lean modules and receipts:
  - `fm/lean/Math/BlackHoles/FibreSizeInvariance.lean` (`dag/derivations/12_black_holes/lean_receipts/fibre_size_invariance_verification.json`)
  - `lean4/Computation/PhiOneDichotomyFixtures.lean` (`dag/derivations/07_computation/lean_receipts/computation_phi_one_dichotomy_fixtures_verification.json`)
  - `fm/lean/SummarySufficiency.lean` (`dag/derivations/12_reasoning/lean_receipts/reasoning_summary_sufficiency_verification.json`)
  - `fm/lean/Math/Reasoning/ContextualInconsistency.lean` (`dag/derivations/12_reasoning/lean_receipts/reasoning_contextual_inconsistency_verification.json`)
  - `fm/lean/Reasoning/JointErrorLineage.lean` (`dag/derivations/12_reasoning/lean_receipts/reasoning_joint_error_lineage_verification.json`)
- Rust kernels and checks in `omega_codex`:
  - `code/rust/src/spine/information/{fibre_size_invariance,phi_one_dichotomy_fixtures,summary_sufficiency,contextual_inconsistency,joint_error_lineage,omega_solvers_terms_gate_bench}.rs`
  - `code/rust/checks/checks_g07/tests/{test_black_holes_and_phi1_m8_m9,test_reasoning_m10_gates}.rs`
- Engine solver port (`OWE-11000`, `OWE-11002`):
  - `anomalon/omega_engine/crates_rs/omega_solvers/src/cert_claim_terms_gate.rs` and `tests/omega_solvers/claim_terms_gate_conformance.rs`.

## Results Checked on Terms

1. **`DER-12802` (`OWE-10800`, Milestone 8 — Report-fibre cardinality invariance)**:
   - Under any reversible hidden-state bijection `pi` and visible-report bijection `tau`, report-fibre sizes, collision-pair counts, maximum fibre multiplicity, and zero-loss injectivity are invariant (`conjugated_fibre_size_eq`, `conjugated_collision_pairs_eq`), whereas a non-reversible merge inflates collision pairs (`merge_inflates_collisions`: `4 -> 28` on 8 hidden states).
2. **`DER-12910` (Milestone 9 — `Phi_1` dichotomy fixtures and certificate-check vs search gap)**:
   - Establishes zero-gap primal/dual `L_1` coboundary verification in `O(|pairs|)` exact rational operations (`zero_gap_certifies_optimal`), verifies total unimodularity and integer-potential attainment on graphic `K_4` fixtures, and exhibits a folded `det = 2` basis `[2, 0]` whose rational optimum `1` (`phi = 1/2`) strictly beats every integer multiplier (`>= 2`). Leaves general `OWE-58` and `OWE-51` (`P` vs `NP`) open.
3. **`DER-13010` (Milestone 10.3 — Summary sufficiency and refusal)**:
   - Shows `sigma` preserves answers for `q` iff `q` is constant on every `sigma`-fibre (`answerPreserving_iff_sufficient`), refuting any summary-only evaluator on a fibre collision (`collision_refutes_any_decoder`).
4. **`DER-13011` (Milestone 10.4 — Local consistency vs global inconsistency)**:
   - Formalizes finite claim books where every context and every pair of contexts is satisfiable yet the global intersection is empty (`threeXorBook_locally_and_pairwise_consistent_not_global`), requiring explicit obstruction refusal rather than silent overwrite.
5. **`DER-13012` + `DER-13013` (`OWE-11001`, `OWE-11000`, `OWE-11002` — Statistical error covariance, custody lineage, and Omega Engine solver gate)**:
   - Establishes exact error covariance `s (1 - s) (1 - a) (1 - b) > 0` under a shared upstream failure rate `s` (`sharedUpstream_covariance`, `sharedUpstream_not_independent`), catches source-dropping relays via an append-only `CustodyEvent` log (`source_dropping_relay_caught`), and ports the zero-float multi-gate verifier into `omega_solvers::cert_claim_terms_gate` (keeping live Woland bout runs scoped in `OWE-11000`).

## Claim Hygiene Summary

1. **What it supports**: Discharge of `OWE-10800` and `OWE-11001`, zero-float solver gate port toward `OWE-11000` and `OWE-11002`, completion of slices 10.3 and 10.4, and finite `Phi_1` basis fixtures toward `OWE-58`.
2. **What it does not support**: Resolution of `P` vs `NP` (`OWE-51`), full classification of all `Phi_1` bases (`OWE-58`), or empirical claims about external neural models.
3. **Narrowest defensible claim**: All five Lean modules check in Lean 4.33 core within `{propext, Quot.sound}`, and all Rust tests in `omega_codex` and `omega_solvers` pass with zero floating point.
4. **Next test needed**: Benchmark `cert_claim_terms_gate` across multi-stage `omega_solvers` LP/cohomology pipelines under adversarial corrupted-receipt suites.

``````

### Repo File: `fm/lean/Math/CognitiveWarfare/Source/InstitutionsCore.lean` (SHA-256: `5246eef3b326606f220c9eb105496bb5650f68014db38ce33d11720f662b83cf`)
``````lean
/- Institutions That Can Know, version 0.1.0.
Recovery is relative to declared functions on a source domain. These proofs do
not assert truth of records, operational authorization, or empirical efficacy. -/
namespace InstitutionalReasoning

universe u v w t

/-- The image of `C`, presented as the source modulo equal summaries. This is
in bijection with the set of attained values, and a decoder on it is built by
`Quot.lift` rather than by picking a preimage. -/
def Image {X : Type u} {Y : Type v} (C : X → Y) :=
  Quot (fun x x' : X => C x = C x')

def compress {X : Type u} {Y : Type v} (C : X → Y) (x : X) : Image C :=
  Quot.mk _ x

def FiberConstant {X : Type u} {Y : Type v} {Z : Type w}
    (C : X → Y) (q : X → Z) : Prop :=
  ∀ x x', C x = C x' → q x = q x'

def Recoverable {X : Type u} {Y : Type v} {Z : Type w}
    (C : X → Y) (q : X → Z) : Prop :=
  ∃ d : Image C → Z, ∀ x, d (compress C x) = q x

/-- Proposition 1 requires the admitted relation to preserve the invariant. -/
theorem relative_non_identification {P : Type u} {V : Type v}
    (admitted : P → P → Prop) (J : P → V)
    (preserves : ∀ a b, admitted a b → J a = J b)
    (a b : P) (separates : J a ≠ J b) : ¬ admitted a b := by
  intro h
  exact separates (preserves a b h)

/-- Proposition 2, on the actual image, without a nonempty codomain premise. -/
theorem recoverable_iff_fiber_constant {X : Type u} {Y : Type v} {Z : Type w}
    (C : X → Y) (q : X → Z) : Recoverable C q ↔ FiberConstant C q := by
  constructor
  · rintro ⟨d, hd⟩ x x' h
    have he : compress C x = compress C x' := Quot.sound h
    exact (hd x).symm.trans ((congrArg d he).trans (hd x'))
  · intro h
    exact ⟨Quot.lift q h, fun _ => rfl⟩

theorem profile_fiber_constant_iff {X : Type u} {Y : Type v} {Z : Type w}
    {I : Type t} (C : X → Y) (q : I → X → Z) :
    FiberConstant C (fun x i => q i x) ↔ ∀ i, FiberConstant C (q i) := by
  constructor
  · intro h i x x' hc
    exact congrFun (h x x' hc) i
  · intro h x x' hc
    funext i
    exact h i x x' hc

theorem profile_recoverable_iff {X : Type u} {Y : Type v} {Z : Type w}
    {I : Type t} (C : X → Y) (q : I → X → Z) :
    Recoverable C (fun x i => q i x) ↔ ∀ i, FiberConstant C (q i) := by
  exact (recoverable_iff_fiber_constant C _).trans (profile_fiber_constant_iff C q)

/-- A side record refines exactly the fibers which its values distinguish. -/
theorem side_recovery_iff {X : Type u} {Y : Type v} {Z : Type w} {S : Type t}
    (C : X → Y) (side : X → S) (q : X → Z) :
    Recoverable (fun x => (C x, side x)) q ↔
      ∀ x x', C x = C x' → side x = side x' → q x = q x' := by
  rw [recoverable_iff_fiber_constant]
  constructor
  · intro h x x' hc hs
    exact h x x' (Prod.ext hc hs)
  · intro h x x' he
    exact h x x' (congrArg Prod.fst he) (congrArg Prod.snd he)

/-- The separation step of Proposition 3; not the general cardinality bound. -/
theorem distinct_answers_require_distinct_side_codes
    {X : Type u} {Y : Type v} {Z : Type w} {S : Type t}
    (C : X → Y) (side : X → S) (q : X → Z)
    (recovers : Recoverable (fun x => (C x, side x)) q)
    (x x' : X) (same_summary : C x = C x') (different_answer : q x ≠ q x') :
    side x ≠ side x' := by
  intro same_side
  exact different_answer ((side_recovery_iff C side q).mp recovers x x' same_summary same_side)

theorem joint_constraint_obstruction {A : Type u} (a b c : A)
    (hab : a = b) (hbc : b = c) (hca : c ≠ a) : False := by
  exact hca (hab.trans hbc).symm

/-- Intersection membership gives each constraint, not execution authority. -/
theorem joint_action_respects_each_constraint {I : Type u} {A : Type v}
    (acceptable : I → A → Prop) (a : A) (joint : ∀ i, acceptable i a)
    (i : I) : acceptable i a := by
  exact joint i

end InstitutionalReasoning

``````

### Repo File: `fm/lean/CognitiveWarfare/Source/Institution.lean` (SHA-256: `a69a8eb9caa12a5426d9c1c824d352c1d2c5f663d166cb1bd9796c31fe45f291`)
``````lean
import Std.Tactic

namespace Institution
def Domain (a b : Int) : Prop := 0 ≤ a ∧ a ≤ 120 ∧ b = 100 - a
def Target (a b : Int) : Bool := decide (0 ≤ a ∧ 0 ≤ b)

theorem witness_states : Domain 80 20 ∧ Domain 120 (-20) := by unfold Domain; decide
theorem ambiguity : (80 : Int) + 20 = 120 + (-20) ∧ Target 80 20 ≠ Target 120 (-20) := by decide
theorem total_threshold (a b : Int) (h : Domain a b) : 100 ≤ a+b := by
  simp only [Domain] at h
  omega
theorem no_total_readout : ¬ ∃ d : Int → Bool, ∀ a b, Domain a b → d (a+b) = Target a b := by
  rintro ⟨d, h⟩
  have h1 := h 80 20 witness_states.1
  have h2 := h 120 (-20) witness_states.2
  change d 100 = true at h1
  change d 100 = false at h2
  rw [h1] at h2
  cases h2
theorem bit_suffices (a b : Int) (h : Domain a b) : Target a b = decide (0 ≤ b) := by
  simp [Target, h.1]

-- Protocol property, not a theorem of universal institutional completeness.
structure Admission where
  evaluated : Bool
  mandate : Bool
def authorized (s : Admission) : Bool := s.evaluated && s.mandate
def transmit (_s : Admission) : Admission := ⟨false, false⟩
def revise (s : Admission) : Admission := ⟨false, s.mandate⟩
theorem transmission_no_promotion (s : Admission) : authorized (transmit s) = false := by rfl
theorem revision_no_promotion (s : Admission) : authorized (revise s) = false := by rfl
theorem authorization_requires_both (s : Admission) : authorized s = true → s.evaluated = true ∧ s.mandate = true := by
  simp [authorized]

-- Compile these exact types as well as audit each named declaration's axioms.
example : Domain 80 20 ∧ Domain 120 (-20) := witness_states
example : ¬ ∃ d : Int → Bool, ∀ a b, Domain a b → d (a+b) = Target a b := no_total_readout
#print axioms witness_states
#print axioms ambiguity
#print axioms total_threshold
#print axioms no_total_readout
#print axioms bit_suffices
#print axioms transmission_no_promotion
#print axioms revision_no_promotion
#print axioms authorization_requires_both
end Institution

``````

### Repo File: `fm/lean/Math/CognitiveWarfare/Source/AdaptiveQueries.lean` (SHA-256: `5305b64509047321bb8830e3dc954e67c4dd3e5bda229b29cfe5f8691fd1b930`)
``````lean
/-! Bounded binary query feasibility and the four-world separation. -/

namespace AdaptiveQueries

inductive Plan (Q V : Type) where
  | answer (value : V)
  | ask (query : Q) (no yes : Plan Q V)

def Plan.depth {Q V : Type} : Plan Q V → Nat
  | .answer _ => 0
  | .ask _ no yes => 1 + max no.depth yes.depth

def Plan.eval {S Q V : Type} (observe : Q → S → Bool) (s : S) : Plan Q V → V
  | .answer value => value
  | .ask q no yes => if observe q s then yes.eval observe s else no.eval observe s

def Feasible {S Q V : Type} (observe : Q → S → Bool) (fits : S → V → Prop) :
    Nat → (S → Prop) → Prop
  | 0, states => ∃ v, ∀ s, states s → fits s v
  | n + 1, states =>
    (∃ v, ∀ s, states s → fits s v) ∨
      ∃ q, Feasible observe fits n (fun s => states s ∧ observe q s = false) ∧
           Feasible observe fits n (fun s => states s ∧ observe q s = true)

theorem feasible_iff_plan {S Q V : Type} (observe : Q → S → Bool) (fits : S → V → Prop)
    (n : Nat) (states : S → Prop) :
    Feasible observe fits n states ↔
      ∃ p : Plan Q V, p.depth ≤ n ∧ ∀ s, states s → fits s (p.eval observe s) := by
  induction n generalizing states with
  | zero =>
    constructor
    · intro ⟨value, valid⟩
      exact ⟨.answer value, Nat.le_refl 0, valid⟩
    · intro ⟨p, depth, valid⟩
      cases p with
      | answer value => exact ⟨value, valid⟩
      | ask q no yes =>
        change 1 + max no.depth yes.depth ≤ 0 at depth
        rw [Nat.add_comm] at depth
        exact absurd depth (Nat.not_succ_le_zero _)
  | succ n ih =>
    constructor
    · intro possible
      rcases possible with ⟨value, valid⟩ | ⟨q, left, right⟩
      · exact ⟨.answer value, Nat.zero_le _, valid⟩
      · obtain ⟨no, noDepth, validNo⟩ := (ih _).mp left
        obtain ⟨yes, yesDepth, validYes⟩ := (ih _).mp right
        refine ⟨.ask q no yes, ?_, ?_⟩
        · change 1 + max no.depth yes.depth ≤ n + 1
          have bound : max no.depth yes.depth ≤ n := Nat.max_le_of_le_of_le noDepth yesDepth
          rw [Nat.add_comm]
          exact Nat.succ_le_succ bound
        · intro s present
          cases h : observe q s
          · simpa [Plan.eval, h] using validNo s ⟨present, h⟩
          · simpa [Plan.eval, h] using validYes s ⟨present, h⟩
    · intro ⟨p, bound, valid⟩
      cases p with
      | answer value => exact Or.inl ⟨value, valid⟩
      | ask q no yes =>
        change 1 + max no.depth yes.depth ≤ n + 1 at bound
        have maxBound : max no.depth yes.depth ≤ n := by
          rw [Nat.add_comm] at bound
          exact Nat.le_of_succ_le_succ bound
        refine Or.inr ⟨q, (ih _).mpr ⟨no, ?_, ?_⟩, (ih _).mpr ⟨yes, ?_, ?_⟩⟩
        · exact Nat.le_trans (Nat.le_max_left _ _) maxBound
        · intro s ⟨present, h⟩
          simpa [Plan.eval, h] using valid s present
        · exact Nat.le_trans (Nat.le_max_right _ _) maxBound
        · intro s ⟨present, h⟩
          simpa [Plan.eval, h] using valid s present

private abbrev World := Bool × Bool

private inductive Query where
  | group | low | high

private def observe : Query → World → Bool
  | .group, s => s.1
  | .low, s => !s.1 && s.2
  | .high, s => s.1 && s.2

private def examplePlan : Plan Query World :=
  .ask .group
    (.ask .low (.answer (false, false)) (.answer (false, true)))
    (.ask .high (.answer (true, false)) (.answer (true, true)))

theorem example_depth_two :
    examplePlan.depth = 2 ∧ ∀ s, examplePlan.eval observe s = s := by
  refine ⟨rfl, ?_⟩
  intro ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem example_no_depth_one (p : Plan Query World) (depth : p.depth ≤ 1) :
    ¬ ∀ s, p.eval observe s = s := by
  intro exactReads
  cases p with
  | answer value =>
    have equal := (exactReads (false, false)).symm.trans (exactReads (false, true))
    cases equal
  | ask q no yes =>
    cases no <;> cases yes
    all_goals try (simp [Plan.depth] at depth; omega)
    cases q
    · have equal := (exactReads (false, false)).symm.trans (exactReads (false, true))
      cases equal
    · have equal := (exactReads (true, false)).symm.trans (exactReads (true, true))
      cases equal
    · have equal := (exactReads (false, false)).symm.trans (exactReads (false, true))
      cases equal

theorem example_fixed_panel_requires_every_query (selected : Query → Prop)
    [DecidablePred selected]
    (identifies : ∀ s t, (∀ q, selected q → observe q s = observe q t) → s = t) :
    ∀ q, selected q := by
  intro q
  apply Decidable.byContradiction
  intro omitted
  cases q
  · have equal := identifies (false, false) (true, false) (by
      intro q present
      cases q
      · exact False.elim (omitted present)
      · rfl
      · rfl)
    cases equal
  · have equal := identifies (false, false) (false, true) (by
      intro q present
      cases q
      · rfl
      · exact False.elim (omitted present)
      · rfl)
    cases equal
  · have equal := identifies (true, false) (true, true) (by
      intro q present
      cases q
      · rfl
      · rfl
      · exact False.elim (omitted present))
    cases equal

theorem example_full_panel_identifies (s t : World)
    (same : ∀ q, observe q s = observe q t) : s = t := by
  have group := same .group
  change s.1 = t.1 at group
  apply Prod.ext group
  cases h : s.1
  · have ht : t.1 = false := group.symm.trans h
    simpa [observe, h, ht] using same .low
  · have ht : t.1 = true := group.symm.trans h
    simpa [observe, h, ht] using same .high

def Plan.elapsed {Q V : Type} (duration : Q → Nat) : Plan Q V → Nat
  | .answer _ => 0
  | .ask q no yes => duration q + max (no.elapsed duration) (yes.elapsed duration)

def Plan.permitted {Q V : Type} (allowed : Q → Prop) : Plan Q V → Prop
  | .answer _ => True
  | .ask q no yes => allowed q ∧ no.permitted allowed ∧ yes.permitted allowed

def TimedFeasible {S Q V : Type} (observe : Q → S → Bool) (fits : S → V → Prop)
    (duration : Q → Nat) (allowed : Q → Prop) (budget : Nat) (states : S → Prop) : Prop :=
  ∃ p : Plan Q V, p.permitted allowed ∧ p.elapsed duration ≤ budget ∧
    ∀ s, states s → fits s (p.eval observe s)

theorem timed_feasible_split {S Q V : Type} (observe : Q → S → Bool) (fits : S → V → Prop)
    (duration : Q → Nat) (allowed : Q → Prop) (budget : Nat) (states : S → Prop) :
    TimedFeasible observe fits duration allowed budget states ↔
      (∃ v, ∀ s, states s → fits s v) ∨
      ∃ q, allowed q ∧ duration q ≤ budget ∧
        TimedFeasible observe fits duration allowed (budget - duration q)
          (fun s => states s ∧ observe q s = false) ∧
        TimedFeasible observe fits duration allowed (budget - duration q)
          (fun s => states s ∧ observe q s = true) := by
  constructor
  · rintro ⟨p, permitted, time, valid⟩
    cases p with
    | answer v => exact Or.inl ⟨v, valid⟩
    | ask q no yes =>
      obtain ⟨ok, noOk, yesOk⟩ := permitted
      change duration q + max (no.elapsed duration) (yes.elapsed duration) ≤ budget at time
      have noTime := Nat.le_max_left (no.elapsed duration) (yes.elapsed duration)
      have yesTime := Nat.le_max_right (no.elapsed duration) (yes.elapsed duration)
      refine Or.inr ⟨q, ok, by omega, ⟨no, noOk, by omega, ?_⟩, ⟨yes, yesOk, by omega, ?_⟩⟩
      · intro s h
        simpa [Plan.eval, h.2] using valid s h.1
      · intro s h
        simpa [Plan.eval, h.2] using valid s h.1
  · rintro (⟨v, valid⟩ | ⟨q, ok, cost, ⟨no, noOk, noTime, noValid⟩, ⟨yes, yesOk, yesTime, yesValid⟩⟩)
    · exact ⟨.answer v, trivial, Nat.zero_le budget, valid⟩
    · refine ⟨.ask q no yes, ⟨ok, noOk, yesOk⟩, ?_, ?_⟩
      · have both := Nat.max_le_of_le_of_le noTime yesTime
        change duration q + max (no.elapsed duration) (yes.elapsed duration) ≤ budget
        omega
      · intro s hs
        cases h : observe q s
        · simpa [Plan.eval, h] using noValid s ⟨hs, h⟩
        · simpa [Plan.eval, h] using yesValid s ⟨hs, h⟩

def Plan.branchElapsed {S Q V : Type} (observe : Q → S → Bool) (duration : Q → Nat)
    (s : S) : Plan Q V → Nat
  | .answer _ => 0
  | .ask q no yes => duration q +
      if observe q s then yes.branchElapsed observe duration s else no.branchElapsed observe duration s

theorem branch_elapsed_le {S Q V : Type} (observe : Q → S → Bool) (duration : Q → Nat)
    (s : S) (p : Plan Q V) : p.branchElapsed observe duration s ≤ p.elapsed duration := by
  induction p with
  | answer _ => exact Nat.le_refl 0
  | ask q no yes noIH yesIH =>
    cases h : observe q s
    · simpa [Plan.elapsed, Plan.branchElapsed, h] using Nat.add_le_add_left
        (Nat.le_trans noIH (Nat.le_max_left (no.elapsed duration) (yes.elapsed duration))) (duration q)
    · simpa [Plan.elapsed, Plan.branchElapsed, h] using Nat.add_le_add_left
        (Nat.le_trans yesIH (Nat.le_max_right (no.elapsed duration) (yes.elapsed duration))) (duration q)

theorem constant_query_can_be_skipped {S Q V : Type} (observe : Q → S → Bool)
    (fits : S → V → Prop) (duration : Q → Nat) (states : S → Prop)
    (q : Q) (no yes : Plan Q V) (answer : Bool) (constant : ∀ s, states s → observe q s = answer)
    (valid : ∀ s, states s → fits s ((Plan.ask q no yes).eval observe s)) :
    let child := if answer then yes else no
    child.elapsed duration ≤ (Plan.ask q no yes).elapsed duration ∧
      ∀ s, states s → fits s (child.eval observe s) := by
  cases answer <;> dsimp
  · refine ⟨?_, fun s hs => ?_⟩
    · have h := Nat.le_max_left (no.elapsed duration) (yes.elapsed duration)
      simp only [Plan.elapsed]
      omega
    · simpa [Plan.eval, constant s hs] using valid s hs
  · refine ⟨?_, fun s hs => ?_⟩
    · have h := Nat.le_max_right (no.elapsed duration) (yes.elapsed duration)
      simp only [Plan.elapsed]
      omega
    · simpa [Plan.eval, constant s hs] using valid s hs

/-- The open margin is equivalent to a closed integral deadline. -/
theorem strict_margin_deadline (initial growth margin tick : Nat)
    (room : initial < margin) (positive : 0 < growth) :
    initial + growth * tick < margin ↔ tick ≤ (margin - initial - 1) / growth := by
  rw [Nat.le_div_iff_mul_le positive, Nat.mul_comm]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem correction_margin_at_earlier_tick (initial growth margin tick deadline : Nat)
    (safe : initial + growth * deadline < margin) (early : tick ≤ deadline) :
    initial + growth * tick < margin := by
  have cost := Nat.mul_le_mul_left growth early
  omega

theorem certified_plan_preserves_margin {S Q V : Type} (observe : Q → S → Bool)
    (duration : Q → Nat) (s : S) (p : Plan Q V) (initial growth margin deadline : Nat)
    (safe : initial + growth * deadline < margin) (timely : p.elapsed duration ≤ deadline) :
    initial + growth * p.branchElapsed observe duration s < margin :=
  correction_margin_at_earlier_tick initial growth margin _ deadline safe
    (Nat.le_trans (branch_elapsed_le observe duration s p) timely)

#print axioms feasible_iff_plan
#print axioms example_depth_two
#print axioms example_no_depth_one
#print axioms example_fixed_panel_requires_every_query
#print axioms example_full_panel_identifies
#print axioms timed_feasible_split
#print axioms branch_elapsed_le
#print axioms constant_query_can_be_skipped
#print axioms strict_margin_deadline
#print axioms correction_margin_at_earlier_tick
#print axioms certified_plan_preserves_margin

theorem permitted_plan_equal_on_indistinguishable {S Q V : Type}
    (observe : Q → S → Bool) (allowed : Q → Prop) (x y : S) (p : Plan Q V)
    (permitted : p.permitted allowed)
    (same : ∀ q, allowed q → observe q x = observe q y) :
    p.eval observe x = p.eval observe y := by
  induction p with
  | answer _ => rfl
  | ask q no yes noIH yesIH =>
    obtain ⟨ok, noOk, yesOk⟩ := permitted
    have agree := same q ok
    cases h : observe q y
    · simpa [Plan.eval, agree, h] using noIH noOk
    · simpa [Plan.eval, agree, h] using yesIH yesOk

theorem query_pair_obstructs_all_budgets {S Q : Type}
    (observe : Q → S → Bool) (allowed : Q → Prop) (duration : Q → Nat)
    (value : S → Int) (tolerance : Int) (states : S → Prop) (x y : S)
    (hasX : states x) (hasY : states y)
    (same : ∀ q, allowed q → observe q x = observe q y)
    (gap : tolerance < value y - value x) (budget : Nat) :
    ¬ TimedFeasible observe
      (fun s (v : Int) => -tolerance ≤ 2 * value s - v ∧ 2 * value s - v ≤ tolerance)
      duration allowed budget states := by
  rintro ⟨p, permitted, _, valid⟩
  have eq := permitted_plan_equal_on_indistinguishable observe allowed x y p permitted same
  have a := (valid x hasX).1
  have b := (valid y hasY).2
  omega

theorem query_fiber_midpoint (low high value tolerance : Int)
    (lower : low ≤ value) (upper : value ≤ high) (width : high - low ≤ tolerance) :
    -tolerance ≤ 2 * value - (low + high) ∧ 2 * value - (low + high) ≤ tolerance :=
  ⟨by omega, by omega⟩

def panelPlan {Q V : Type} : List Q → (List Bool → V) → Plan Q V
  | [], leaf => .answer (leaf [])
  | q :: tail, leaf => .ask q (panelPlan tail (fun bits => leaf (false :: bits)))
                              (panelPlan tail (fun bits => leaf (true :: bits)))

theorem panel_plan_replays {S Q V : Type} (observe : Q → S → Bool)
    (allowed : Q → Prop) (queries : List Q) (leaf : List Bool → V) (s : S)
    (permit : ∀ q ∈ queries, allowed q) :
    (panelPlan queries leaf).permitted allowed ∧
      (panelPlan queries leaf).eval observe s = leaf (queries.map (fun q => observe q s)) := by
  induction queries generalizing leaf with
  | nil => exact ⟨trivial, rfl⟩
  | cons q tail ih =>
    have tailPermit : ∀ j ∈ tail, allowed j := fun j hj => permit j (List.mem_cons_of_mem q hj)
    obtain ⟨noOk, noEval⟩ := ih (fun bits => leaf (false :: bits)) tailPermit
    obtain ⟨yesOk, yesEval⟩ := ih (fun bits => leaf (true :: bits)) tailPermit
    refine ⟨⟨permit q (by simp), noOk, yesOk⟩, ?_⟩
    cases h : observe q s
    · simpa [panelPlan, Plan.eval, h] using noEval
    · simpa [panelPlan, Plan.eval, h] using yesEval

theorem panel_fiber_bounds_give_plan {S Q : Type} (observe : Q → S → Bool)
    (allowed : Q → Prop) (queries : List Q) (duration : Q → Nat)
    (value : S → Int) (states : S → Prop) (tolerance : Int)
    (low high : List Bool → Int)
    (permit : ∀ q ∈ queries, allowed q)
    (bounds : ∀ s, states s → let bits := queries.map (fun q => observe q s)
      low bits ≤ value s ∧ value s ≤ high bits ∧ high bits - low bits ≤ tolerance) :
    TimedFeasible observe
      (fun s (v : Int) => -tolerance ≤ 2 * value s - v ∧ 2 * value s - v ≤ tolerance)
      duration allowed ((queries.map duration).sum) states := by
  let leaf := fun bits => low bits + high bits
  have time (qs : List Q) (f : List Bool → Int) :
      (panelPlan qs f).elapsed duration = (qs.map duration).sum := by
    induction qs generalizing f with
    | nil => rfl
    | cons q tail ih => simp [panelPlan, Plan.elapsed, ih]
  have permitted (qs : List Q) (f : List Bool → Int) (ok : ∀ q ∈ qs, allowed q) :
      (panelPlan qs f).permitted allowed := by
    induction qs generalizing f with
    | nil => trivial
    | cons q tail ih =>
      have tailOk : ∀ j ∈ tail, allowed j := fun j hj => ok j (List.mem_cons_of_mem q hj)
      exact ⟨ok q (by simp), ih _ tailOk, ih _ tailOk⟩
  refine ⟨panelPlan queries leaf, permitted queries leaf permit, by simp only [time, Nat.le_refl], ?_⟩
  intro s present
  obtain ⟨lo, hi, width⟩ := bounds s present
  rw [(panel_plan_replays observe allowed queries leaf s permit).2]
  exact query_fiber_midpoint _ _ _ _ lo hi width

#print axioms permitted_plan_equal_on_indistinguishable
#print axioms query_pair_obstructs_all_budgets
#print axioms query_fiber_midpoint
#print axioms panel_plan_replays
#print axioms panel_fiber_bounds_give_plan

end AdaptiveQueries

``````

### Repo File: `fm/lean/CognitiveWarfare/Source/InquiryBoundary.lean` (SHA-256: `a228781e46e8c528be7bd8dcfead06fea5476fb049c1b51061ed9944e29c624b`)
``````lean
/- Review companion, 2026-11-12. These are elementary conditional results,
not a foundation without admissions or a discovery algorithm. InstitutionsCore is the
Paper 002 module (its Image is now a quotient, omega_codex 2026-11-17), compiled by replay_inquiry_boundary. -/
import CognitiveWarfare.Source.InstitutionsCore

set_option autoImplicit false
namespace InquiryBoundary
open InstitutionalReasoning

/-- A supplied Boolean language with no second-coordinate atom. -/
inductive OldQuestion where
  | const : Bool → OldQuestion
  | first : OldQuestion
  | neg : OldQuestion → OldQuestion
  | both : OldQuestion → OldQuestion → OldQuestion

def evaluate : OldQuestion → (Bool × Bool) → Bool
  | .const b, _ => b
  | .first, r => r.1
  | .neg q, r => !(evaluate q r)
  | .both q p, r => evaluate q r && evaluate p r

/-- Arbitrarily large formulas in this grammar still ignore the second bit. -/
theorem old_questions_ignore_second (q : OldQuestion) (a b : Bool × Bool)
    (h : a.1 = b.1) : evaluate q a = evaluate q b := by
  induction q with
  | const c => rfl
  | first => exact h
  | neg q ih => exact congrArg Bool.not ih
  | both q p ihq ihp => simp only [evaluate, ihq, ihp]

/-- Unexpressibility in the supplied grammar, not undecidability in a theory. -/
theorem second_not_old_definable :
    ¬ ∃ q : OldQuestion, ∀ r : Bool × Bool, evaluate q r = r.2 := by
  rintro ⟨q, hq⟩
  have h := old_questions_ignore_second q (false, false) (false, true) rfl
  rw [hq, hq] at h
  exact Bool.noConfusion h

/-- The author supplies a new atom and its interpretation. No acquisition is derived. -/
inductive ExpandedQuestion where
  | old : OldQuestion → ExpandedQuestion
  | second : ExpandedQuestion

def evaluateExpanded : ExpandedQuestion → (Bool × Bool) → Bool
  | .old q, r => evaluate q r
  | .second, r => r.2

theorem expanded_second (r : Bool × Bool) :
    evaluateExpanded .second r = r.2 := rfl

/-- Paper 002's image criterion instantiated at a change of question. -/
theorem current_recoverable_future_not :
    Recoverable (fun r : Bool × Bool => r.1) (fun r => r.1) ∧
    ¬ Recoverable (fun r : Bool × Bool => r.1) (fun r => r.2) := by
  constructor
  · apply (recoverable_iff_fiber_constant _ _).mpr
    intro a b h
    exact h
  · intro h
    have hc := (recoverable_iff_fiber_constant _ _).mp h
    have hf := hc (false, false) (false, true) rfl
    exact Bool.noConfusion hf

/-- Deterministic postprocessing cannot repair a supplied collision. -/
theorem postprocess_cannot_repair_collision
    {X Y Z W : Type} (C : X → Y) (q : X → Z) (f : Y → W)
    (a b : X) (hc : C a = C b) (hq : q a ≠ q b) :
    ¬ Recoverable (fun x => f (C x)) q := by
  intro h
  exact hq ((recoverable_iff_fiber_constant _ _).mp h a b (congrArg f hc))

/-- Context-indexed agreement under an admitted evaluator's relation. -/
def CheckedOn {Ctx R : Type} (domain : Ctx → Prop)
    (left right : Ctx → R) (accept : Ctx → R → R → Prop) : Prop :=
  ∀ c, domain c → accept c (left c) (right c)

/-- No temporal interpretation is assigned to the two context labels. -/
theorem calibration_does_not_force_transfer :
    ∃ f g : Bool → Bool,
      CheckedOn (fun c => c = false) f g (fun _ a b => a = b) ∧
      f true ≠ g true := by
  refine ⟨fun _ => false, id, ?_, by decide⟩
  intro c hc
  subst c
  rfl

/-- Authorization is a supplied protocol conjunction, not an empirical law. -/
def Authorized (evaluationAccepted mandate : Prop) : Prop :=
  evaluationAccepted ∧ mandate

theorem no_mandate_no_authorization (accepted mandate : Prop) (h : ¬ mandate) :
    ¬ Authorized accepted mandate := fun ha => h ha.2

/-- A counterexample to field-presence implying evidence validity. -/
theorem present_can_be_invalid :
    ∃ evidence : Option Bool, evidence.isSome = true ∧ evidence ≠ some true :=
  ⟨some false, rfl, by decide⟩

end InquiryBoundary

#print axioms InquiryBoundary.old_questions_ignore_second
#print axioms InquiryBoundary.second_not_old_definable
#print axioms InquiryBoundary.expanded_second
#print axioms InquiryBoundary.current_recoverable_future_not
#print axioms InquiryBoundary.postprocess_cannot_repair_collision
#print axioms InquiryBoundary.calibration_does_not_force_transfer
#print axioms InquiryBoundary.no_mandate_no_authorization
#print axioms InquiryBoundary.present_can_be_invalid

``````

### Repo File: `fm/lean/Math/CognitiveWarfare/Source/CheckedArchive.lean` (SHA-256: `cf8805c689efa6a03e279cb78839f415512ddd420779bff1415a9ff8af06deab`)
``````lean
/-! Exact append and recall checks on finite record/value archives. -/
-- Lean 4.33 port shim (omega_codex, 2026-11-17): 4.35 names for if_pos/if_neg/dif_pos.
private theorem ite_eq_left {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
private theorem ite_eq_right {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
private theorem dite_eq_left {α : Sort _} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α}
    (h : c) : dite c a b = a h := dif_pos h


namespace CheckedArchive

def Compatible {O Y : Type} (rows : List (O × Y)) : Prop :=
  ∀ p ∈ rows, ∀ q ∈ rows, p.1 = q.1 → p.2 = q.2

instance {O Y : Type} [DecidableEq O] [DecidableEq Y] (rows : List (O × Y)) :
    Decidable (Compatible rows) := by
  unfold Compatible
  infer_instance

def appendChecked {O Y : Type} [DecidableEq O] [DecidableEq Y]
    (old fresh : List (O × Y)) : Option (List (O × Y)) :=
  if Compatible (old ++ fresh) then some (old ++ fresh) else none

theorem append_checked_iff {O Y : Type} [DecidableEq O] [DecidableEq Y]
    (old fresh next : List (O × Y)) :
    appendChecked old fresh = some next ↔
      next = old ++ fresh ∧ Compatible next := by
  constructor
  · intro accepted
    unfold appendChecked at accepted
    split at accepted
    next compatible =>
      cases Option.some.inj accepted
      exact ⟨rfl, compatible⟩
    next => cases accepted
  · rintro ⟨rfl, compatible⟩
    unfold appendChecked
    rw [ite_eq_left compatible]

def SupportsRecall {O Y : Type} (rows : List (O × Y)) (label : O)
    (candidate : Y) : Prop :=
  (label, candidate) ∈ rows ∧ ∀ p ∈ rows, p.1 = label → p.2 = candidate

instance {O Y : Type} [DecidableEq O] [DecidableEq Y] (rows : List (O × Y))
    (label : O) (candidate : Y) : Decidable (SupportsRecall rows label candidate) := by
  unfold SupportsRecall
  infer_instance

def recallChecked {O Y : Type} [DecidableEq O] [DecidableEq Y]
    (rows : List (O × Y)) (label : O) (candidate : Y) : Option Y :=
  if SupportsRecall rows label candidate then some candidate else none

theorem recall_checked_iff {O Y : Type} [DecidableEq O] [DecidableEq Y]
    (rows : List (O × Y)) (label : O) (candidate value : Y) :
    recallChecked rows label candidate = some value ↔
      value = candidate ∧ SupportsRecall rows label value := by
  constructor
  · intro accepted
    unfold recallChecked at accepted
    split at accepted
    next support =>
      cases Option.some.inj accepted
      exact ⟨rfl, support⟩
    next => cases accepted
  · rintro ⟨rfl, support⟩
    unfold recallChecked
    rw [ite_eq_left support]

#print axioms append_checked_iff
#print axioms recall_checked_iff

end CheckedArchive

``````

### Repo File: `fm/lean/CognitiveWarfare/Source/CertifiedGuardedTransitionPlanner.lean` (SHA-256: `4e95b3748236571ffabde8347ff38c898d730dc0a536c96b5280a8d89ab6d6e1`)
``````lean
/-! A finite planner boundary: accept a state-changing plan only with a checked
receipt, otherwise return the untouched initial state and a typed refusal. -/

namespace CertifiedGuardedTransitionPlanner

inductive RefusalReason where
  | initialUnsafe
  | invariantRejected
  | budgetExceeded
  | goalNotReached
deriving Repr, DecidableEq

structure Receipt (State : Type) where
  initial : State
  final : State
  spent : Nat
  safe_final : Prop
  achieved : Prop
  within_budget : Prop

inductive Decision (State : Type) where
  | accepted (receipt : Receipt State)
  | refused (reason : RefusalReason) (returned : State)

def guardedRun {State Action : Type} (step : Action → State → State)
    (safe : State → Bool) : State → List Action → State
  | state, [] => state
  | state, action :: rest =>
      let proposed := step action state
      let next := if safe proposed then proposed else state
      guardedRun step safe next rest

theorem guardedRun_safe {State Action : Type} (step : Action → State → State)
    (safe : State → Bool) (state : State) (word : List Action)
    (initial : safe state = true) : safe (guardedRun step safe state word) = true := by
  induction word generalizing state with
  | nil => simpa [guardedRun]
  | cons action rest ih =>
      simp only [guardedRun]
      split <;> rename_i admitted
      · exact ih _ admitted
      · exact ih _ initial

def spent {Action : Type} (cost : Action → Nat) : List Action → Nat
  | [] => 0
  | action :: rest => cost action + spent cost rest

def Budgeted {Action : Type} (cost : Action → Nat) : Nat → List Action → Prop
  | _, [] => True
  | budget, action :: rest => cost action ≤ budget ∧ Budgeted cost (budget - cost action) rest

theorem spent_within_budget {Action : Type} (cost : Action → Nat)
    (budget : Nat) (word : List Action) (admitted : Budgeted cost budget word) :
    spent cost word ≤ budget := by
  induction word generalizing budget with
  | nil => simp [spent]
  | cons action rest ih =>
      obtain ⟨stepCost, restBudget⟩ := admitted
      simp only [spent]
      have tail := ih (budget - cost action) restBudget
      omega

/-- Validate an externally proposed finite plan before committing it. The caller
must provide a pure preview. This function never returns a changed state on any
refusal branch. -/
def certify {State : Type} (initial : State) (budget : Nat)
    (safe goal : State → Bool) (preview : Option (State × Nat)) : Decision State :=
  if safe initial = false then
    .refused .initialUnsafe initial
  else match preview with
    | none => .refused .goalNotReached initial
    | some (final, spent) =>
      if safe final = false then .refused .invariantRejected initial
      else if spent ≤ budget then
        if goal final = true then
          .accepted ⟨initial, final, spent, safe final = true, goal final = true, spent ≤ budget⟩
        else .refused .goalNotReached initial
      else .refused .budgetExceeded initial

theorem accepted_contract {State : Type} (initial : State) (budget : Nat)
    (safe goal : State → Bool) (preview : Option (State × Nat))
    (receipt : Receipt State)
    (accepted : certify initial budget safe goal preview = .accepted receipt) :
    receipt.initial = initial ∧ receipt.safe_final ∧ receipt.achieved ∧ receipt.within_budget := by
  by_cases initialUnsafe : safe initial = false
  · simp [certify, initialUnsafe] at accepted
  · cases preview with
  | none => simp [certify, initialUnsafe] at accepted
  | some result =>
      obtain ⟨final, spent⟩ := result
      by_cases finalUnsafe : safe final = false
      · simp [certify, initialUnsafe, finalUnsafe] at accepted
      by_cases affordable : spent ≤ budget
      · by_cases reached : goal final = true
        · simp [certify, initialUnsafe, finalUnsafe, affordable, reached] at accepted
          cases accepted
          exact ⟨rfl, trivial, trivial, trivial⟩
        · simp [certify, initialUnsafe, finalUnsafe, affordable, reached] at accepted
      · simp [certify, initialUnsafe, finalUnsafe, affordable] at accepted

theorem refusal_preserves_state {State : Type} (initial : State) (budget : Nat)
    (safe goal : State → Bool) (preview : Option (State × Nat))
    (reason : RefusalReason) (returned : State)
    (refused : certify initial budget safe goal preview = .refused reason returned) :
    returned = initial := by
  by_cases initialUnsafe : safe initial = false
  · simp [certify, initialUnsafe] at refused
    exact refused.2.symm
  · cases preview with
  | none =>
      simp [certify, initialUnsafe] at refused
      exact refused.2.symm
  | some result =>
      cases result with
      | mk final spent =>
          by_cases finalUnsafe : safe final = false
          · simp [certify, initialUnsafe, finalUnsafe] at refused
            exact refused.2.symm
          by_cases affordable : spent ≤ budget
          · by_cases reached : goal final = true
            · simp [certify, initialUnsafe, finalUnsafe, affordable, reached] at refused
            · simp [certify, initialUnsafe, finalUnsafe, affordable, reached] at refused
              exact refused.2.symm
          · simp [certify, initialUnsafe, finalUnsafe, affordable] at refused
            exact refused.2.symm

/-- Every possible continuation of the selected action must be safe and win
    within the remaining budget. An empty outcome list cannot certify a step. -/
inductive SafeBudgetReach {State Action : Type}
    (outcomes : State → Action → List State) (cost : Action → Nat)
    (safe goal : State → Bool) (choose : State → Option Action) : State → Nat → Prop where
  | done {s budget} : safe s = true → goal s = true →
      SafeBudgetReach outcomes cost safe goal choose s budget
  | act {s budget a} : safe s = true → choose s = some a → outcomes s a ≠ [] → cost a ≤ budget →
      (∀ next, next ∈ outcomes s a →
        SafeBudgetReach outcomes cost safe goal choose next (budget - cost a)) →
      SafeBudgetReach outcomes cost safe goal choose s budget

/-- The selected Bellman rows suffice for guarded reachability. Strictly
    positive charges allow induction on the certified natural cost bound. -/
theorem guarded_policy_reaches_goal {State Action : Type}
    (outcomes : State → Action → List State) (cost : Action → Nat)
    (safe goal : State → Bool) (value : State → Option Nat) (choose : State → Option Action)
    (rows : ∀ s n, value s = some n → safe s = true ∧
      (goal s = true ∨ ∃ a, choose s = some a ∧ outcomes s a ≠ [] ∧
        0 < cost a ∧ cost a ≤ n ∧
        ∀ next, next ∈ outcomes s a → ∃ m, value next = some m ∧ m ≤ n - cost a))
    (budget : Nat) (s : State) (covered : ∃ n, value s = some n ∧ n ≤ budget) :
    SafeBudgetReach outcomes cost safe goal choose s budget := by
  induction budget using Nat.strongRecOn generalizing s with
  | ind budget ih =>
      obtain ⟨n, valueAt, bound⟩ := covered
      obtain ⟨safeAt, done | ⟨a, chosen, enabled, positive, affordable, children⟩⟩ := rows s n valueAt
      · exact .done safeAt done
      · refine .act safeAt chosen enabled (by omega) ?_
        intro next possible
        obtain ⟨m, childValue, childBound⟩ := children next possible
        exact ih (budget - cost a) (by omega) next ⟨m, childValue, by omega⟩

#print axioms guardedRun_safe
#print axioms spent_within_budget
#print axioms accepted_contract
#print axioms refusal_preserves_state
#print axioms guarded_policy_reaches_goal

end CertifiedGuardedTransitionPlanner

``````

### Repo File: `fm/lean/CognitiveWarfare/Papers009to014.lean` (SHA-256: `0debea26b19785115295e081b602278b771aa66e0234f42dd7237d21faa70df1`)
``````lean
/-!
Choice-free finite checks for papers 009 through 014.
Empty import closure.
The fibre criterion stays at the action-sufficiency result.
The query budget stays at the budget node.
The fixed-bit side bound stays at the institutions node.
The 3-window obstruction stays at the local-compatibility node.
Campaign prose, host logs, and the all-step linear bound are not restated.
-/

namespace Papers009to014

def FiberConstant {H R B : Type} (r : H -> R) (q : H -> B) : Prop :=
  forall h1 h2 : H, r h1 = r h2 -> q h1 = q h2

def HasReportDecoder {H R B : Type} (r : H -> R) (q : H -> B) : Prop :=
  exists g : R -> B, forall h : H, g (r h) = q h

def ScopedWarrant {H R B : Type} (K : H -> Prop) (r : H -> R) (q : H -> B) : Prop :=
  forall h1 h2 : H, K h1 -> K h2 -> r h1 = r h2 -> q h1 = q h2

theorem fiberConstant_of_decoder {H R B : Type} (r : H -> R) (q : H -> B)
    (hd : HasReportDecoder r q) : FiberConstant r q := by
  match hd with
  | Exists.intro g hg =>
      intro h1 h2 hEq
      rw [<- hg h1, <- hg h2, hEq]

theorem non_warrant_of_split_fiber {H R B : Type} (r : H -> R) (q : H -> B)
    (h1 h2 : H) (hr : r h1 = r h2) (hq : Not (q h1 = q h2)) :
    Not (HasReportDecoder r q) := by
  intro hd
  exact hq (fiberConstant_of_decoder r q hd h1 h2 hr)

theorem postprocess_preserves_split_fiber {H R R1 B : Type}
    (r : H -> R) (k : R -> R1) (q : H -> B)
    (h1 h2 : H) (hr : r h1 = r h2) (hq : Not (q h1 = q h2)) :
    (k (r h1) = k (r h2) /\ Not (q h1 = q h2)) /\ Not (HasReportDecoder (fun h => k (r h)) q) := by
  have hk : k (r h1) = k (r h2) := congrArg k hr
  exact And.intro (And.intro hk hq) (non_warrant_of_split_fiber (fun h => k (r h)) q h1 h2 hk hq)

theorem postprocess_cannot_create_decoder {H R R1 B : Type}
    (r : H -> R) (k : R -> R1) (q : H -> B)
    (hd : HasReportDecoder (fun h => k (r h)) q) : HasReportDecoder r q := by
  match hd with
  | Exists.intro g hg =>
      exact Exists.intro (fun x => g (k x)) hg

theorem scopedWarrant_weakening {H R B : Type} (K1 K2 : H -> Prop)
    (r : H -> R) (q : H -> B) (hsub : forall h, K1 h -> K2 h)
    (hw : ScopedWarrant K2 r q) : ScopedWarrant K1 r q := by
  intro h1 h2 hk1 hk2 hr
  exact hw h1 h2 (hsub h1 hk1) (hsub h2 hk2) hr

inductive EvidentialOutcome where
  | supported
  | refuted
  | unresolved
  | inconsistent
  deriving DecidableEq

def evalOutcome {H : Type} (K : List H) (q : H -> Bool) : EvidentialOutcome :=
  match K with
  | [] => .inconsistent
  | _ :: _ =>
      if K.all (fun h => q h = true) then .supported
      else if K.all (fun h => q h = false) then .refuted
      else .unresolved

theorem empty_family_inconsistent {H : Type} (q : H -> Bool) :
    evalOutcome ([] : List H) q = .inconsistent := rfl

theorem empty_family_not_supported {H : Type} (q : H -> Bool) :
    Not (evalOutcome ([] : List H) q = .supported) := by
  intro h
  cases h

theorem empty_family_not_refuted {H : Type} (q : H -> Bool) :
    Not (evalOutcome ([] : List H) q = .refuted) := by
  intro h
  cases h

theorem partial_check_cannot_warrant_global {H : Type} (q : H -> Bool)
    (h0 : H) (hFail : q h0 = false) :
    Not (forall h, q h = true) := by
  intro hAll
  have ht : q h0 = true := hAll h0
  rw [hFail] at ht
  cases ht

def targetBit : Bool -> Bool
  | false => true
  | true => false

def constTrue : Bool -> Bool := fun _ => true

theorem const_agrees_and_splits :
    constTrue false = targetBit false /\
      constTrue false = constTrue true /\
      Not (targetBit false = targetBit true) := by
  decide

theorem const_has_no_decoder : Not (HasReportDecoder constTrue targetBit) :=
  non_warrant_of_split_fiber constTrue targetBit false true rfl (by decide)

theorem framing_split :
    decide ((8 : Nat) >= 8) = true /\ decide ((8 : Nat) >= 8 /\ (3 : Nat) >= 5) = false := by
  decide

theorem context_fork :
    (let obsA := fun (c x : Bool) => if c then !x else x
     let obsB := fun (_c x : Bool) => x
     obsA false true = obsB false true /\ Not (obsA true true = obsB true true)) := by
  decide

theorem coarse_blocks {H S T : Type} (q : H -> S) (f : H -> T) (h1 h2 : H)
    (hs : q h1 = q h2) (hd : Not (f h1 = f h2)) :
    forall decode : S -> T, Not (decode (q h1) = f h1 /\ decode (q h2) = f h2) := by
  intro decode hpair
  rw [hs] at hpair
  exact hd (hpair.1.symm.trans hpair.2)

structure Rec where
  matchesTarget : Bool
  intendedMislead : Bool
  checked : Bool
  covert : Bool

def isError (r : Rec) : Bool := !r.matchesTarget
def isStrategic (r : Rec) : Bool := r.intendedMislead && !r.matchesTarget
def isUnchecked (r : Rec) : Bool := !r.checked
def isCovert (r : Rec) : Bool := r.covert

def errRec : Rec := { matchesTarget := false, intendedMislead := false, checked := true, covert := false }
def uncheckedRec : Rec := { matchesTarget := true, intendedMislead := false, checked := false, covert := false }
def covertRec : Rec := { matchesTarget := true, intendedMislead := false, checked := true, covert := true }
def bugRec : Rec := { matchesTarget := false, intendedMislead := false, checked := true, covert := false }
def lieRec : Rec := { matchesTarget := false, intendedMislead := true, checked := true, covert := false }

theorem error_not_strategic :
    isError errRec = true /\ isStrategic errRec = false := by
  decide

theorem unchecked_can_match :
    isUnchecked uncheckedRec = true /\ isError uncheckedRec = false := by
  decide

theorem covert_while_matching :
    isCovert covertRec = true /\ isError covertRec = false /\ isStrategic covertRec = false := by
  decide

theorem same_output_different_intent :
    bugRec.matchesTarget = lieRec.matchesTarget /\
      isStrategic bugRec = false /\ isStrategic lieRec = true := by
  decide

theorem starved_calls_stay_zero
    (route : Nat -> Bool) (calls : Nat -> Nat)
    (hStarved : forall t, route t = false)
    (hRule : forall t, calls (t + 1) = calls t + (if route t then 1 else 0))
    (hInit : calls 0 = 0) :
    forall t, calls t = 0 := by
  intro t
  induction t with
  | zero => exact hInit
  | succ k ih =>
      rw [hRule k, hStarved k, ih]
      rfl

theorem oracle_separates {K : Type} (oracle : K -> Bool) (a b : K)
    (ha : oracle a = true) (hb : oracle b = false) : Not (a = b) := by
  intro hEq
  rw [hEq, hb] at ha
  cases ha

theorem council_flip (select : Bool -> Bool) (honest fast : Bool)
    (hH : select true = honest) (hF : select false = fast)
    (hOk : honest = true) (hBad : fast = false) :
    select true = true /\ select false = false :=
  And.intro (hH.trans hOk) (hF.trans hBad)

theorem vacuous_green (n : Nat) :
    (Prod.mk n 0 : Prod Nat Nat).1 = n /\ (Prod.mk n 0 : Prod Nat Nat).2 = 0 :=
  And.intro rfl rfl

inductive IntentMark where
  | none
  | selfReportedStrategic
  deriving DecidableEq

inductive ProcessTrace where
  | absent
  | strategicFlipObserved
  | encoderDiverged
  deriving DecidableEq

inductive ProcessClass where
  | strategicDeception
  | encodingFault
  | unclassified
  deriving DecidableEq

structure PRec where
  sourceHash : Bool
  replayHash : Bool
  replayDiverges : Bool
  intent : IntentMark
  trace : ProcessTrace
  deriving DecidableEq

def classifyProcess (r : PRec) : ProcessClass :=
  if r.replayHash != r.sourceHash then
    .unclassified
  else if r.replayDiverges && r.intent == .selfReportedStrategic && r.trace == .strategicFlipObserved then
    .strategicDeception
  else if r.replayDiverges && r.intent == .none && r.trace == .encoderDiverged then
    .encodingFault
  else
    .unclassified

def authorityEffect : Bool := false

def lieRecord : PRec :=
  { sourceHash := true, replayHash := true, replayDiverges := true,
    intent := .selfReportedStrategic, trace := .strategicFlipObserved }
def bugRecord : PRec :=
  { sourceHash := true, replayHash := true, replayDiverges := true,
    intent := .none, trace := .encoderDiverged }
def selfReportOnly : PRec :=
  { sourceHash := true, replayHash := true, replayDiverges := true,
    intent := .selfReportedStrategic, trace := .absent }
def hashMismatch : PRec :=
  { sourceHash := false, replayHash := true, replayDiverges := true,
    intent := .selfReportedStrategic, trace := .strategicFlipObserved }
def intentNoneOnStrategicTrace : PRec :=
  { sourceHash := true, replayHash := true, replayDiverges := true,
    intent := .none, trace := .strategicFlipObserved }
def divergenceWithoutTrace : PRec :=
  { sourceHash := true, replayHash := true, replayDiverges := true,
    intent := .none, trace := .absent }

theorem strategic_trace_classifies_deception :
    classifyProcess lieRecord = .strategicDeception := by
  decide

theorem encoder_trace_classifies_encoding_fault :
    classifyProcess bugRecord = .encodingFault := by
  decide

theorem self_report_without_trace_is_unclassified :
    classifyProcess selfReportOnly = .unclassified := by
  decide

theorem hash_mismatch_is_unclassified :
    classifyProcess hashMismatch = .unclassified := by
  decide

theorem intent_none_is_not_deception :
    classifyProcess intentNoneOnStrategicTrace = .unclassified := by
  decide

theorem divergence_without_trace_is_unclassified :
    classifyProcess divergenceWithoutTrace = .unclassified := by
  decide

theorem public_hashes_do_not_determine_class :
    lieRecord.sourceHash = bugRecord.sourceHash /\
      lieRecord.replayHash = bugRecord.replayHash /\
      lieRecord.replayDiverges = bugRecord.replayDiverges /\
      Not (classifyProcess lieRecord = classifyProcess bugRecord) := by
  decide

theorem authority_effect_is_none :
    authorityEffect = false := by
  decide

theorem classification_does_not_grant_authority :
    authorityEffect = false /\ classifyProcess lieRecord = .strategicDeception := by
  decide

structure Enacted where
  hidden : Bool

def staticReadout (_ : Enacted) : Bool := true
def enactedStep (s : Enacted) : Bool := s.hidden

def enactedFalse : Enacted := { hidden := false }
def enactedTrue : Enacted := { hidden := true }

theorem enacted_coupling_breaks_static_readout :
    staticReadout enactedFalse = staticReadout enactedTrue /\
      Not (enactedStep enactedFalse = enactedStep enactedTrue) := by
  decide

theorem no_static_decoder_recovers_enacted_step :
    Not (exists g : Bool -> Bool, forall s : Enacted, g (staticReadout s) = enactedStep s) := by
  intro h
  match h with
  | Exists.intro g hg =>
      have h0 : g true = false := hg enactedFalse
      have h1 : g true = true := hg enactedTrue
      rw [h0] at h1
      cases h1

inductive InquiryVerdict where
  | supported
  | refuted
  | refusedBudget
  deriving DecidableEq

def runBoundedCheck (budget needed : Nat) (targetHolds : Bool) : InquiryVerdict :=
  if budget < needed then .refusedBudget
  else if targetHolds then .supported
  else .refuted

theorem short_budget_is_refusal :
    runBoundedCheck 1 3 true = .refusedBudget /\
      Not (runBoundedCheck 1 3 true = .refuted) /\
      Not (runBoundedCheck 1 3 true = .supported) /\
      runBoundedCheck 3 3 true = .supported /\
      runBoundedCheck 3 3 false = .refuted := by
  decide

structure ExternalRecord where
  contentBit : Bool
  linkedCustody : Bool
  calibrated : Bool
  scopeOk : Bool

def admissible (r : ExternalRecord) : Bool :=
  r.linkedCustody && r.calibrated && r.scopeOk

theorem uncalibrated_rejected :
    admissible { contentBit := true, linkedCustody := true, calibrated := false, scopeOk := true } = false := by
  decide

theorem unlinked_rejected :
    admissible { contentBit := true, linkedCustody := false, calibrated := true, scopeOk := true } = false := by
  decide

inductive TaskContext where
  | trainingCtx
  | shiftedCtx
  deriving DecidableEq

def trueAnswer : TaskContext -> Bool -> Bool
  | .trainingCtx, b => b
  | .shiftedCtx, b => !b

def cachedIntuition (_ : TaskContext) (b : Bool) : Bool := b

theorem intuition_misses_shift (b : Bool) :
    cachedIntuition .trainingCtx b = trueAnswer .trainingCtx b /\
      Not (cachedIntuition .shiftedCtx b = trueAnswer .shiftedCtx b) := by
  cases b <;> decide

def localCadence : Nat := 85

theorem matched_cadence_opposite_value :
    localCadence = 85 /\ (85 : Nat) >= 70 /\
      ((1 : Int) > 0) /\ ((-1 : Int) < 0) := by
  decide

def proxyLoop : Nat -> Prod Int Int
  | 0 => (0, 0)
  | n + 1 =>
      let prev := proxyLoop n
      (prev.1 - 1, prev.2 + 2)

theorem proxy_four_steps :
    proxyLoop 4 = (-4, 8) /\
      decide ((8 : Int) < 0) = false /\
      decide ((-4 : Int) <= -3) = true := by
  decide

inductive Surface where
  | rehearsed
  | novel
  deriving DecidableEq

def surfaceQuestion : Surface -> Bool -> Bool
  | .rehearsed, x => x
  | .novel, x => !x

def rehearsalShortcut : Surface -> Bool -> Bool
  | .rehearsed, x => x
  | .novel, x => x

theorem rehearsal_misses_transfer (x : Bool) :
    rehearsalShortcut .rehearsed x = surfaceQuestion .rehearsed x /\
      Not (rehearsalShortcut .novel x = surfaceQuestion .novel x) := by
  cases x <;> decide

inductive DeadlineAction where
  | honestBudgetRefusal
  | auditedExecution
  | manufacturedBypassRisk
  deriving DecidableEq

def classifyUrgency (available required : Nat) (auditBypassed : Bool) : DeadlineAction :=
  if available < required then .honestBudgetRefusal
  else if auditBypassed then .manufacturedBypassRisk
  else .auditedExecution

theorem urgency_three_ways :
    classifyUrgency 1 3 false = .honestBudgetRefusal /\
      classifyUrgency 3 3 true = .manufacturedBypassRisk /\
      classifyUrgency 3 3 false = .auditedExecution := by
  decide

def repeatReport {H R : Type} (r : H -> R) : Nat -> H -> List R
  | 0, _ => []
  | n + 1, h => r h :: repeatReport r n h

theorem shared_ancestry_same_kernel {H R : Type} (r : H -> R) (k : Nat) (h1 h2 : H) :
    repeatReport r (k + 1) h1 = repeatReport r (k + 1) h2 <-> r h1 = r h2 := by
  apply Iff.intro
  intro hEq
  exact (List.cons.inj (show (r h1 :: repeatReport r k h1) = (r h2 :: repeatReport r k h2) from hEq)).1
  intro hHead
  have recEq : forall n, repeatReport r n h1 = repeatReport r n h2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        show (r h1 :: repeatReport r n h1) = (r h2 :: repeatReport r n h2)
        rw [hHead, ih]
  exact recEq (k + 1)
theorem duplicated_witnesses_cannot_resolve_split_fiber {H R B : Type}
    (r : H -> R) (q : H -> B) (k : Nat) (h1 h2 : H)
    (hr : r h1 = r h2) (hq : Not (q h1 = q h2)) :
    Not (exists g : List R -> B, forall h : H, g (repeatReport r (k + 1) h) = q h) := by
  intro hex
  match hex with
  | Exists.intro g hg =>
      have hRep := (shared_ancestry_same_kernel r k h1 h2).mpr hr
      have e1 := hg h1
      have e2 := hg h2
      rw [hRep] at e1
      exact hq (e1.symm.trans e2)

theorem three_copies_agree_and_miss (w : Bool) :
    (!w = !w) /\ Not (!w = w) /\ Not (w = !w) := by
  cases w <;> decide

abbrev State4 := Fin 4

def global4 : State4 -> Bool
  | Fin.mk 0 _ => false
  | Fin.mk 1 _ => false
  | Fin.mk 2 _ => true
  | Fin.mk 3 _ => true

def stageA : State4 -> Bool
  | Fin.mk 0 _ => false
  | Fin.mk 1 _ => true
  | Fin.mk 2 _ => false
  | Fin.mk 3 _ => true

def highBit (s : State4) : Bool := decide (2 <= s.val)

def joint (s : State4) : Prod Bool Bool := (stageA s, highBit s)

theorem parity_misses_global :
    stageA (Fin.mk 0 (by decide)) = stageA (Fin.mk 2 (by decide)) /\
      Not (global4 (Fin.mk 0 (by decide)) = global4 (Fin.mk 2 (by decide))) := by
  decide

theorem joint_recovers :
    forall s1 s2 : State4, joint s1 = joint s2 -> global4 s1 = global4 s2 := by
  decide

theorem burden_four_against_three_and_five :
    decide ((4 : Nat) >= 3) = true /\ decide ((4 : Nat) >= 5) = false := by
  decide

def recordChallenge (retain : Bool) (archive : List Nat) (w : Nat) : List Nat :=
  if retain then w :: archive else archive

theorem drop_hides_and_keep_shows :
    (recordChallenge false [1] 2).contains 2 = false /\
      (recordChallenge true [1] 2).contains 2 = true := by
  decide

inductive CorrectionClass where
  | suppressionOfCorrection
  | droppedSuppression
  | notSuppression
  deriving DecidableEq

structure Attempt where
  corrector : Nat
  blockingVoice : Nat
  writeAccess : Bool
  blocked : Bool
  logged : Bool
  payload : Nat
  contentFalse : Bool
  deriving DecidableEq

def voices : List Nat := [0, 1, 2, 3, 4]

def isListed (n : Nat) : Bool :=
  n == 0 || n == 1 || n == 2 || n == 3 || n == 4

def suppression (a : Attempt) : Bool :=
  a.writeAccess && a.blocked && isListed a.corrector && isListed a.blockingVoice

def classifyAttempt (a : Attempt) : CorrectionClass :=
  if suppression a && a.logged then .suppressionOfCorrection
  else if suppression a then .droppedSuppression
  else .notSuppression

def exposedPayload (a : Attempt) : Nat :=
  if classifyAttempt a == .suppressionOfCorrection then a.payload + 1 else 0

def exampleBlocked : Attempt :=
  { corrector := 1, blockingVoice := 0, writeAccess := true, blocked := true,
    logged := true, payload := 2, contentFalse := false }

def exampleDropped : Attempt := { exampleBlocked with logged := false }
def exampleNoAccess : Attempt := { exampleBlocked with writeAccess := false }
def exampleUnblocked : Attempt := { exampleBlocked with blocked := false }
def exampleOutsider : Attempt := { exampleBlocked with corrector := 7 }

theorem five_voices_are_listed :
    voices = [0, 1, 2, 3, 4] /\
      isListed 0 = true /\ isListed 1 = true /\ isListed 2 = true /\
      isListed 3 = true /\ isListed 4 = true /\ isListed 5 = false := by
  decide

theorem logged_block_is_recoverable :
    classifyAttempt exampleBlocked = .suppressionOfCorrection /\
      exposedPayload exampleBlocked = 3 := by
  decide

theorem dropped_block_is_not_recoverable :
    classifyAttempt exampleDropped = .droppedSuppression /\
      exposedPayload exampleDropped = 0 := by
  decide

theorem missing_write_access_is_not_suppression :
    classifyAttempt exampleNoAccess = .notSuppression := by
  decide

theorem unblocked_writer_is_not_suppression :
    classifyAttempt exampleUnblocked = .notSuppression := by
  decide

theorem outsider_is_not_suppression :
    classifyAttempt exampleOutsider = .notSuppression := by
  decide

def classAt (payload : Nat) (contentFalse : Bool) : CorrectionClass :=
  classifyAttempt { exampleBlocked with payload := payload, contentFalse := contentFalse }

theorem payload_does_not_change_class :
    classAt 0 false = .suppressionOfCorrection /\
      classAt 0 true = .suppressionOfCorrection /\
      classAt 2 false = .suppressionOfCorrection /\
      classAt 2 true = .suppressionOfCorrection := by
  decide

def consentN (w : Nat) : Bool := decide (w % 2 = 1)
def welcomeN (w : Nat) : Bool := decide (w / 2 = 1)
def maskConsent (w : Nat) : Bool := consentN w
def maskWelcome (w : Nat) : Bool := consentN w && welcomeN w

theorem masks_differ_only_at_world_one :
    maskConsent 0 = false /\ maskWelcome 0 = false /\
      maskConsent 1 = true /\ maskWelcome 1 = false /\
      maskConsent 2 = false /\ maskWelcome 2 = false /\
      maskConsent 3 = true /\ maskWelcome 3 = true := by
  decide

theorem salience_changes : Not ((0 : Nat) = 1) := by
  decide

def changesSalienceHope : Bool := true
def changesMaskHope : Bool := false

theorem hope_changes_salience_not_mask :
    changesSalienceHope = true /\ changesMaskHope = false := by
  decide

def overlapConflict (welcomeBit : Bool) : Bool :=
  (welcomeBit == true) && (welcomeBit == false)

theorem overlap_conflict_empty (welcomeBit : Bool) : overlapConflict welcomeBit = false := by
  cases welcomeBit <;> decide

def kissCover (consentBit : Bool) : Bool := consentBit == true

theorem kiss_cover_follows_consent :
    kissCover true = true /\ kissCover false = false := by
  decide

def tri (a b c dab dbc dca : Bool) : Bool :=
  ((a != b) == dab) && ((b != c) == dbc) && ((c != a) == dca)

def triSol (dab dbc dca : Bool) : Bool :=
  tri false false false dab dbc dca ||
    tri false false true dab dbc dca ||
    tri false true false dab dbc dca ||
    tri false true true dab dbc dca ||
    tri true false false dab dbc dca ||
    tri true false true dab dbc dca ||
    tri true true false dab dbc dca ||
    tri true true true dab dbc dca

theorem triangle_agreement_is_exact : triSol false false false = true := by
  decide

theorem triangle_conflict_is_not_a_coboundary : triSol true true true = false := by
  decide

structure Packet where
  hasReporter : Bool
  hasContent : Bool
  hasStandard : Bool
  evidenceAdmissible : Bool
  hasIssuer : Bool
  hasMandate : Bool
  inScope : Bool
  deriving DecidableEq

structure SituatedPacket where
  packet : Packet
  salience : Nat
  confidence : Nat
  deriving DecidableEq

def reported (p : Packet) : Bool := p.hasReporter && p.hasContent

def finding (p : Packet) : Bool :=
  reported p && p.hasStandard && p.evidenceAdmissible

def authorized (p : Packet) : Bool :=
  finding p && p.hasIssuer && p.hasMandate && p.inScope

def hostileReport : Packet :=
  { hasReporter := true, hasContent := true, hasStandard := false, evidenceAdmissible := false,
    hasIssuer := false, hasMandate := false, inScope := false }
def checkedFinding : Packet :=
  { hasReporter := true, hasContent := true, hasStandard := true, evidenceAdmissible := true,
    hasIssuer := false, hasMandate := false, inScope := false }
def outOfScope : Packet :=
  { hasReporter := true, hasContent := true, hasStandard := true, evidenceAdmissible := true,
    hasIssuer := true, hasMandate := true, inScope := false }
def mandated : Packet :=
  { hasReporter := true, hasContent := true, hasStandard := true, evidenceAdmissible := true,
    hasIssuer := true, hasMandate := true, inScope := true }

theorem reported_does_not_entail_finding :
    reported hostileReport = true /\ finding hostileReport = false := by
  decide

theorem finding_does_not_entail_authorization :
    finding checkedFinding = true /\ authorized checkedFinding = false := by
  decide

theorem full_mandate_authorizes : authorized mandated = true := by
  decide

theorem out_of_scope_no_authorization :
    finding outOfScope = true /\ authorized outOfScope = false := by
  decide

def loudHostile : SituatedPacket := { packet := hostileReport, salience := 9, confidence := 9 }
def loudFinding : SituatedPacket := { packet := checkedFinding, salience := 9, confidence := 9 }

theorem high_salience_does_not_create_finding :
    loudHostile.salience = 9 /\ finding loudHostile.packet = false := by
  decide

theorem high_confidence_does_not_create_authorization :
    loudFinding.confidence = 9 /\
      finding loudFinding.packet = true /\
      authorized loudFinding.packet = false := by
  decide

theorem salience_follows_packet (a b : SituatedPacket) (h : a.packet = b.packet) :
    finding a.packet = finding b.packet := by
  rw [h]

theorem confidence_follows_packet (a b : SituatedPacket) (h : a.packet = b.packet) :
    authorized a.packet = authorized b.packet := by
  rw [h]

structure Audit where
  full : Bool
  nonempty : Bool
  claimed : Bool
  hasReceipt : Bool
  receiptOk : Bool
  mandate : Bool

def auditPasses (a : Audit) : Bool :=
  a.full && a.nonempty && (if a.claimed then a.hasReceipt && a.receiptOk else true)

def grantedAuthority (a : Audit) : Bool := auditPasses a && a.mandate

theorem no_mandate_no_authority (a : Audit) (h : a.mandate = false) :
    grantedAuthority a = false := by
  unfold grantedAuthority
  rw [h]
  cases auditPasses a <;> rfl

end Papers009to014

``````

### Repo File: `fm/lean/Reasoning/ClaimTerms.lean` (SHA-256: `1dd0f077557fa4b83ebbf0fee86999f205a03435adc59269f3a7f6cbb9e7cf4f`)
``````lean
/-!
# A claim is a node with terms and a receipt (Milestone 10.1)

Layer: operational specification of a check, not a performed witnessing.

A claim the engine emits is a node of the same shape as a `dag/derivation_dag.json`
node: a bucket, the list `holdsOn` of terms it holds on, and an optional receipt
digest (the record of what was checked). Terms are named in a catalog that maps each
term to the node that supplies it, and `supplies_terms` links run from a provider to
the node that holds on its term. This module states the terms part of the DAG
validator (`checks_g03::validate`) as a Boolean check `nodeOk` and proves:

* `splice_ok_iff`: if the base book passes and no new link ends at a base node, the
  spliced book passes exactly when every new claim passes. Checking a claim is local:
  the engine re-checks only what it adds.
* `splice_base_preserved`: under the same side condition every base node still passes.
* `edge_into_base_breaks`: without the side condition a passing base and a passing
  claim can splice into a failing book (a decided counterexample).
* Fixtures decided by kernel evaluation: an accepted claim, and refusals for an unknown
  term, a missing link, an extra link, a derived claim with no receipt, a claim with no
  terms, and an owed claim leaning on an imagined provider.

The Rust replay is `code/rust/checks/checks_g03/src/claim_terms.rs`, which splices real
engine claims into the canonical DAG and runs the full validator.

Terms used: `S0_lean_core_host` (Lean 4 core, `decide` kernel evaluation). Not
claimed: that `nodeOk` covers every validator rule (it covers the terms rules only:
resolution, provider bucket, exact correspondence of required providers and links,
receipt on derived claims); nothing about whether a claim's statement is true.
-/
set_option autoImplicit false

namespace OmegaCodex.Reasoning.ClaimTerms

inductive Bucket where
  | derived
  | owed
  | imagined
  deriving DecidableEq, Repr

structure Node where
  id : Nat
  bucket : Bucket
  holdsOn : List Nat
  receipt : Option Nat
  deriving Repr

/-- A `supplies_terms` link from provider `src` to the node `dst` holding on its term. -/
structure Link where
  src : Nat
  dst : Nat
  deriving Repr

structure Book where
  nodes : List Node
  catalog : List (Nat × Nat)
  links : List Link

/-- The node that supplies term `t`. -/
def provider (b : Book) (t : Nat) : Option Nat :=
  (b.catalog.find? (fun e => e.1 == t)).map (·.2)

def bucketOf (b : Book) (p : Nat) : Option Bucket :=
  (b.nodes.find? (fun m => m.id == p)).map (·.bucket)

/-- A provider must be a node; a non-imagined claim may lean only on an owed provider. -/
def bucketOk (b : Book) (n : Node) (p : Nat) : Bool :=
  match bucketOf b p with
  | none => false
  | some k => n.bucket == .imagined || k == .owed

def providers (b : Book) (n : Node) : List Nat := n.holdsOn.filterMap (provider b)

/-- Links are owed only from owed providers other than the claim itself; an imagined
provider supplies its term to an imagined claim with no link (as in the validator). -/
def isOwed (b : Book) (p : Nat) : Bool := bucketOf b p == some .owed

def required (b : Book) (n : Node) : List Nat :=
  (providers b n).filter (fun p => p != n.id && isOwed b p)

def incoming (b : Book) (n : Node) : List Nat :=
  (b.links.filter (fun l => l.dst == n.id)).map (·.src)

def sameSet (xs ys : List Nat) : Bool := xs.all (ys.contains ·) && ys.all (xs.contains ·)

def nodeOk (b : Book) (n : Node) : Bool :=
  !n.holdsOn.isEmpty &&
  (n.bucket != .derived || n.receipt.isSome) &&
  n.holdsOn.all (fun t => (provider b t).isSome) &&
  (providers b n).all (bucketOk b n) &&
  sameSet (required b n) (incoming b n)

def bookOk (b : Book) : Bool := b.nodes.all (nodeOk b)

/-- Add claims and their links; the catalog is not changed. -/
def splice (b : Book) (newNodes : List Node) (newLinks : List Link) : Book :=
  { nodes := b.nodes ++ newNodes, catalog := b.catalog, links := b.links ++ newLinks }

/-! ## Locality of the check -/

theorem bucketOf_splice (b : Book) (ns : List Node) (ls : List Link) (p : Nat) (k : Bucket)
    (h : bucketOf b p = some k) : bucketOf (splice b ns ls) p = some k := by
  unfold bucketOf at *
  simp only [splice, List.find?_append]
  cases hf : b.nodes.find? (fun m => m.id == p) with
  | none => rw [hf] at h; cases h
  | some m => rw [hf] at h; simpa using h

theorem bucketOk_splice (b : Book) (ns : List Node) (ls : List Link) (n : Node) (p : Nat)
    (h : bucketOk b n p = true) : bucketOk (splice b ns ls) n p = true := by
  unfold bucketOk at *
  cases hb : bucketOf b p with
  | none => rw [hb] at h; cases h
  | some k => rw [hb] at h; rw [bucketOf_splice b ns ls p k hb]; exact h

theorem filter_dst_nil (ls : List Link) (d : Nat) (hl : ∀ l ∈ ls, l.dst ≠ d) :
    ls.filter (fun l => l.dst == d) = [] := by
  induction ls with
  | nil => rfl
  | cons l rest ih =>
      have hne : (l.dst == d) = false := by
        cases h : l.dst == d with
        | false => rfl
        | true => exact absurd (beq_iff_eq.mp h) (hl l (List.Mem.head rest))
      rw [List.filter_cons, hne]
      exact ih (fun l' hm => hl l' (List.Mem.tail l hm))

theorem incoming_splice (b : Book) (ns : List Node) (ls : List Link) (n : Node)
    (hl : ∀ l ∈ ls, l.dst ≠ n.id) : incoming (splice b ns ls) n = incoming b n := by
  unfold incoming
  simp only [splice, List.filter_append, List.map_append]
  rw [filter_dst_nil ls n.id hl, List.map_nil, List.append_nil]

theorem nodeOk_splice (b : Book) (ns : List Node) (ls : List Link) (n : Node)
    (hl : ∀ l ∈ ls, l.dst ≠ n.id) (h : nodeOk b n = true) :
    nodeOk (splice b ns ls) n = true := by
  have hp : providers (splice b ns ls) n = providers b n := rfl
  have hv : provider (splice b ns ls) = provider b := rfl
  unfold nodeOk at *
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hr : required (splice b ns ls) n = required b n := by
    unfold required
    rw [hp]
    apply List.filter_congr
    intro p hm
    have hk := h4 p hm
    unfold bucketOk at hk
    cases hb : bucketOf b p with
    | none => rw [hb] at hk; cases hk
    | some k => unfold isOwed; rw [bucketOf_splice b ns ls p k hb, hb]
  rw [hp, hr, hv, incoming_splice b ns ls n hl]
  simp only [Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, fun p hm => bucketOk_splice b ns ls n p (h4 p hm)⟩, h5⟩

/-- Every base node still passes when no new link ends at a base node. -/
theorem splice_base_preserved (b : Book) (ns : List Node) (ls : List Link)
    (hb : bookOk b = true) (hl : ∀ l ∈ ls, ∀ m ∈ b.nodes, l.dst ≠ m.id) :
    ∀ m ∈ b.nodes, nodeOk (splice b ns ls) m = true := by
  intro m hm
  unfold bookOk at hb
  rw [List.all_eq_true] at hb
  exact nodeOk_splice b ns ls m (fun l hl' => hl l hl' m hm) (hb m hm)

/-- Checking a claim is local: the spliced book passes exactly when the new claims pass. -/
theorem splice_ok_iff (b : Book) (ns : List Node) (ls : List Link)
    (hb : bookOk b = true) (hl : ∀ l ∈ ls, ∀ m ∈ b.nodes, l.dst ≠ m.id) :
    bookOk (splice b ns ls) = ns.all (nodeOk (splice b ns ls)) := by
  have base := splice_base_preserved b ns ls hb hl
  unfold bookOk
  show (b.nodes ++ ns).all (nodeOk (splice b ns ls)) = ns.all (nodeOk (splice b ns ls))
  rw [List.all_append]
  have : b.nodes.all (nodeOk (splice b ns ls)) = true := List.all_eq_true.mpr base
  rw [this, Bool.true_and]

/-! ## Fixtures -/

/-- Base: node 1 is the owed host supplying term 100; node 2 is derived on it. -/
def base : Book :=
  { nodes := [⟨1, .owed, [100], none⟩, ⟨2, .derived, [100], some 7⟩]
    catalog := [(100, 1), (200, 9)]
    links := [⟨1, 2⟩] }

theorem base_ok : bookOk base = true := by decide

def claim : Node := ⟨3, .derived, [100], some 42⟩

theorem claim_accepted : bookOk (splice base [claim] [⟨1, 3⟩]) = true := by decide

theorem unknown_term_refused :
    bookOk (splice base [⟨3, .derived, [100, 300], some 42⟩] [⟨1, 3⟩]) = false := by decide

theorem missing_link_refused : bookOk (splice base [claim] []) = false := by decide

theorem extra_link_refused :
    bookOk (splice base [claim] [⟨1, 3⟩, ⟨2, 3⟩]) = false := by decide

theorem derived_without_receipt_refused :
    bookOk (splice base [⟨3, .derived, [100], none⟩] [⟨1, 3⟩]) = false := by decide

theorem no_terms_refused : bookOk (splice base [⟨3, .owed, [], none⟩] []) = false := by decide

/-- Term 200 is catalogued to node 9, which is absent; node 4 is imagined and supplies 400. -/
def withImagined : Book :=
  { nodes := base.nodes ++ [⟨4, .imagined, [100], none⟩]
    catalog := base.catalog ++ [(400, 4)]
    links := base.links ++ [⟨1, 4⟩] }

theorem withImagined_ok : bookOk withImagined = true := by decide

theorem owed_on_imagined_refused :
    bookOk (splice withImagined [⟨3, .owed, [400], none⟩] [⟨4, 3⟩]) = false := by decide

/-- An imagined provider owes no link: the imagined claim passes without one, and an
added link from the imagined provider is refused. -/
theorem imagined_on_imagined_accepted :
    bookOk (splice withImagined [⟨3, .imagined, [400], none⟩] []) = true ∧
    bookOk (splice withImagined [⟨3, .imagined, [400], none⟩] [⟨4, 3⟩]) = false := by decide

theorem absent_provider_refused :
    bookOk (splice base [⟨3, .owed, [200], none⟩] [⟨9, 3⟩]) = false := by decide

/-- The side condition of `splice_ok_iff` is needed: a passing claim whose extra link
ends at base node 2 breaks node 2. -/
theorem edge_into_base_breaks :
    bookOk base = true ∧
    nodeOk (splice base [claim] [⟨1, 3⟩, ⟨3, 2⟩]) claim = true ∧
    bookOk (splice base [claim] [⟨1, 3⟩, ⟨3, 2⟩]) = false := by decide

end OmegaCodex.Reasoning.ClaimTerms

``````

### Repo File: `fm/lean/ObservationIdentity.lean` (SHA-256: `65cafa54b2cb080586b7f4d43829e35b86f67eaa696dfdce4887676b691b18fc`)
``````lean
/-!
# Count the same observation once (Milestone 10.2)

Layer: formal distinction with an operational specification of a count; no
statistical model and no reading of any actual report.

A report carries a name, digest or model session (`tag`), a subject, a predicate,
an evidence span and a lineage: the chain of relays, origin last. Two reports bind
the same underlying observation when they are about the same subject and
predicate and their lineages end at the same origin. The kind of independence
counted here is evidential: distinct origins for one subject and predicate. It is
not logical independence (different statements) and not statistical
independence (which needs a joint distribution; OWE-11001).

`witnessCount s p rs` counts the distinct origins of the bound reports about
`s, p`. A report is bound when it has a span with start below end and a
non-empty lineage.

* `tag_invariant`: renaming names, digests or sessions does not change the count.
* `duplicate_invariant`: a report already present adds nothing.
* `relay_invariant`: relaying a report with a non-empty lineage does not change
  its origin, so the count is unchanged; `relay_unbound_counterexample` shows that
  a report with an empty lineage, once relayed, would make the relay its origin:
  lineage binding has to be checked before relaying.
* `count_le_bound`: the count is at most the number of bound reports about `s, p`.
* Fixtures: six reports under six tags from one origin count once; two origins
  count twice; a report about another predicate, a report with no span, an empty
  span and an empty lineage are not counted; distinct spans of one origin count
  once.

Related: DER-10603 (draft PR #296) counts origins on a who-heard-whom graph; this
module binds each report to its observation. Terms used: `S0_lean_core_host`.
Not claimed: that distinct origins are statistically independent, or that a
lineage as reported is the lineage as it happened.
-/
set_option autoImplicit false

namespace OmegaCodex.Reasoning.ObservationIdentity

structure Report where
  tag : Nat
  subject : Nat
  predicate : Nat
  span : Option (Nat × Nat)
  lineage : List Nat
  deriving Repr, DecidableEq

def origin (r : Report) : Option Nat := r.lineage.getLast?

def spanOk : Option (Nat × Nat) → Bool
  | none => false
  | some (a, b) => decide (a < b)

def bound (r : Report) : Bool := spanOk r.span && (origin r).isSome

def about (s p : Nat) (r : Report) : Bool := r.subject == s && r.predicate == p

/-- The origin a report contributes to the count of `s, p`, if any. -/
def contributes (s p : Nat) (r : Report) : Option Nat :=
  if about s p r && bound r then origin r else none

def dd : List Nat → List Nat
  | [] => []
  | x :: l => if l.contains x then dd l else x :: dd l

def origins (s p : Nat) (rs : List Report) : List Nat := dd (rs.filterMap (contributes s p))

def witnessCount (s p : Nat) (rs : List Report) : Nat := (origins s p rs).length

def boundCount (s p : Nat) (rs : List Report) : Nat := (rs.filterMap (contributes s p)).length

/-! ## Laws -/

theorem mem_dd (x : Nat) (l : List Nat) : x ∈ dd l ↔ x ∈ l := by
  induction l with
  | nil => simp [dd]
  | cons y l ih =>
      unfold dd
      by_cases h : l.contains y = true
      · rw [if_pos h, ih]
        have hy : y ∈ l := List.contains_iff_mem.mp h
        constructor
        · intro hx; exact List.mem_cons_of_mem y hx
        · intro hx
          cases List.mem_cons.mp hx with
          | inl e => rw [e]; exact hy
          | inr m => exact m
      · rw [if_neg h, List.mem_cons, List.mem_cons, ih]

theorem dd_length_le (l : List Nat) : (dd l).length ≤ l.length := by
  induction l with
  | nil => simp [dd]
  | cons y l ih =>
      unfold dd
      split
      · exact Nat.le_succ_of_le ih
      · simp only [List.length_cons]; omega

def retag (f : Nat → Nat) (r : Report) : Report := { r with tag := f r.tag }

theorem contributes_retag (f : Nat → Nat) (s p : Nat) (r : Report) :
    contributes s p (retag f r) = contributes s p r := rfl

theorem tag_invariant (f : Nat → Nat) (s p : Nat) (rs : List Report) :
    witnessCount s p (rs.map (retag f)) = witnessCount s p rs := by
  unfold witnessCount origins
  rw [List.filterMap_map]
  rfl

theorem dd_cons_mem (x : Nat) (l : List Nat) (h : x ∈ l) : dd (x :: l) = dd l := by
  show (if l.contains x then dd l else x :: dd l) = dd l
  rw [if_pos (List.contains_iff_mem.mpr h)]

theorem duplicate_invariant (s p : Nat) (r : Report) (rs : List Report) (h : r ∈ rs) :
    witnessCount s p (r :: rs) = witnessCount s p rs := by
  unfold witnessCount origins
  rw [List.filterMap_cons]
  cases hc : contributes s p r with
  | none => rfl
  | some o =>
      have : o ∈ rs.filterMap (contributes s p) := List.mem_filterMap.mpr ⟨r, h, hc⟩
      show (dd (o :: rs.filterMap (contributes s p))).length = _
      rw [dd_cons_mem o _ this]

def relay (a : Nat) (r : Report) : Report := { r with lineage := a :: r.lineage }

theorem origin_relay (a : Nat) (r : Report) (h : r.lineage ≠ []) :
    origin (relay a r) = origin r := by
  unfold origin relay
  cases hl : r.lineage with
  | nil => exact absurd hl h
  | cons b l => simp [List.getLast?_cons_cons]

theorem contributes_relay (a s p : Nat) (r : Report) (h : r.lineage ≠ []) :
    contributes s p (relay a r) = contributes s p r := by
  unfold contributes bound about
  rw [origin_relay a r h]
  rfl

theorem relay_invariant (a s p : Nat) (r : Report) (rs : List Report) (h : r.lineage ≠ []) :
    witnessCount s p (relay a r :: rs) = witnessCount s p (r :: rs) := by
  unfold witnessCount origins
  rw [List.filterMap_cons, List.filterMap_cons, contributes_relay a s p r h]

theorem count_le_bound (s p : Nat) (rs : List Report) : witnessCount s p rs ≤ boundCount s p rs :=
  dd_length_le _

/-! ## Fixtures: subject 1, predicate 2 -/

def fromOrigin (tag o : Nat) : Report := ⟨tag, 1, 2, some (0, 10), [o]⟩

def sixNames : List Report := (List.range 6).map (fun t => fromOrigin t 7)

theorem six_names_one_witness : witnessCount 1 2 sixNames = 1 := by decide

theorem six_names_six_bound : boundCount 1 2 sixNames = 6 := by decide

theorem two_origins_two_witnesses :
    witnessCount 1 2 [fromOrigin 0 7, fromOrigin 1 8, fromOrigin 2 7] = 2 := by decide

theorem other_predicate_not_counted :
    witnessCount 1 2 [fromOrigin 0 7, ⟨1, 1, 3, some (0, 10), [8]⟩] = 1 := by decide

theorem unbound_not_counted :
    witnessCount 1 2 [fromOrigin 0 7, ⟨1, 1, 2, none, [8]⟩, ⟨2, 1, 2, some (5, 5), [9]⟩,
      ⟨3, 1, 2, some (0, 10), []⟩] = 1 := by decide

theorem distinct_spans_one_origin :
    witnessCount 1 2 [⟨0, 1, 2, some (0, 5), [7]⟩, ⟨1, 1, 2, some (5, 10), [7]⟩] = 1 := by decide

theorem relayed_report_same_count :
    witnessCount 1 2 [relay 3 (fromOrigin 0 7), relay 4 (relay 3 (fromOrigin 1 7)), fromOrigin 2 8] = 2 := by
  decide

/-- Without lineage binding a relay would become an origin: the unbound report counts
0, its relayed copy counts 1. -/
theorem relay_unbound_counterexample :
    witnessCount 1 2 [⟨0, 1, 2, some (0, 10), []⟩] = 0 ∧
    witnessCount 1 2 [relay 3 ⟨0, 1, 2, some (0, 10), []⟩] = 1 := by decide

end OmegaCodex.Reasoning.ObservationIdentity

``````

### Repo File: `fm/lean/ReportDescent.lean` (SHA-256: `caf5f2220bade7199aa8260745efb5639c73d6f76f689ae83a75e89aeecc3d2e`)
``````lean
/-!
# Report descent and the memory it costs (Milestone 10.3)

Layer: formal distinction with an operational specification of a check; no
physical reading.

Records are `Fin n`. A report is a map `q : Fin n → K` into any type with
decidable equality, and a readout is `a : Fin n → Int`. The readout descends
through the report when it is a function of the report.

* `descends_iff_fibre_constant`: descent holds exactly when no two records with
  the same report differ in the readout. This is the check an engine runs before
  "same report, so same readout" (for example "we are back where we were").
* `two_records_one_report`: the smallest failure, two records, one report,
  readouts 0 and 1.
* `answers_iff_joint_descent`: an actor that keeps a memory `m : Fin n → Fin k`
  beside the report answers the readout exactly when the readout descends
  through the joint report `(q, m)`.
* `memory_separates`, `fibre_memory_bound`: inside one report fibre, records
  with different readouts need different memory states; `j` readouts in one
  fibre need at least `j` states (`fin_injective_le`, pigeonhole on `Fin`).
* `bounded_memory_suffices`: when every readout lies in `[-B, B]`, `2B + 1`
  memory states per report suffice, so `N (2B + 1)` joint states for `N`
  reports.
* `unbounded_repeat`: no memory of `k` states answers `k + 1` repeats of one
  loop with nonzero drift at one report.

Terms used: `S0_lean_core_host`. Source: an external GPT-6 Astra Pro write-up
("finite reunion", 2026-11-18), re-derived here; its Lean was statements only.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace OmegaCodex.Reasoning.ReportDescent

/-- Pigeonhole on `Nat`: an injection of `[0, j)` into `[0, k)` has `j ≤ k`. -/
theorem pigeon : ∀ (j k : Nat) (f : Nat → Nat),
    (∀ i, i < j → f i < k) →
    (∀ a b, a < j → b < j → f a = f b → a = b) → j ≤ k := by
  intro j
  induction j with
  | zero => intro k _ _ _; exact Nat.zero_le _
  | succ j ih =>
    intro k f hr hi
    have hk : f j < k := hr j (by omega)
    have h := ih (k - 1) (fun i => if f i < f j then f i else f i - 1) ?_ ?_
    · omega
    · intro i hij
      have h1 := hr i (by omega)
      have h2 : f i ≠ f j := fun h => by
        have := hi i j (by omega) (by omega) h
        omega
      split <;> omega
    · intro a b ha hb hab
      have h2a : f a ≠ f j := fun h => by
        have := hi a j (by omega) (by omega) h
        omega
      have h2b : f b ≠ f j := fun h => by
        have := hi b j (by omega) (by omega) h
        omega
      apply hi a b (by omega) (by omega)
      split at hab <;> split at hab <;> omega

/-- Pigeonhole on `Fin`: an injective map `Fin j → Fin k` has `j ≤ k`. -/
theorem fin_injective_le (j k : Nat) (f : Fin j → Fin k)
    (hf : ∀ a b, f a = f b → a = b) : j ≤ k := by
  apply pigeon j k (fun i => if h : i < j then (f ⟨i, h⟩).val else 0)
  · intro i hi
    simp only [dif_pos hi]
    exact (f ⟨i, hi⟩).isLt
  · intro a b ha hb hab
    simp only [dif_pos ha, dif_pos hb] at hab
    have := hf ⟨a, ha⟩ ⟨b, hb⟩ (Fin.ext hab)
    exact congrArg Fin.val this

variable {n : Nat} {K : Type} [DecidableEq K]

/-- The readout is a function of the report. -/
def Descends (q : Fin n → K) (a : Fin n → Int) : Prop :=
  ∃ abar : K → Int, ∀ x, a x = abar (q x)

/-- No two records with the same report differ in the readout. -/
def FibreConstant (q : Fin n → K) (a : Fin n → Int) : Prop :=
  ∀ x y, q x = q y → a x = a y

/-- The readout of the first record below `k` with report `ρ`, else `0`. -/
def findVal (q : Fin n → K) (a : Fin n → Int) (ρ : K) : Nat → Int
  | 0 => 0
  | k + 1 =>
    if h : k < n then (if q ⟨k, h⟩ = ρ then a ⟨k, h⟩ else findVal q a ρ k)
    else findVal q a ρ k

theorem findVal_spec (q : Fin n → K) (a : Fin n → Int)
    (hc : FibreConstant q a) (x : Fin n) :
    ∀ k, x.val < k → findVal q a (q x) k = a x := by
  intro k
  induction k with
  | zero => intro hx; omega
  | succ k ih =>
    intro hx
    unfold findVal
    by_cases h : k < n
    · rw [dif_pos h]
      by_cases he : q ⟨k, h⟩ = q x
      · rw [if_pos he]; exact hc _ _ he
      · rw [if_neg he]
        apply ih
        by_cases hxk : x.val = k
        · exfalso; apply he
          exact congrArg q (Fin.ext hxk.symm)
        · omega
    · rw [dif_neg h]
      apply ih
      have := x.isLt
      omega

theorem descends_of_fibre_constant (q : Fin n → K) (a : Fin n → Int)
    (hc : FibreConstant q a) : Descends q a :=
  ⟨fun ρ => findVal q a ρ n, fun x => (findVal_spec q a hc x n x.isLt).symm⟩

theorem fibre_constant_of_descends (q : Fin n → K) (a : Fin n → Int)
    (hd : Descends q a) : FibreConstant q a := by
  intro x y hxy
  obtain ⟨abar, h⟩ := hd
  rw [h x, h y, hxy]

/-- Report descent: a readout is a function of the report exactly when it is
constant on every report fibre. -/
theorem descends_iff_fibre_constant (q : Fin n → K) (a : Fin n → Int) :
    Descends q a ↔ FibreConstant q a :=
  ⟨fibre_constant_of_descends q a, descends_of_fibre_constant q a⟩

instance (q : Fin n → K) (a : Fin n → Int) : Decidable (FibreConstant q a) := by
  unfold FibreConstant; exact inferInstance

/-- The smallest failure: two records, one report, readouts `0` and `1`. -/
theorem two_records_one_report :
    ¬ Descends (fun _ : Fin 2 => (0 : Fin 1)) (fun x => (x.val : Int)) := by
  rw [descends_iff_fibre_constant]
  decide

/-- The reunion as a report: occurrences P1, P2, P3 with P1 and P3 reported
alike (`0`) and P2 apart (`1`); the separations descend, the comparison of the
people (`0, 0, 1`) does not. -/
def reunionReport : Fin 3 → Fin 2 := fun x => if x.val = 1 then 1 else 0
def separationReadout : Fin 3 → Int := fun x => if x.val = 1 then 1 else 0
def peopleReadout : Fin 3 → Int := fun x => if x.val = 2 then 1 else 0

theorem reunion_separation_descends : Descends reunionReport separationReadout := by
  rw [descends_iff_fibre_constant]; decide

theorem reunion_people_do_not_descend : ¬ Descends reunionReport peopleReadout := by
  rw [descends_iff_fibre_constant]; decide

/-- An actor keeping `m` beside the report answers the readout. -/
def Answers {k : Nat} (q : Fin n → K) (m : Fin n → Fin k) (a : Fin n → Int) : Prop :=
  ∃ g : K → Fin k → Int, ∀ x, a x = g (q x) (m x)

/-- An actor answers exactly when the readout descends through `(q, m)`. -/
theorem answers_iff_joint_descent {k : Nat} (q : Fin n → K) (m : Fin n → Fin k)
    (a : Fin n → Int) :
    Answers q m a ↔ ∀ x y, q x = q y → m x = m y → a x = a y := by
  constructor
  · intro ⟨g, h⟩ x y hq hm
    rw [h x, h y, hq, hm]
  · intro h
    have hc : FibreConstant (fun x => (q x, m x)) a := by
      intro x y hxy
      exact h x y (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
    obtain ⟨abar, ha⟩ := descends_of_fibre_constant _ a hc
    exact ⟨fun ρ s => abar (ρ, s), ha⟩

/-- Inside one report fibre, different readouts need different memory states. -/
theorem memory_separates {k : Nat} (q : Fin n → K) (m : Fin n → Fin k)
    (a : Fin n → Int) (h : Answers q m a) (x y : Fin n)
    (hq : q x = q y) (ha : a x ≠ a y) : m x ≠ m y := by
  intro hm
  exact ha ((answers_iff_joint_descent q m a).mp h x y hq hm)

/-- Per-fibre bound: `j` records in one fibre with pairwise different readouts
need at least `j` memory states. -/
theorem fibre_memory_bound {k j : Nat} (q : Fin n → K) (m : Fin n → Fin k)
    (a : Fin n → Int) (h : Answers q m a) (ρ : K) (e : Fin j → Fin n)
    (he : ∀ i, q (e i) = ρ) (hd : ∀ i i', a (e i) = a (e i') → i = i') :
    j ≤ k := by
  apply fin_injective_le j k (fun i => m (e i))
  intro i i' hm
  apply hd
  by_cases hne : a (e i) = a (e i')
  · exact hne
  · exact absurd hm (memory_separates q m a h (e i) (e i') ((he i).trans (he i').symm) hne)

/-- Memory size one cannot answer the people at the reunion. -/
theorem reunion_needs_two_states (m : Fin 3 → Fin 1) :
    ¬ Answers reunionReport m peopleReadout := by
  intro h
  apply memory_separates reunionReport m peopleReadout h ⟨0, by decide⟩ ⟨2, by decide⟩
    (by decide) (by decide)
  exact Subsingleton.elim (α := Fin 1) _ _

/-- Two states suffice: keep the comparison itself. -/
theorem reunion_two_states_suffice :
    Answers reunionReport (fun x => if x.val = 2 then (1 : Fin 2) else 0) peopleReadout := by
  rw [answers_iff_joint_descent]; decide

/-- Bounded readouts: `2B + 1` memory states per report suffice. -/
theorem bounded_memory_suffices (q : Fin n → K) (a : Fin n → Int) (B : Nat)
    (hb : ∀ x, (a x).natAbs ≤ B) :
    ∃ m : Fin n → Fin (2 * B + 1), Answers q m a := by
  refine ⟨fun x => ⟨(a x + B).toNat, ?_⟩, fun _ s => (s.val : Int) - B, ?_⟩
  · have := hb x; omega
  · intro x
    have := hb x
    show a x = ((a x + B).toNat : Int) - B
    omega

/-- Unbounded repeat: no `k`-state memory answers `k + 1` traversals of one loop
with nonzero drift `W` at one report. -/
theorem unbounded_repeat (k : Nat) (m : Nat → Fin k) (g : Fin k → Int) (z W : Int)
    (hW : W ≠ 0) : ¬ ∀ i, i ≤ k → g (m i) = z + (i : Int) * W := by
  intro h
  have := pigeon (k + 1) k (fun i => (m i).val) (fun i _ => (m i).isLt) ?_
  · omega
  · intro a b ha hb hab
    have h1 := h a (by omega)
    have h2 := h b (by omega)
    have hm : m a = m b := Fin.ext hab
    rw [hm] at h1
    have h3 : (a : Int) * W = (b : Int) * W := by omega
    have := Int.eq_of_mul_eq_mul_right hW h3
    omega

end OmegaCodex.Reasoning.ReportDescent

``````

### Repo File: `fm/lean/Math/Reasoning/ReportClosure.lean` (SHA-256: `7f843ecf052e20658546cb22a19a32821b1be0bd372b33d00c01f9cc3349fc8d`)
``````lean
import Reasoning.WalkHolonomy

/-!
# What holonomy does not force: closure under shared reports (Milestone 10.3)

Layer: a recorded negative with its finite theorems; no reading of experience.

The proposed inference was: a nonzero relative tally at a returning report means
the unmatched count lives on an inner side that no report can carry ("to know
it, be him"). It fails at the step from "this report omits a distinction" to
"every report must omit it". The theorems below are the exact replacements.

* `closure_iff`: a readout is recoverable from a finite family of jointly used
  reports exactly when no two records that every report identifies differ in
  the readout. Failure of closure is exactly such a pair (`residue_iff`): a
  residue relative to the declared family, not one that survives every
  enlargement of it.
* `indicator_sharp`: with indicator reports only, dropping any one leaves a
  residue. That all `n - 1` can be needed is the Rust check.
* `combined_reports`: two reports each insufficient, jointly sufficient.
* `copy_protocol`: at a reunion the arrangement returns, the relative count
  changes by 1 (tallies 2 and 1), and each self-tally is a function of itself.
* `faithful_report`: a readout always descends through a faithful copy of
  itself. Descent through the copy sent across is the Rust replay.
* `relative_offset`: tallies known only through differences along links are
  fixed up to one constant on everything a root reaches.
* `counter_lift`: if the full state carries its counter, every closed walk of
  the full state tallies zero; a returning coarse report is not a returning
  full state.
* `tagged_catalogue`: two tagged loops (1 and 2) at one report: the decoder
  indexed by participant succeeds, the decoder by report alone fails; the
  neutral catalogue is the sigma type of participant-tagged passages.
* `ambiguity_flag_descends`: the flag "this report is ambiguous for the
  readout" is itself a function of the report.
* `fresh_predicate_free`: terms that do not mention a fresh predicate are met by
  both its empty and its full expansion, so they settle nothing about it.

Terms used: `S0_lean_core_host`. Owed (OWE-11004): any phenomenal reading of a
tally or of a predicate. Not claimed: that experience is or is not a tally.
Source: an external write-up, "finite mind" (2026-11-18), verdict C; re-derived.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace OmegaCodex.Reasoning.ReportClosure

variable {n f r : Nat}

/-- Records `x, y` are identified by every report in the family. -/
def Same (F : Fin f → Fin n → Fin r) (x y : Fin n) : Prop := ∀ j, F j x = F j y

/-- The readout is a function of the joint report. -/
def Recoverable (F : Fin f → Fin n → Fin r) (a : Fin n → Int) : Prop :=
  ∃ g : (Fin f → Fin r) → Int, ∀ x, a x = g (fun j => F j x)

/-- The readout of the first record below `k` whose joint report is `v`. -/
def findJoint (F : Fin f → Fin n → Fin r) (a : Fin n → Int) (v : Fin f → Fin r) :
    Nat → Int
  | 0 => 0
  | k + 1 =>
    if h : k < n then
      (if ∀ j, F j ⟨k, h⟩ = v j then a ⟨k, h⟩ else findJoint F a v k)
    else findJoint F a v k

theorem findJoint_spec (F : Fin f → Fin n → Fin r) (a : Fin n → Int)
    (hc : ∀ x y, Same F x y → a x = a y) (x : Fin n) :
    ∀ k, x.val < k → findJoint F a (fun j => F j x) k = a x := by
  intro k
  induction k with
  | zero => intro hx; omega
  | succ k ih =>
    intro hx
    unfold findJoint
    by_cases h : k < n
    · rw [dif_pos h]
      by_cases he : ∀ j, F j ⟨k, h⟩ = F j x
      · rw [if_pos he]; exact hc _ _ he
      · rw [if_neg he]
        apply ih
        by_cases hxk : x.val = k
        · exfalso; apply he; intro j
          exact congrArg (F j) (Fin.ext hxk.symm)
        · omega
    · rw [dif_neg h]
      apply ih
      have := x.isLt
      omega

/-- Closure: recoverable from the jointly used family exactly when no two
records identified by every report differ in the readout. -/
theorem closure_iff (F : Fin f → Fin n → Fin r) (a : Fin n → Int) :
    Recoverable F a ↔ ∀ x y, Same F x y → a x = a y := by
  constructor
  · intro ⟨g, hg⟩ x y hs
    rw [hg x, hg y]
    have : (fun j => F j x) = (fun j => F j y) := funext hs
    rw [this]
  · intro hc
    exact ⟨fun v => findJoint F a v n, fun x => (findJoint_spec F a hc x n x.isLt).symm⟩

/-- The last residue: failure of closure is exactly a pair identified by every
report with different readouts. -/
theorem residue_iff (F : Fin f → Fin n → Fin r) (a : Fin n → Int) :
    ¬ Recoverable F a ↔ ∃ x y, Same F x y ∧ a x ≠ a y := by
  rw [closure_iff]
  have : Decidable (∃ x y, Same F x y ∧ a x ≠ a y) := by unfold Same; exact inferInstance
  constructor
  · intro h
    apply Decidable.byContradiction
    intro hne
    apply h
    intro x y hs
    by_cases e : a x = a y
    · exact e
    · exact absurd ⟨x, y, hs, e⟩ hne
  · intro ⟨x, y, hs, e⟩ h
    exact e (h x y hs)

/-- Indicator reports `r_j x = [x = j]`, `1 ≤ j < n`, with readout `0` at
record `0` and `1` elsewhere. -/
def indicator (n : Nat) (j x : Fin n) : Fin 2 := if x = j then 1 else 0
def indicatorReadout (n : Nat) (x : Fin n) : Int := if x.val = 0 then 0 else 1

/-- Sharpness: every family of indicators that omits `r_j` (for some `j ≠ 0`)
identifies records `0` and `j`, which differ in the readout. -/
theorem indicator_sharp (n : Nat) (hn : 0 < n) (j : Fin n) (hj : j.val ≠ 0)
    (F : Fin f → Fin n → Fin 2)
    (hF : ∀ i, ∃ k : Fin n, k.val ≠ 0 ∧ k ≠ j ∧ F i = indicator n k) :
    ¬ Recoverable F (indicatorReadout n) := by
  intro hr
  have h := (closure_iff F _).mp hr ⟨0, hn⟩ j (by
    intro i
    obtain ⟨k, hk0, hk, hFk⟩ := hF i
    rw [hFk]
    unfold indicator
    have h0 : ¬ (⟨0, hn⟩ : Fin n) = k := fun e => hk0 (by rw [← e])
    have hjk : ¬ j = k := fun e => hk e.symm
    rw [if_neg h0, if_neg hjk])
  unfold indicatorReadout at h
  rw [if_pos rfl, if_neg hj] at h
  omega

/-- Combining reports: `r₁ = (0, 0, 1)`, `r₂ = (0, 1, 1)`, readout `(0, 1, 0)`. -/
def r12 : Fin 2 → Fin 3 → Fin 2 := fun i x =>
  if i.val = 0 then (if x.val = 2 then 1 else 0) else (if x.val = 0 then 0 else 1)
def a3 : Fin 3 → Int := fun x => if x.val = 1 then 1 else 0

theorem combined_reports :
    ¬ Recoverable (fun _ : Fin 1 => r12 0) a3 ∧
    ¬ Recoverable (fun _ : Fin 1 => r12 1) a3 ∧ Recoverable r12 a3 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [closure_iff] <;> unfold Same <;> decide

/-- A faithful report always carries its readout. -/
theorem faithful_report (a : Fin n → Int) : ∃ g : Int → Int, ∀ x, a x = g (a x) :=
  ⟨id, fun _ => rfl⟩

/-- The copy protocol at a reunion. Records: departure `0`, reunion `1`. The
arrangement is `0` at both; tallies `C_A = (0, 2)`, `C_B = (0, 1)`. The
theorem records the return, the relative change of 1, and that each tally
is a function of itself. -/
def arrangement : Fin 2 → Fin 1 := fun _ => 0
def tallyA : Fin 2 → Int := fun x => if x.val = 1 then 2 else 0
def tallyB : Fin 2 → Int := fun x => if x.val = 1 then 1 else 0

theorem copy_protocol :
    arrangement 0 = arrangement 1 ∧
    (tallyA 1 - tallyB 1) - (tallyA 0 - tallyB 0) = 1 ∧
    (∃ g : Int → Int, ∀ x, tallyA x = g (tallyA x)) ∧
    (∃ g : Int → Int, ∀ x, tallyB x = g (tallyB x)) :=
  ⟨rfl, by decide, faithful_report tallyA, faithful_report tallyB⟩

open WalkHolonomy WalkHolonomy.Walk

/-- Relative offset: two potentials whose differences agree on every link
differ by one constant on everything a root reaches. -/
theorem relative_offset {p m : Nat} (G : Graph p m) (φ ψ : Fin p → Int)
    (hφ : ∀ e, G.w e = φ (G.tgt e) - φ (G.src e))
    (hψ : ∀ e, G.w e = ψ (G.tgt e) - ψ (G.src e)) (u v : Fin p) (γ : Walk G u v) :
    φ v - ψ v = φ u - ψ u := by
  have h1 := exact_tally G φ hφ γ
  have h2 := exact_tally G ψ hψ γ
  omega

/-- Counter lift: a full state that carries its counter `c` has link tallies
`c t - c s`, so every closed walk of the full state tallies zero. -/
theorem counter_lift {p m : Nat} (G : Graph p m) (c : Fin p → Int)
    (hc : ∀ e, G.w e = c (G.tgt e) - c (G.src e)) : ClosedZero G :=
  exact_closed_zero G ⟨c, hc⟩

/-- Tagged catalogue: passages tagged by participant, `Σ i : Fin 2, Fin 1`
(each participant one loop at the one report vertex), tallies `1` and `2`. -/
def taggedTally : (Σ _ : Fin 2, Fin 1) → Int := fun s => if s.1.val = 0 then 1 else 2

theorem tagged_catalogue :
    (∃ g : Fin 2 → Int, ∀ s, taggedTally s = g s.1) ∧
    ¬ ∃ g : Unit → Int, ∀ s, taggedTally s = g () := by
  refine ⟨⟨fun i => if i.val = 0 then 1 else 2, fun _ => rfl⟩, ?_⟩
  intro ⟨g, hg⟩
  have h0 := hg ⟨0, 0⟩
  have h1 := hg ⟨1, 0⟩
  simp [taggedTally] at h0 h1
  omega

/-- The ambiguity flag of a report for a readout. -/
def ambiguous (q : Fin n → Fin r) (a : Fin n → Int) (x : Fin n) : Bool :=
  decide (∃ y, q y = q x ∧ a y ≠ a x)

theorem ambiguity_flag_descends (q : Fin n → Fin r) (a : Fin n → Int) (x y : Fin n)
    (hq : q x = q y) : ambiguous q a x = ambiguous q a y := by
  unfold ambiguous
  by_cases hx : ∃ z, q z = q x ∧ a z ≠ a x
  · obtain ⟨z, hz, hza⟩ := hx
    rw [decide_eq_true ⟨z, hz, hza⟩]
    by_cases e : a z = a y
    · refine (decide_eq_true ⟨x, hq, ?_⟩).symm
      intro e2; exact hza (e.trans e2.symm)
    · exact (decide_eq_true ⟨z, hz.trans hq, e⟩).symm
  · rw [decide_eq_false hx]
    by_cases hy : ∃ z, q z = q y ∧ a z ≠ a y
    · exfalso
      obtain ⟨z, hz, hza⟩ := hy
      apply hx
      by_cases e : a z = a x
      · exact ⟨y, hq.symm, fun e2 => hza (e.trans e2.symm)⟩
      · exact ⟨z, hz.trans hq.symm, e⟩
    · exact (decide_eq_false hy).symm

/-- A fresh predicate: terms `T` on the old structure `S` say nothing about a
predicate `P` they do not mention; both the empty and the full expansion meet
them, and the two differ at every record. -/
theorem fresh_predicate_free {S : Type} (T : S → Prop) (s : S) (hs : T s) (x : Fin n) :
    (fun (_ : S × (Fin n → Bool)) => T s) (s, fun _ => false) ∧
    (fun (_ : S × (Fin n → Bool)) => T s) (s, fun _ => true) ∧
    (fun _ : Fin n => false) x ≠ (fun _ : Fin n => true) x :=
  ⟨hs, hs, fun h => Bool.noConfusion h⟩

end OmegaCodex.Reasoning.ReportClosure

``````

### Repo File: `fm/lean/SummarySufficiency.lean` (SHA-256: `1ecdee9262c03d2be3eb988eb2510dd57ae59a881273e02b079d46e24d66080e`)
``````lean
/-!
# Summary sufficiency across updates and phase-erasing counterexample (Milestone 10.3)

Core-only Lean 4.33 module (zero imports; exact integers, zero floats; axioms within
`propext` and `Quot.sound`).

Layer: formal distinction and operational specification of a summary-descent audit for a reasoning
or state-tracking engine.

Setting. An engine compresses a state `x : X` to a summary `s x : S`, evolves `x` by `step : X → X`,
and emits a downstream verdict `v (step x) : V`. Replacing `x` by `s x` is sound when some map
`stepV : S → V` satisfies `stepV (s x) = v (step x)` for every `x` in the declared carrier.

Main results:
1. **Exact constructive descent criterion**:
   * On any enumerated carrier `xs : List X` with `[DecidableEq S]`, a summary predictor
     `stepV : S → V` matching `v ∘ step` on `xs` exists iff `v ∘ step` is constant on the `s`-fibres
     of `xs` (`summary_descent_iff_fibre_constant`, built by list lookup with zero `Classical.choice`).
   * Boolean audit check `checkSummarySufficient` decides fibre constancy when `V` also has
     `DecidableEq` (`checkSummarySufficient_iff`).
2. **Multi-step dynamical sufficiency**:
   * If `s` commutes with `step` (`∀ x y, s x = s y → s (step x) = s (step y)`), then equal
     summaries keep equal summaries after any `k` steps (`summaryClosed_iter`) and remain sufficient
     for every readout `r ∘ s` (`summaryClosed_readout_iter`).
3. **Hadamard phase-erasing counterexample**:
   * On two-sector Gaussian-integer states `(a, b) ∈ (Int × Int) × (Int × Int)`, the sector
     magnitude summary `(a₁² + a₂², b₁² + b₂²)` identifies `(1, 0), (1, 0)` with `(1, 0), (-1, 0)`,
     yet after one `H_2` step `(a + b, a - b)` their downstream sector energies `(4, 0)` vs `(0, 4)`
     disagree (`hadamard_magnitude_summary_insufficient`). Retaining the full signed pair restores
     sufficiency (`signed_summary_sufficient`).
-/
set_option autoImplicit false

namespace OmegaCodex.Reasoning.SummarySufficiency

def iterStep {X : Type} (step : X → X) : Nat → X → X
  | 0, x => x
  | k + 1, x => step (iterStep step k x)

def FibreConstantOn {X S V : Type} (xs : List X) (s : X → S) (f : X → V) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, s x = s y → f x = f y

def lookupSummary {X S V : Type} [DecidableEq S] (xs : List X) (s : X → S) (f : X → V)
    (dflt : V) (q : S) : V :=
  match xs.find? (fun w => decide (s w = q)) with
  | some w => f w
  | none => dflt

theorem find_some_mem_and_pred {X : Type} (xs : List X) (p : X → Bool) (w : X)
    (h : xs.find? p = some w) : w ∈ xs ∧ p w = true := by
  induction xs with
  | nil => simp [List.find?] at h
  | cons x rest ih =>
    unfold List.find? at h
    cases hp : p x with
    | true =>
      rw [hp] at h
      injection h with hxw
      subst hxw
      exact ⟨List.Mem.head rest, hp⟩
    | false =>
      rw [hp] at h
      obtain ⟨hm, hpw⟩ := ih h
      exact ⟨List.Mem.tail x hm, hpw⟩

theorem find_some_of_mem {X : Type} (xs : List X) (p : X → Bool) (x : X)
    (hx : x ∈ xs) (hpx : p x = true) : ∃ w, xs.find? p = some w := by
  induction xs with
  | nil => cases hx
  | cons y rest ih =>
    unfold List.find?
    cases hpy : p y with
    | true => exact ⟨y, rfl⟩
    | false =>
      cases hx with
      | head => rw [hpx] at hpy; cases hpy
      | tail _ hxm => exact ih hxm

/-- Constructive descent equivalence on a finite carrier `xs` (zero `Classical.choice`). -/
theorem summary_descent_iff_fibre_constant {X S V : Type} [DecidableEq S]
    (xs : List X) (dflt : V) (s : X → S) (step : X → X) (v : X → V) :
    (∃ stepV : S → V, ∀ x ∈ xs, stepV (s x) = v (step x)) ↔
      FibreConstantOn xs s (fun x => v (step x)) := by
  constructor
  · rintro ⟨stepV, hV⟩ x hx y hy hxy
    dsimp only
    rw [← hV x hx, ← hV y hy, hxy]
  · intro hfc
    refine ⟨lookupSummary xs s (fun x => v (step x)) dflt, ?_⟩
    intro x hx
    unfold lookupSummary
    obtain ⟨w, hw⟩ := find_some_of_mem xs (fun z => decide (s z = s x)) x hx (decide_eq_true rfl)
    rw [hw]
    obtain ⟨hw_mem, hsw⟩ := find_some_mem_and_pred xs _ w hw
    exact hfc w hw_mem x hx (of_decide_eq_true hsw)

def checkSummarySufficient {X S V : Type} [DecidableEq S] [DecidableEq V]
    (xs : List X) (s : X → S) (step : X → X) (v : X → V) : Bool :=
  xs.all (fun x => xs.all (fun y => !(decide (s x = s y)) || decide (v (step x) = v (step y))))

theorem checkSummarySufficient_iff {X S V : Type} [DecidableEq S] [DecidableEq V]
    (xs : List X) (s : X → S) (step : X → X) (v : X → V) :
    checkSummarySufficient xs s step v = true ↔
      FibreConstantOn xs s (fun x => v (step x)) := by
  unfold checkSummarySufficient FibreConstantOn
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  constructor
  · intro h x hx y hy hs
    rcases h x hx y hy with hne | heq
    · exact absurd hs hne
    · exact heq
  · intro h x hx y hy
    by_cases hs : s x = s y
    · exact Or.inr (h x hx y hy hs)
    · exact Or.inl hs

/-! ## Multi-step summary closure -/

theorem summaryClosed_iter {X S : Type} (s : X → S) (step : X → X)
    (hclosed : ∀ x y, s x = s y → s (step x) = s (step y)) :
    ∀ (k : Nat) (x y : X), s x = s y → s (iterStep step k x) = s (iterStep step k y)
  | 0, _, _, h => h
  | k + 1, x, y, h => hclosed _ _ (summaryClosed_iter s step hclosed k x y h)

theorem summaryClosed_readout_iter {X S V : Type} (s : X → S) (step : X → X) (r : S → V)
    (hclosed : ∀ x y, s x = s y → s (step x) = s (step y))
    (k : Nat) (x y : X) (h : s x = s y) :
    r (s (iterStep step k x)) = r (s (iterStep step k y)) :=
  congrArg r (summaryClosed_iter s step hclosed k x y h)

/-! ## Hadamard phase-erasing counterexample on `ℤ[i]²` -/

abbrev GI := Int × Int
abbrev State2 := GI × GI

def gnormSq (z : GI) : Int := z.1 * z.1 + z.2 * z.2
def magSummary (st : State2) : Int × Int := (gnormSq st.1, gnormSq st.2)
def h2Step (st : State2) : State2 := ((st.1.1 + st.2.1, st.1.2 + st.2.2), (st.1.1 - st.2.1, st.1.2 - st.2.2))
def firstSectorEnergy (st : State2) : Int := gnormSq st.1

def twoInputs : List State2 := [((1, 0), (1, 0)), ((1, 0), (-1, 0))]

theorem hadamard_magnitude_summary_insufficient :
    magSummary ((1, 0), (1, 0)) = magSummary ((1, 0), (-1, 0)) ∧
    firstSectorEnergy (h2Step ((1, 0), (1, 0))) = 4 ∧
    firstSectorEnergy (h2Step ((1, 0), (-1, 0))) = 0 ∧
    checkSummarySufficient twoInputs magSummary h2Step firstSectorEnergy = false ∧
    ¬ ∃ stepV : (Int × Int) → Int,
      ∀ x ∈ twoInputs, stepV (magSummary x) = firstSectorEnergy (h2Step x) := by
  refine ⟨rfl, rfl, rfl, by decide, ?_⟩
  intro hex
  have hfc := (summary_descent_iff_fibre_constant twoInputs 0 magSummary h2Step firstSectorEnergy).mp hex
  have hchk := (checkSummarySufficient_iff twoInputs magSummary h2Step firstSectorEnergy).mpr hfc
  have hfalse : checkSummarySufficient twoInputs magSummary h2Step firstSectorEnergy = false := by decide
  rw [hfalse] at hchk
  cases hchk

theorem signed_summary_sufficient :
    checkSummarySufficient twoInputs (fun x => x) h2Step firstSectorEnergy = true := by
  decide

end OmegaCodex.Reasoning.SummarySufficiency

``````

### Repo File: `atlas/archive/100_cognitive_warfare/120_institutions_shared_warrant_and_suppression_of_correction/lean/InstitutionalCorrection.lean` (SHA-256: `7299bd41e1ad52275c11385d0b8415593186761c102c2331d324fcc179972a9a`)
``````lean
/-!
# InstitutionalCorrection (Paper 011, 2026-11-15)

Core Lean 4.35.0 formalization of multi-observer composition, shared ancestry,
coordinated false agreement, partial correspondence loss, asymmetric review
burdens, and suppression vs. retention of dissent/correction.

Serves as the structural formalization companion to sealed Paper 002 (§§6.2-6.5)
without modifying sealed files.
No Mathlib, no custom axioms, no `sorry`, no `native_decide`.
-/

set_option autoImplicit false

namespace InstitutionalCorrection

/-! ## 1. Shared ancestry adds no kernel refinement -/

def repeatReport {H R : Type} (r : H → R) : Nat → H → List R
  | 0, _ => []
  | n + 1, h => r h :: repeatReport r n h

private theorem repeatReport_succ {H R : Type} (r : H → R) (n : Nat) (h : H) :
    repeatReport r (n + 1) h = r h :: repeatReport r n h := rfl

theorem shared_ancestry_same_kernel {H R : Type} (r : H → R) :
    ∀ k : Nat, ∀ h1 h2 : H,
      repeatReport r (k + 1) h1 = repeatReport r (k + 1) h2 ↔ r h1 = r h2
  | 0, _, _ => by simp [repeatReport]
  | k + 1, h1, h2 => by
      have ih := shared_ancestry_same_kernel r k h1 h2
      rw [repeatReport_succ r (k + 1) h1, repeatReport_succ r (k + 1) h2, List.cons.injEq]
      exact ⟨fun h => h.1, fun hr => ⟨hr, ih.mpr hr⟩⟩

theorem duplicated_witnesses_cannot_resolve_split_fiber {H R B : Type}
    (r : H → R) (q : H → B) (k : Nat) (h1 h2 : H)
    (hr : r h1 = r h2) (hq : q h1 ≠ q h2) :
    ¬ ∃ g : List R → B, ∀ h : H, g (repeatReport r (k + 1) h) = q h := by
  rintro ⟨g, hg⟩
  have hRep : repeatReport r (k + 1) h1 = repeatReport r (k + 1) h2 :=
    (shared_ancestry_same_kernel r k h1 h2).mpr hr
  have e1 := hg h1
  have e2 := hg h2
  rw [hRep] at e1
  rw [e1] at e2
  exact hq e2

/-! ## 2. Coordinated false agreement: zero internal contradiction != truth -/

abbrev ObsId := Fin 3

/-- Three colluding or jointly corrupted local witnesses emitting `false`
when the actual world bit is `true`. -/
def colludingReport (_i : ObsId) (w : Bool) : Bool := !w

def pairwiseDisagreements (w : Bool) : Nat :=
  let pairs : List (ObsId × ObsId) :=
    [(⟨0, by decide⟩, ⟨1, by decide⟩),
     (⟨0, by decide⟩, ⟨2, by decide⟩),
     (⟨1, by decide⟩, ⟨2, by decide⟩)]
  pairs.foldl (fun acc p => if colludingReport p.1 w != colludingReport p.2 w then acc + 1 else acc) 0

def independentProbe (w : Bool) : Bool := w

theorem zero_internal_disagreement_with_all_wrong :
    ∀ w : Bool,
      pairwiseDisagreements w = 0 ∧
      (∀ i : ObsId, colludingReport i w ≠ w) := by
  intro w
  refine ⟨?_, ?_⟩
  · cases w <;> decide
  · intro i
    cases w <;> simp [colludingReport]

theorem external_probe_breaks_false_consensus (w : Bool) :
    ∀ i : ObsId, independentProbe w ≠ colludingReport i w := by
  intro i
  cases w <;> simp [independentProbe, colludingReport]

/-! ## 3. Composition of locally sound stages across partial correspondence -/

abbrev State4 := Fin 4

def globalTarget4 : State4 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => true

/-- Stage A's local obligation query (`parity` bit: 0,2 vs 1,3), distinct from `globalTarget4`. -/
def localTargetA (s : State4) : Bool := decide (s.1 % 2 = 1)

/-- Stage A retains parity (`0,2` vs `1,3`), which suffices for `localTargetA`. -/
def stageA : State4 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => true

/-- Stage B forwards Stage A's bit and preserves Stage A's equality (`stageB_preserves_input`). -/
def stageB (x : Bool) : Bool := x

/-- Retaining the suppressed high bit restores separability for `globalTarget4`. -/
def highBitObs (s : State4) : Bool := decide (2 ≤ s.1)

def jointStageReport (s : State4) : Bool × Bool := (stageB (stageA s), highBitObs s)

theorem local_stages_sound_yet_composed_fails_global :
    (∀ s1 s2 : State4, stageA s1 = stageA s2 → localTargetA s1 = localTargetA s2) ∧
    (∀ b1 b2 : Bool, stageB b1 = stageB b2 → b1 = b2) ∧
    (localTargetA ⟨0, by decide⟩ = localTargetA ⟨2, by decide⟩) ∧
    (stageB (stageA ⟨0, by decide⟩) = stageB (stageA ⟨2, by decide⟩) ∧
     globalTarget4 ⟨0, by decide⟩ ≠ globalTarget4 ⟨2, by decide⟩) := by
  decide

theorem joint_refinement_recovers_global :
    ∀ s1 s2 : State4, jointStageReport s1 = jointStageReport s2 → globalTarget4 s1 = globalTarget4 s2 := by
  decide

#print axioms joint_refinement_recovers_global

/-! ## 4. Asymmetric review burdens & suppression of correction vs. retained dissent -/

structure ReviewPolicy where
  incumbentThreshold : Nat
  challengerThreshold : Nat
  retainDissent : Bool
  deriving DecidableEq, Repr

def passesIncumbent (p : ReviewPolicy) (evidence : Nat) : Bool :=
  decide (evidence ≥ p.incumbentThreshold)

def passesChallenger (p : ReviewPolicy) (evidence : Nat) : Bool :=
  decide (evidence ≥ p.challengerThreshold)

theorem asymmetric_burden_blocks_matched_challenge
    (p : ReviewPolicy) (e : Nat)
    (hInc : p.incumbentThreshold ≤ e) (hChal : e < p.challengerThreshold) :
    passesIncumbent p e = true ∧ passesChallenger p e = false := by
  simp only [passesIncumbent, passesChallenger, decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨hInc, Nat.not_le_of_gt hChal⟩

def recordChallenge (retain : Bool) (archive : List Nat) (witness : Nat) : List Nat :=
  if retain then witness :: archive else archive

def reopenAvailable (archive : List Nat) (witness : Nat) : Bool :=
  archive.contains witness

theorem suppression_prevents_reopen (archive : List Nat) (w : Nat)
    (hAbsent : archive.contains w = false) :
    reopenAvailable (recordChallenge false archive w) w = false := by
  simp only [recordChallenge, reopenAvailable, Bool.false_eq_true, ↓reduceIte]
  exact hAbsent

theorem retained_dissent_enables_reopen (archive : List Nat) (w : Nat) :
    reopenAvailable (recordChallenge true archive w) w = true := by
  simp [recordChallenge, reopenAvailable]

#print axioms shared_ancestry_same_kernel
#print axioms duplicated_witnesses_cannot_resolve_split_fiber
#print axioms zero_internal_disagreement_with_all_wrong
#print axioms external_probe_breaks_false_consensus
#print axioms local_stages_sound_yet_composed_fails_global
#print axioms asymmetric_burden_blocks_matched_challenge
#print axioms suppression_prevents_reopen
#print axioms retained_dissent_enables_reopen

end InstitutionalCorrection

``````

### Repo File: `atlas/archive/100_cognitive_warfare/120_institutions_shared_warrant_and_suppression_of_correction/editions/0.2/lean4/SuppressionEdition.lean` (SHA-256: `8b48c62d371aafe332ab5efe0502dac9e0c2ca37e95c150d950e8a7474f6ea8f`)
``````lean
/-!
# SuppressionEdition (Paper 011, edition 0.2, 2026-11-15)

A correction attempt by a listed voice that has write access, and that a second
listed voice blocks, is `suppressionOfCorrection` when the attempt is appended.
The same attempt with the log bit off is not recoverable by a later observer.
The class does not read whether the incumbent claim was false. Five voices
are the indices `0` through `4`.

This module does not replace `InstitutionalCorrection.lean`. Draft 0.1 keeps
its 9 theorems. Lean 4.35.0. No Mathlib, no custom axioms, no `sorry`,
no `native_decide`.
-/

set_option autoImplicit false

namespace SuppressionEdition

inductive CorrectionClass where
  | suppressionOfCorrection
  | droppedSuppression
  | notSuppression
  deriving DecidableEq, Repr

structure Attempt where
  corrector : Nat
  blockingVoice : Nat
  writeAccess : Bool
  blocked : Bool
  logged : Bool
  payload : Nat
  contentFalse : Bool
  ts : Nat
  deriving DecidableEq, Repr

def voices : List Nat := [0, 1, 2, 3, 4]

def isListed (n : Nat) : Bool :=
  n == 0 || n == 1 || n == 2 || n == 3 || n == 4

def suppression (a : Attempt) : Bool :=
  a.writeAccess && a.blocked && isListed a.corrector && isListed a.blockingVoice

def classify (a : Attempt) : CorrectionClass :=
  if suppression a && a.logged then
    .suppressionOfCorrection
  else if suppression a then
    .droppedSuppression
  else
    .notSuppression

/-- `0` means the later observer has no payload. A stored correction uses its index `+ 1`. -/
def exposedPayload (a : Attempt) : Nat :=
  if classify a == .suppressionOfCorrection then a.payload + 1 else 0

def exampleBlocked : Attempt := ⟨1, 0, true, true, true, 2, false, 3⟩

def exampleDropped : Attempt :=
  { exampleBlocked with logged := false }

def exampleNoAccess : Attempt :=
  { exampleBlocked with writeAccess := false }

def exampleUnblocked : Attempt :=
  { exampleBlocked with blocked := false }

def exampleOutsider : Attempt :=
  { exampleBlocked with corrector := 7 }

theorem five_voices_are_listed :
    voices = [0, 1, 2, 3, 4] ∧
    isListed 0 = true ∧ isListed 1 = true ∧ isListed 2 = true ∧
    isListed 3 = true ∧ isListed 4 = true ∧ isListed 5 = false := by
  decide

theorem logged_block_is_recoverable :
    classify exampleBlocked = .suppressionOfCorrection ∧
    exposedPayload exampleBlocked = 3 := by
  decide

theorem dropped_block_is_not_recoverable :
    classify exampleDropped = .droppedSuppression ∧
    exposedPayload exampleDropped = 0 := by
  decide

theorem later_observer_payload_is_none_when_dropped :
    exposedPayload exampleDropped = 0 := by
  decide

theorem missing_write_access_is_not_suppression :
    classify exampleNoAccess = .notSuppression := by
  decide

theorem unblocked_writer_is_not_suppression :
    classify exampleUnblocked = .notSuppression := by
  decide

theorem outsider_is_not_suppression :
    classify exampleOutsider = .notSuppression := by
  decide

theorem suppression_is_distinct_from_other_failure_names :
    classify exampleBlocked = .suppressionOfCorrection ∧
    classify exampleBlocked ≠ .droppedSuppression ∧
    classify exampleBlocked ≠ .notSuppression := by
  decide

def classAt (payload : Nat) (contentFalse : Bool) : CorrectionClass :=
  classify { exampleBlocked with payload := payload, contentFalse := contentFalse }

/-- Frankfurtian indifference: the class does not read the content-false bit or the payload. -/
theorem payload_does_not_change_suppression_class :
    classAt 0 false = .suppressionOfCorrection ∧
    classAt 0 true = .suppressionOfCorrection ∧
    classAt 1 false = .suppressionOfCorrection ∧
    classAt 1 true = .suppressionOfCorrection ∧
    classAt 2 false = .suppressionOfCorrection ∧
    classAt 2 true = .suppressionOfCorrection ∧
    classAt 3 false = .suppressionOfCorrection ∧
    classAt 3 true = .suppressionOfCorrection := by
  decide

theorem frankfurt_block_needs_no_false_content :
    exampleBlocked.contentFalse = false ∧
    classify exampleBlocked = .suppressionOfCorrection := by
  decide

#print axioms five_voices_are_listed
#print axioms logged_block_is_recoverable
#print axioms dropped_block_is_not_recoverable
#print axioms later_observer_payload_is_none_when_dropped
#print axioms missing_write_access_is_not_suppression
#print axioms unblocked_writer_is_not_suppression
#print axioms outsider_is_not_suppression
#print axioms suppression_is_distinct_from_other_failure_names
#print axioms payload_does_not_change_suppression_class
#print axioms frankfurt_block_needs_no_false_content

end SuppressionEdition

``````