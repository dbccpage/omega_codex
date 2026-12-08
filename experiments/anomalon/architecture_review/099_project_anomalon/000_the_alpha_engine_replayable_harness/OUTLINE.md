# The Alpha Engine — paper outline (frame)

**Superseded as the working draft by `paper.md` (v0.1).** This outline
is kept as the earlier section skeleton. Where the two disagree,
`paper.md` and `paper_claim_ledger.md` govern.

`AuthorityEffect: None.` Section skeleton + claim→evidence spine, in the
repository's ledgered style. Every `AE-*` claim below must, in the finished
paper, name its evidence (a gate script, an artifact, a Lean theorem, or a
worked example from papers 1…N−1) and its **grade** and **falsifier** — or be
downgraded. Empty `→ evidence:` slots are the work that "being last" buys time
to fill.

**Tentative title:** *The Alpha Engine: An Agent Harness That Tolerates No
Vacuity.*
**Alt subtitle:** *Binding every claim to graded, machine-checkable evidence,
and every check to a proof that it bites.*

---

## Abstract (sketch)

Large agentic systems fail not by being unable to act but by being unable to
tell the truth about what they did — a run is reported as a law, a hash as a
proof, a plausible sketch as a theorem. We describe the Alpha Engine, an agent
harness built on a single discipline: no claim leaves the system without being
bound to machine-checkable evidence at a declared **grade**, and no check earns
trust without being **proven to fail on the defect it exists to catch**. We give
the engine's four grades, its two anti-rot invariants, and its receipt/proof
separation; we describe the mechanisms that enforce them — a claim ledger, a
family of gates each with an injection record, a read-only custody chain, and a
refusal discipline — and we exhibit the engine's own output as evidence: a blind
formal derivation whose entire claim set is ledgered, whose formal core is
machine-checked within a two-axiom boundary, and whose failures are reported at
their exact scope rather than hidden. The engine's value is measured not by what
it proves but by what it *refuses to overclaim*.

---

## Section skeleton

### 1. The problem: agent output you cannot audit
- 1.1 The failure modes — category inflation (run → law), receipt-as-proof,
  plausible-sketch-as-theorem, silent scope drift, vacuous gates.
- 1.2 Why "more capable" does not fix it; capability without an evidence
  contract amplifies the failure.
- 1.3 Contribution & non-goals. *This is a methodology, not a benchmark; the
  private Omega Engine is out of scope by declaration.*
- `AE-PROBLEM` (grade: Representation) → evidence: the taxonomy itself, worked
  against real incidents in papers 1…N−1's change logs.

### 2. Grades, not vibes
- 2.1 The four grades: Representation / Derivation / Recovery / Prediction, with
  the burden of each.
- 2.2 The grade is part of the claim; the ledger stores it; a mismatch is a bug.
- `AE-GRADES` (grade: Derivation) → evidence: `paper_claim_ledger.md` schema
  (class field), `ci/check_ledger_evidence.py`. Falsifier: a claim used at a
  higher grade than its evidence supports that no gate flags.

### 3. The two anti-rot invariants
- 3.1 No classical shortcut — axioms ⊆ `{propext, Quot.sound}`; no `mathlib`;
  no `Classical.choice`; non-constructive principles priced and segregated.
- 3.2 No answer by fiat — endogenous computation; unrepresented information is
  an obstruction, not a guess.
- `AE-AXIOM-BOUND` (grade: Derivation) → evidence: `ci/check_lean_audit.py`, the
  `#print axioms` roll-call, `lean4/ParkedAudit.lean`, the injection that a
  `Classical.em` theorem is caught. Falsifier: a reachable theorem outside the
  boundary that the audit passes.
- `AE-NO-FIAT` (grade: Derivation) → evidence: the partial-Decide custody
  verifier's `NO_PANEL_DERIVED_INPUT` family; the "proof-cost" refusals across
  the demand/OB-1 trees. Falsifier: a price or selection that reads a host
  oracle undetected.

### 4. Receipts are not proofs — the injection standard
- 4.1 What a receipt attests (bytes a command printed) vs. what it does not (a
  mathematical payload).
- 4.2 A gate is proven by *biting*: seed the exact defect, observe the named
  failure, revert, observe recovery. Green-before-and-after is not a proof.
- `AE-INJECTION` (grade: Derivation) → evidence: the CLAUDE.md injection table
  (each gate, its seeded defect, its observed failure). Falsifier: a gate with
  no injection that is nonetheless relied on.

### 5. The mechanisms
- 5.1 **The claim ledger** — `CL-*` IDs; each names Python evidence (artifact
  key/test), Lean theorem(s), source classification, falsifier; the evidence
  gate checks that names *resolve*, never that wording matches proof.
- 5.2 **The gate families** — the twelve; each a checker + an injection record;
  freshness enforced so a stale input cannot pass.
- 5.3 **The custody chain** — read-only consumption under Git-blob / SHA-256
  pins; edits cascade repins; the seal is opened only by the author.
- 5.4 **Refusal discipline** — record the failure at its exact scope; never
  alter the comparison class retrospectively; guarded words (`forced`,
  `minimal`, `canonical`, `universal`, `complete`) only with proof or scope.
- 5.5 **Independence** — flagship claims need a second implementation; two
  wrappers around one enumerator are not verification.
- `AE-LEDGER`, `AE-GATES`, `AE-CUSTODY`, `AE-REFUSAL`, `AE-INDEP`
  (grade: Derivation/Representation) → evidence: the `ci/` scripts, the
  research-tree `SOURCE_MANIFEST.json` pins, the change-log narrowings.

### 6. The engine at work — its own output as evidence
- 6.1 What the engine produced (headline census): the blind derivation; ~75
  machine-checked Lean modules within the two-axiom boundary; ~140 ledgered
  claims; ~48 byte-deterministic artifacts; 12 gates each with an injection;
  46 read-only research trees under pinned custody. *(Verify every count
  against `main` at write time — do not ship a stale number; cf. the README
  drift the series itself caught.)*
- 6.2 The honest failures: OB-1's instance channel still OPEN; falsified
  predictions (e.g. a reach prediction, a balance rung) reported, not buried;
  blindness-attestation narrowed rather than claimed.
- `AE-OUTPUT` (grade: Recovery, against the engine's own pre-registered
  standards) → evidence: papers 1…N−1 and their ledgers. Falsifier: a headline
  count or clean claim in this section that its cited artifact contradicts.

### 7. Limits, threat model, and what the engine does not give you
- 7.1 A gate proves a receipt, not a payload; a perfect pin of the wrong set is
  still the wrong set; injection shows a residual is live, not that it is closed.
- 7.2 The human cost — verification is paid in one person's hours (CODA cost
  ceiling); the engine reduces but does not remove it.
- 7.3 What is out of scope: the private Omega Engine; general decidability;
  deriving every historical accident.
- `AE-LIMITS` (grade: Representation) → evidence: the "What the gates do NOT
  prove" register (already drafted in Paper 1 / the repo README).

### 8. Related work & positioning
- Proof-carrying code, verified compilers, claim/evidence provenance, agent
  evals — and why an *evidence contract enforced by biting gates* is the
  distinguishing move. *(Mine at write time; keep external citation to this
  paper's own reference section, which the giveaway paper is permitted.)*

### 9. Conclusion — the free gift, and the boundary kept private
- The methodology is offered in full; Omega stays private; Alpha is the best
  engine the Cosmos can make public.

---

## Open decisions to settle before publish

- The exact **Alpha/Omega boundary**: what of the working harness is giveaway
  vs. withheld. (Author's call.)
- **License** for `code/`.
- Whether §6's evidence base cites **published** papers 2…(N−1) or the repo
  directly if Alpha publishes first.
- Final **title**.
