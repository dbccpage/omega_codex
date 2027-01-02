# Two Ships Walk IV — Consolidated Expedition Assessment (2027-01-01)

**Route:** connector-only consolidation (GitHub connector reads and
pushes; no local clone used). **Base:** main
`2ab790b60464d1d44b3f6548f27a89e7e81846bc` at first read; main then
moved to `2125cb2783e562b991592b7f721e6e21c87db5fc` (#2028 merged)
during the pass — every target file was re-fetched at the new head
and verified byte-identical to the copies edited, and the branch is
created from `2125cb27`. **AuthorityEffect: None.**
**Status of the review that commissioned this pass:** its central
verdict is **partially refuted** — see §2.

## 1. What was read and replayed

Read in full via the connector, byte-size-matched against the tree at
the base above: `prompt.md`, `plan.json`, `plan_hy4.json`, both
expedition summaries, all 12 rounds' `prompt.txt` / `response.md` /
`record.json` / `usage.json`, all 12 `raw.json` files, and both source
ledgers (`live-ledger.jsonl`, 1,021,465 bytes; `live-ledger-hy4.jsonl`,
540,444 bytes). Source ledger SHA-256 values as recorded in the
summaries: original `e3056cc5e1e437f66a1ad13b12c401e28cc201246503f5bb5ec99cd565b90623`,
HY4 `d7ada4c4cb92fea2f2ffce803c75cfd49ffa7b85cb1debc3eafa8668c81658b6`.

**Submitted checkers:** the walk delivered no runnable checker files.
Its host checks were JSON payload evaluations in the rounds'
`record.json` (original expedition: 6 checked, 2 refused, 1
unverified, 1 not run; HY4: 2 not run, both rounds malformed). The
payloads' numerical claims were replayed independently in the
consolidation checker (§3); no authority is carried from the payloads.
The walk's own deliverables (`derivation.md`, `transport_check.py`,
`receipt.md`) were never produced; this consolidation supplies the
checker and the paper registration instead.

## 2. The t-definition audit — the headline

The review left one question UNVERIFIED: whether the compensator law
`t' = Λt − O` follows from the original definition of `t` in Lemma
2.2, or is additional structure.

**Answer: it FOLLOWS.** Lemma 2.2 is stated in the estate in exactly
one place, the walk's `prompt.md` (PR #2004, from PR #1990 finding
R-13), and it defines `t_a := Σ_c f_ac^c` — the trace of the frame's
own structure functions — in both frames, with
`D_a := v_a + ½(div v_a + t_a)`. Contracting the frame-change bracket
formula (all derivative-of-Λ terms displayed in ANA-200 §TS-IV.2)
gives `t'_a = Σ_b Λ_a^b t_b + J_a − R_a = Σ_b Λ_a^b t_b − O_a`
identically. The walk's own TR-001 record contains this contraction
and the correct witness value `t'_1 = 2`.

Every refuting round (TR-002, TR-003, TR-004, TR-006, TR-010, both
HY4 rounds) obtains its counterexample only by imposing `t' = 0`
(or `t' = Λt`) in the primed frame — values the definition does not
give (shear: defined `t'_1 = −1`). TR-006 additionally uses a third,
incompatible operator reading (`D_a = v_a + t_a`). Consequently:

- The review's headline — "the proposed covariance identity is not
  established by its stated hypotheses" — is **REFUTED** for the
  lemma as stated in `prompt.md`. Lemma 2.2 is reinstated (ANA-200
  §TS-IV.2), with the structure-trace hypothesis made explicit.
- The review's negative result about the **ordinary lift** is
  **CONFIRMED and strengthened**: exact defect `(s/2) O_a ψ`,
  iff-condition `O_a = 0`, shear counterexample — all verified.
- The review's two new deductions (exact residual; composition law
  `O(MΛ;v) = O(M;Λv) + M O(Λ;v)` and `T_M ∘ T_Λ = T_{MΛ}`) are
  **CONFIRMED** by independent exact computation (§3).

## 3. Independent verification (consolidation checker)

Delivered: `atlas/ANA-200-SR-GR/code/python/frame_transport_check.py`.
Exact SymPy only (no floats), generic `ψ` as an unspecified symbolic
function, everything computed from first definitions (frame brackets,
structure functions extracted by frame inversion, chart divergence).
**49/49 checks pass, exit 0. Python 3.12.3, SymPy 1.12** (the walk
itself recorded no interpreter/SymPy versions — it produced no
runnable checker — so there is no version difference to report
against the walk; the estate's neighbouring checker
`ANA-301/code/verify_multidim_obstruction.py` receipts are from the
same Python 3.12.3 / SymPy 1.12 environment).

Coverage: constant Λ (O = 0); determinant-one shear; off-diagonal
Λ with det > 0 and det < 0; diagonal regression `diag(1, 1+xy)`
(including the nonzero `t'_1 = y/(1+xy)` term); reflection (det −1);
successive noncommuting frames (composition + affine repair);
TR-001 witness replay (t₁ = 1, defined t′₁ = 2, ordinary defect
−½ at (0,0)); TR-006 replay (imposed-t′ residual −2 at (1,0)
confirmed; defined t′₁ = 2 repairs it); nonintegrable diagonal
(mixed-partial mismatch `y`); Mutation 1 (signed determinant, caught — reciprocal test plus a
direct half-density-factor test at `det Λ = −1`: `|det Λ|^{-1/2} = 1`
vs signed `(det Λ)^{-1/2} = −i`, principal complex square root; the
real half-density convention, not a universal ban on complex
factors); Mutation 2 (dropped frame-derivative term, caught);
arbitrary prescribed `t̃'` residual formula.

**For the operational (Omega Engine) integration effort:** the
checker is the executable receipt for everything in this assessment.
Repo path: `atlas/ANA-200-SR-GR/code/python/frame_transport_check.py`.
It computes, from first definitions, the frame-transport obstruction
`O_a = R_a − J_a`, the defined `t′` law, both Lemma 2.2 identities,
the ordinary-lift and prescribed-compensator residuals, and the
composition law, over the frame classes listed above, and asserts
both mutations are caught. Run it with
`python3 code/python/frame_transport_check.py` from
`atlas/ANA-200-SR-GR/`; exit 0 iff all checks pass (currently
49/49, Python 3.12.3 / SymPy 1.12). No separate execution framework
exists or is needed to find it: it is registered at ANA-200 ledger
`TS-IV-01`–`TS-IV-10` and cross-referenced at ANA-300 `TFQM-93`.

## 4. Evidence classes, separated

- **PROVED** (written proof in ANA-200 §TS-IV; checked as itemized):
  corrected Lemma 2.2; the t′ law from the definition; ordinary-lift
  residual and iff; prescribed-compensator criterion; composition
  law and repair composition; frame ≠ Jacobian (diag example).
- **CHECKED** (exact computation, checker above): every identity
  above on the listed frame classes, for generic ψ; shear numbers;
  TR-001/TR-006 replays; both mutations caught.
- **REFUTED**: the review's headline as applied to the lemma as
  stated; "det-one ⇒ ordinary covariance"; "frame field ⇒ Jacobian".
- **ASSUMED**: nothing beyond the lemma's stated hypotheses (one
  chart; the frame smooth, pointwise linearly independent and
  involutive, with uniquely defined structure functions; smooth
  invertible Λ(q); fixed local volume form). No extension to
  redundant constraint generators or non-involutive distributions
  is assumed or claimed.
- **OPEN**: Lemma 2.3 (Λ(q,p), star products); the Lean build of
  `FrameTransport.lean` (drafted, core-only, no sorry/axiom/admit —
  **not run** on this route, no receipt claimed); the PO-000
  (ANA-021) cross-reference row (owed; that ledger is under the DAG
  Sprint 4 census regime and was not edited here).
- **CONJECTURE**: none asserted.

No claim is made deriving quantum mechanics, general relativity, or
spacetime from these results. The counterexample of §TS-IV.3 refutes
covariance of the ordinary lift only; it does not refute the
corrected density construction.

## 5. Integration map

| Destination | What landed |
|---|---|
| ANA-200-SR-GR (canonical) | Paper §TS-IV (audit verdict, corrected lemma, exact defect, composition, frame≠coordinate, evidence, round disposition, downstream audit); ledger claims `TS-IV-01`–`TS-IV-10`; checker `code/python/frame_transport_check.py`; Lean draft `lean4/FrameTransport.lean` (build owed) |
| ANA-300-TFQM | Ledger `TFQM-93` (cross-reference). No TFQM claim depends on Lemma 2.2; its frame changes are finite algebraic transports. The matching §6.2 bullet in ANA-300 `paper.md` is **owed**: open PR #2031 (`arlo/ana301-postmerge-reconcile`, base 2125cb27) edits that exact bullet, so this pass does not touch ANA-300 `paper.md` |
| ANA-301 | Dependency audit recorded in the Markdown claim ledger: **no dependency found**; CAW rows unaffected |
| ANA-004-SYMBOLGAME | Candidate operads `SG-W4-OP-01`–`05` and antibodies `SG-W4-01`–`06` registered locally; **not** promoted to ANA-000's `FOP`/`FAB` registers (promotion is a separate dedup pass by that register's own rule) |
| ANA-021-PROJ-OBS | The review's "ANA-008-PROJ-OBS" does not exist in the current tree; the projection-obstruction paper is ANA-021. General defect/composition content is registered at ANA-200 §TS-IV.3–4; a PO-000 ledger cross-reference row is owed, not done (see §4, OPEN) |
| SG0 (this folder) | This assessment. Original receipts, ledgers, and round artifacts are unchanged |

## 6. Round disposition

As tabulated in ANA-200 §TS-IV.7: TR-001 keep (contains the correct
contraction); TR-002 keep (ordinary-lift separation); TR-003 keep
mathematics (host check refused, replayed); TR-004 consolidate with
TR-002; TR-005 keep (regression + nonintegrability); TR-006 keep as
operator-convention antibody; TR-007, TR-008 keep as mutation
regression tests; TR-009 archive (fences/ledger proposal only);
TR-010 keep as audit; HY4-001/002 archive (malformed, read, no
authority — they repeat the imposed-t′ reading and add no new
mathematics).

## 7. Expedition accounting (as recorded by the walk)

Original: 10 calls, $0.026788 recorded. HY4: 2 calls, $0.171580
recorded, 0 schema-valid answers — 86.5% of the combined spend for no
verified output. Combined recorded cost $0.198368. AuthorityEffect:
None. The usable mathematics came from the original expedition —
principally TR-001, which contained the derivation the later rounds
argued against under changed operator readings.
