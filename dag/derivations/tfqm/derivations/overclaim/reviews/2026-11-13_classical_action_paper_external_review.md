# External review of the classical-action paper and its evidence

AuthorityEffect: None.

Review base: `a6bd056c9c251475b320b058c59959a61b01378f`, which includes merge `ee2d98413891643c74ac3a9fac3b7db8b59fe8f7`. Line numbers below refer to this base. Findings were written before repairs. No DAG status is promoted by this review. The letter remains a draft and has not been sent.

## Findings recorded before repairs

### F01 — P1: harmonicity is imposed on a general stationary eigenwave without establishing the classical premise

Location: `atlas/classical_action_waves/classical_action_waves.md:227`; `note_to_the_authors.md:65`; TFQ-2637 statement.

The conditional criterion is correct when the original-coordinate classical Hamilton–Jacobi residual H vanishes. A fixed-energy transformation need not give that premise for the polar phase of an eigenfunction. Asking the authors to prove harmonicity of a general mapped eigenfunction therefore tests a stronger assertion than their fixed-energy equivalence. Concrete counterexample to that inference: the oscillator ground state has a = exp(-m omega x^2/(2 hbar)), phi = -hbar omega t/2, V = m omega^2 x^2/2. It satisfies C = S = 0, H = V - hbar omega/2, Q = hbar omega/2 - V, and a''/a = m^2 omega^2 x^2/hbar^2 - m omega/hbar, which is not identically zero. Fix: keep H = 0 explicitly on classical branches; use H + Q = 0 for general stationary eigenwaves; ask for the exact transformed operator, measure and domain identity. Add an independent symbolic witness. Certainty: definite logical scope error; the complete Duru–Kleinert construction is not adjudicated here.

### F02 — P1: the note promises anonymous access to private evidence

Location: `atlas/classical_action_waves/note_to_the_authors.md:11,81`.

The repository is private according to the repository metadata, agreeing with the anonymous 404 reported in the review request. A commit link is a provenance pin, not anonymous access. Fix: offer proofs, computations and reproduction instructions on request; state the access limitation in the companion. Do not publish an archive. Certainty: definite at review time.

### F03 — P2: receipt checking accepts an absent receipt represented by false-valued JSON

Location: `evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py`, line 233, the `if recorded:` branch.

JSON `{}`, `[]`, `null`, `false` or `0` skips every comparison, leaves the problem list empty and returns success. A true-valued non-object can instead raise an unhandled exception. Thus current=true need not bind any script bytes or output. Fix: require an object, compare required identity and result fields unconditionally, and refuse a failing fresh report independently of receipt shape. Test false-valued JSON, non-object JSON, missing or altered identity/result fields, unreadable input and a genuine receipt through the command entry point. Certainty: definite from the control flow; regression execution is recorded below after repair.

### F04 — P2: real-function hypotheses and nonzero quantifiers are incomplete

Location: `atlas/classical_action_waves/classical_action_waves.md:25,39,49,83,85,114,130`; note sections 1 and 3.

The reader needs positive real m and hbar, positive rho, real phase and potential, suitable derivatives, and a declared domain. “In the setting of Theorem A” can import H = 0 into Theorem B, although B replaces that equation. The Gaussian residual vanishes at x = plus or minus sqrt(2) sigma; it is not identically zero, not nonzero at every point. The ring nonzero theorem additionally uses units, the coordinate derivative and 2 != 0; invertibility of G alone is insufficient. Fix: state analytic hypotheses once, distinguish the supplied function interpretation from proved ring identities, explain doubled residuals and division by 2 in the companion, restate B without the classical equation, and give the nonzero witness at x = 0. Certainty: definite omissions/ambiguity, not a failed Lean proof.

### F05 — P2: the action functional and variation sign are unspecified

Location: `atlas/classical_action_waves/classical_action_waves.md:132-138`.

The displayed spatial integral U is an energy term. “Add U to the classical action” omits the time integral, the density/phase action, its sign convention and boundary hypotheses. Fix: write A = integral dt dx [rho(phi_t + |grad phi|^2/(2m) + V) + k|grad rho|^2/rho], with compactly supported variations or vanishing boundary terms. Then delta A/delta phi = -C and delta A/delta rho = H + Q when k = hbar^2/(8m). The checked algebra is conditional; integration by parts remains supplied. Certainty: definite specification gap.

### F06 — P2: finite quotient statements exceed the integer theorem and omit denominators

Location: `atlas/classical_action_waves/classical_action_waves.md:146-190`; companion finite-Fisher rows.

The pinned Lean module proves cross-multiplied integer polynomial identities. Quotients additionally require nonzero denominators and an embedding into a field. For a=1,b=-1 the midpoint denominator is zero; for a=0 the forward quotient is undefined, while the integer identities remain true. A first-order coefficient ratio is not a finite increment ratio and does not prove a derivative for every positive rational density. Fix: give a finite sum and interior index bounds; separate integer identities from positive rational quotient interpretations; explain coefficient extraction along rho(e)=(a+e)^2. Keep the pending cross-multiplied request and convergence item open. Certainty: definite statement/proof mismatch.

### F07 — P2: example conclusions exceed the local calculations

Location: `atlas/classical_action_waves/classical_action_waves.md:13,61-73,107-108`; note section 4.

The 1/r amplitude is for a stationary outgoing radial wave in three dimensions, not the usual time-dependent free point-source kernel (whose amplitude scales as t^(-3/2)). Amplitudes alone do not specify solutions: phase, potential and nonsingular domain matter. Local residual checks do not establish boundary conditions or a propagator. Relativistic equations are said to inherit a missing term although they were not checked. Fix: identify the checked branches and domains, remove the blanket verdict, and state exactly which later constructions have no verdict. Acknowledge that the reply extracts oscillator eigenfunctions from its kernel expansion rather than alleging circular import. Certainty: definite scope/classification errors; no independent verdict on the relativistic or hydrogen derivations.

### F08 — P2: the four questions are repetitive or combine distinct obligations

Location: `atlas/classical_action_waves/note_to_the_authors.md:63-66`.

The September reply already acknowledges the harmonicity assumption and separates kernels from superposed waves. Question 1 asks for that acknowledgment again. Question 2 bundles potential classification and a transformation which the authors say is not their route. Question 3 has F01's missing premise. Fix: acknowledge the reply and ask four single requests: the corrected lemma's admissible initial data; the stated potential class for classical kernels; the fixed-energy operator identity; the propagator theorem with its hypotheses. Move secondary example disputes to the reader paper to shorten the letter. Certainty: definite editorial and logical improvements, not evidence against Theorem 3.2.

### F09 — P2: a representative mode calculation is presented as the general reflection result

Location: `atlas/classical_action_waves/classical_action_waves.md:103`; `references.md` reflection row; `evidence/classical_action_wave/checks/classical_action_wave_check.py`, substitution `ksub = {k_: 1}`.

The symbolic receipt checks k=1. The reader's k-dependent statement is general. Fix: mark the computation as k=1 and supply the elementary exponential factorization for any positive integer k, using exp(2 pi i k)=1. Do not promote the computed scope to all modes. Certainty: definite evidence-label mismatch; the general identity itself is correct.

### F10 — P2: nonconstant time rescaling is treated as sufficient for a nonzero Laplacian in supporting records

Location: `dag/derivations/20_continuum_interface/tfq_2636_caw_source_exchange_2026.md`, line 15; the corresponding discussion in TFQ-2622 and their DAG copies.

The identity Lap R(T) = R''(T)|grad T|^2 + R'(T)Lap T is correct. Nonzero grad T alone does not imply a nonzero result: T=x and R(T)=T give zero. Fix: say nonzero in general, not forced to be nonzero; give the actual conditions. Keep this calculation distinct from fixed-energy operator equivalence. Certainty: definite quantifier correction.

### F11 — P2: the graph census does not name the counted objects

Location: `atlas/classical_action_waves/classical_action_waves.md:212`.

The count 144 is of connected asymmetric simple graphs on seven vertices up to isomorphism, not all labelled graphs. The corresponding labelled count is 725760=144*7!. Fix: state connectedness, the simple-graph convention and isomorphism classes; distinguish the bounded census from the all-size conditional graph theorem. Certainty: definite missing scope.

### F12 — P3: rhetorical and unverified side claims weaken an otherwise checkable argument

Location: `atlas/classical_action_waves/classical_action_waves.md:51,91,208,218,260`.

The closing description identifies harmonicity with absence of curvature; a(x,y)=1+x^2-y^2 is locally positive and harmonic but has nonzero second derivatives. Other slogans and the unevaluated interpretation comparisons add no checked conclusion. Fix: use Laplacian zero literally, remove rhetorical analogies and unexamined comparisons, and distinguish normalizing a classical density from deriving a measurement rule. Certainty: definite wording/scope defects.

### F13 — P2: the full Rust replay rejects valid local dependencies on Windows

Location: `code/rust/src/least_action_replay/lib.rs`, line 1843 (lines 1843–1848).

Before source repairs, the full replay compiled and passed all six Lean rows, then refused all three Rust packages: Cargo reported C:/.../governance/Cargo.toml while locate_root produced the Windows canonical path with its verbatim prefix. Canonicalizing only the root cannot make the dependency path comparable. Fix: compare canonical forms of both existing paths, retaining repository containment checks and the lexical fixture fallback for absent synthetic directories. Add a real-directory regression for canonical root versus ordinary metadata paths and a rejection control for an external dependency. Certainty: reproduced on the unchanged base; this is a replay portability failure, not a mathematical failure. The harness test suite also had an unguarded use of Unix-only fake-tool helpers in the undeclared-include regression (base lines 4777-4783), preventing Windows test compilation. Restrict only the shell-based run assertions to Unix; retain the receipt check assertions on every platform.

### F14 — P2: replay documentation promises Unix process-group cleanup on every platform

Location: `code/rust/src/least_action_replay/lib.rs`, line 49; `evidence/least_action/README.md`, line 130; current replay contract's process lifecycle clauses.

The module and README say every child has its own process group and the whole group is killed. The implementation only creates that group under cfg(unix); on Windows isolate_group is a no-op and child.kill targets the direct child. A descendant can therefore survive even without creating a new session. Fix: qualify the group-cleanup claim as Unix-specific, state that Windows only requests direct-child termination, and retain the output-read timeout and the trusted-tool boundary. Narrow the current contract and assessment, preserving earlier history. No Windows descendant-cleanup implementation or adversarial process test is claimed. Certainty: definite source/claim mismatch; the mathematical checks are unaffected.

## Source and verification boundaries

The supplied arXiv attribution needs correction: 2405.06328 is the authors' original preprint; 2605.02621 and 2606.05197 are Vattay's comments; 2605.20443 is the authors' reply. The September reply version 5 was read, including its fixed-energy distinction. A later follow-up, 2609.14480, now has an October revision using a modified Hamilton–Jacobi equation; this review does not claim to refute that later construction. The published DOI is 10.1098/rspa.2025.0413. Access and edition limits are recorded with the final validation below.

The Gaussian defeats the broad printed branchwise assertion with freely prescribed normalized density and fixed initial momentum. The later restriction to distributional kernels is a different premise; it does not assert that every normalized single-branch ensemble is exact. Theorem 3.2 is not refuted here. Lean proves algebra over supplied derivations and units, not the existence of the intended real-function model, integrals, normalization, boundary conditions, or propagator uniqueness. Historical contract hashes remain historical; they are not silently renewed assessments.

## Repair and validation record

All fourteen findings are repaired. None required changing a Lean statement or raising a DAG status.

| Finding | Severity | Repair and status |
| --- | --- | --- |
| F01 | P1 | Fixed: stationary eigenwaves use H+Q=0; the classical premise stays explicit; exact oscillator witness added. |
| F02 | P1 | Fixed: the note offers evidence on request; the companion states private access. |
| F03 | P2 | Fixed: receipt shape, identity fields and successful fresh results are mandatory; refusal regressions pass. |
| F04 | P2 | Fixed: real-function assumptions, division, units and nonzero quantifiers are explicit. |
| F05 | P2 | Fixed: the time-integrated action, variation signs and boundary assumptions are stated. |
| F06 | P2 | Fixed: integer identities, coefficient ratios and finite quotients are separated; sign and finite-move witnesses added. |
| F07 | P2 | Fixed: branches have phases, potentials and domains; stationary radial and propagator claims are separated; unassessed claims narrowed. |
| F08 | P2 | Fixed: the shorter note acknowledges the reply and asks four distinct questions. |
| F09 | P2 | Fixed: k=1 computation is distinguished from the elementary all-integer-k factorization. |
| F10 | P2 | Fixed: the chain rule is retained without the false nonzero implication; owning DAG copies synchronized. |
| F11 | P2 | Fixed: the census counts connected asymmetric simple graphs up to isomorphism, separately from labelled graphs. |
| F12 | P3 | Fixed: rhetorical comparisons removed; harmonicity is stated as zero Laplacian. |
| F13 | P2 | Fixed: canonical dependency paths work on Windows, external paths are refused, and Unix test helpers are correctly guarded. |
| F14 | P2 | Fixed: process-group cleanup is qualified as Unix-specific; Windows descendant cleanup is not claimed. |

### Current evidence and scope

The final local environment was Python 3.14, SymPy 1.14.0, Lean 4.35.0 and Rust/Cargo 1.99.0 on Windows. The full classical-action replay passed 9 theorem anchors and 27 exact symbolic checks. The separate Gaussian receipt was regenerated with 16 checks: the original 13 plus the stationary eigenwave, finite-increment ratio and sign witnesses. Its hash explicitly normalizes CRLF to LF; it is not an assertion that two different line-ending byte sequences are identical.

The six-row least-action Lean replay compiled the declared modules and audited their anchors with only propext, Classical.choice and Quot.sound. The Rust replay passed the classical-action engine's 95 default and 2 ignored tests, graph engine's 27 default and 1 ignored tests, and Fisher engine's 33 default and 2 ignored tests. The unchanged base passed the Lean half but failed the Rust half on Windows path comparison; the repaired half completed. These receipts report the declared tests, not an independent implementation of their expected outputs.

The final replay library passes 84 Windows unit tests. Two selected compiled faults in the new path boundary were killed: comparing only one canonical path and accepting an external canonical directory. Counts are killed 2, survived 0, equivalent 0, invalid 0, inconclusive 0, unrun 0. The original bytes were restored; subsequent edits only clarified platform-specific documentation, and all 84 tests passed again. Exact hashes and limitations are in `evidence/least_action/replay_portability_tests.txt`. A successor L4D assessment binds the final library and its evidence; previous histories are preserved. The two scoped contract checks and the local governance floor pass for the one governed changed source.

The symbolic regression suites pass 36 tests, including missing/false-valued/non-object receipts, altered identity fields, boolean-versus-integer result substitution, a matching failed report, and a valid receipt. The existing input-binding tests remain distinct. Independent example-branch and Fisher-variation scripts both print PASS. The atlas location verifier and its five regression tests also pass.

The pinned finite-Fisher source, receipt and checker were fetched without modifying that repository and their SHA-256 values matched the companion. Its exact checker was rerun: 1080 rings, 5994 coefficient sites and 29970 amplitude moves, zero reported identity failures, and the two alternative coefficient sums each agreeing at 666 sites. The 26-theorem Lean 4.33.0 receipt was inspected as historical evidence; that compiler was not installed, so no fresh 4.33.0 build is claimed.

The source review compared the printed branch premises, the September kernel/eigenwave distinction, conditional ring theorems, exact symbolic computations, Rust production arithmetic and witness paths, replay admission and binding paths, and the CAW/VAR records. It is not an exhaustive independent audit of every test helper, compiler, library dependency or outside paper.

### Required local checks

All commands below exited zero. The literal last lines are retained; a successful scanner may still list findings. No workflow was dispatched.

| Check (from the repository root unless indicated) | Exit | Last output line |
| --- | --- | --- |
| `python -I -X utf8 evidence/classical_action_wave/verify.py --check` | 0 | `{"current": true, "problems": []}` |
| `python -I -X utf8 evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py --check-receipt evidence/classical_action_wave/gaussian_normalised_counterexample_receipt.json` | 0 | `{"current": true, "problems": []}` |
| `python -I -X utf8 dag/derivations/implementation/validate_derivation_dag.py --repo-root .` | 0 | `nodes=1026 routes=1034 records=1078 failures=0` |
| `python -I -X utf8 dag/derivations/implementation/tools/render_dag_views.py --check` | 0 | `views match derivation_dag.json` |
| `python -I -X utf8 dag/derivations/implementation/evidence/build_evidence.py --check` | 0 | `evidence map current` |
| `python -I -X utf8 verification/source_digest.py --check` | 0 | `source digest: 4c50b47687939a8df55bc4c8f9e4d206010ff8866577c49a130150fc3a37dce5 (1791 files) (matches verification/source_digest.txt)` |
| `python -I -X utf8 scripts/overclaim_scan.py --check` | 0 | `overclaim_scan: scope=whole checkout; HIGH=0 MEDIUM=15 LOW=417` |
| `python -I -X utf8 scripts/build_readme_facts.py --check` | 0 | `README facts current` |
| `python -I -X utf8 scripts/auto/anti_pattern_lint.py --changed-since origin/main` | 0 | `anti_pattern_lint: 0 HIGH, 0 MEDIUM, 0 LOW (2 changed .lean/.py files since origin/main (Lean rules: added lines))` |
| `python -I -X utf8 scripts/auto/estate_audit.py docs --changed-since origin/main` | 0 | `estate_audit: 0 HIGH, 1 MEDIUM, 3 LOW (65 files changed since origin/main)` |
| `python -I -X utf8 scripts/check_repo_types.py` | 0 | `check_repo_types: 18085 tracked files, 282 findings (UNTYPED 223, DEAD 0, MISSING 0, UNKNOWN 0, CLAIM 0, FORM 1, FORMAT 0, COUNT 58); --strict fails on UNTYPED, DEAD, MISSING, UNKNOWN, CLAIM, FORM, FORMAT` |
| `cargo run -p least_action_replay -- --check (from code/rust)` | 0 | `check: the verification record matches the working tree` |

The global overclaim scan reports zero HIGH findings; its changed-scope strict run also passes with zero HIGH and zero MEDIUM findings. The estate scanner's inherited findings are a mathematical expression `u_T[A](v)` misread as a link to v, and three optional build-input paths described as included only if present. These same four findings were reproduced from the base versions of the two documents. Review file/line references were separated to avoid treating a colon suffix as part of a filename. The type inventory reports 223 untyped entries, one form finding and 58 count mismatches; its requested non-strict invocation succeeds. The three added files introduce four count mismatches and no new untyped entries relative to the pre-staging inventory. These passes do not claim a clean full-tree inventory or a mathematical proof.

Generated views, evidence maps and README facts were refreshed. The JSONL view retains its base CRLF format; regenerated JSON receipts use LF. The DAG JSON uses the required indent=2, ensure_ascii=False serialization. A direct comparison found no changed node or record status. The unrelated generated QCV evidence page changes only its hash of the whole DAG file.

### Not checked and send-readiness

Direct publisher access returned HTTP 403. The cached publisher text was used for the printed numbering and prose premises, with arXiv:2405.06328v11 for complete equations; a page-by-page comparison against the publisher PDF was not possible. The September reply was read with its fixed-energy distinction. Only the introduction of the later October revision of arXiv:2609.14480 was consulted; its full construction was not audited.

No fresh Lean 4.33.0 build, Unix-only replay tests, historical mutation campaigns, or full repository build was run. No complete analytic existence theorem, treatment of amplitude zeros or caustics, fixed-energy operator equivalence, relativistic/hydrogen derivation, propagator theorem or finite-to-continuum convergence is established by this review. The graph theorem's all-radii equivalence is distinct from the still-open formal radius bound.

The repaired note clears the listed sending blockers and is ready for the author's final review. Before sending, the printed-premise comparison should be checked against the publisher PDF because the access restriction prevented that final edition comparison. The note has not been sent and no public evidence archive has been created.


## Change request for omega_codex

No additional change is requested. The existing request for the cross-multiplied coefficient relation, finite-step negative test and sign witness remains pending and is not repeated. The pinned repository is read-only for this review.
## Follow-up review of the repairs, 2026-11-13

A review of commit `cbfe03f1` found one P1 and two P2 defects in the repairs. All three are fixed in the next commit.

| Finding | Repair |
| --- | --- |
| P1: the active `contract.evidence` of `code/rust/src/least_action_replay/lib.contract.score.yaml` still listed the previous library, README, Lean receipt and verification record (4 of 6 hashes stale), although the scoring record was current | A successor contract is recorded with `score_scope_contracts.py record`: the same contract with its evidence list set to the seven files of the current scoring record, every hash checked against the current bytes. All earlier contracts and scores remain in `contract_history` and `scoring_history` |
| P2: `--check-receipt` of the Gaussian checker compared six fields and ignored the Python and SymPy versions, the scope text and the hash note | Every field is now compared, a missing or added field is refused, and the receipt names `python` and `sympy` under `unverified_metadata`: they must be non-empty strings and a difference is reported, not compared, because a rerun on another machine cannot reproduce them. A changed scope is refused. New regressions cover each case; 44 pass |
| P2: the evidence map raised `CAW-LOHMILLER-SLOTINE-2026-SOURCE` from E0 to E1 because this review file was listed as a node source | The file is removed from the node's sources and kept as a reference of record TFQ-2622, which is not counted. The node's text says why: a review written by the same project is not independent corroboration. The node is E0 again and the grade totals equal those of `main` |

No status changed. The propagator, operator-equivalence and finite-to-continuum items remain open.

## Review of the follow-up reading, 2026-11-13

The publisher's edition and version 2 of arXiv:2609.14480 were then read in full, and two complex-action identities were added as checks. A review of that commit (`00fdc33c`) reran the unchanged checker (18 of 18 checks passed, receipt current) and accepted the computation. It found two faults of statement. Both are fixed in the next commit; the computation is unchanged.

| Finding | Repair |
| --- | --- |
| P2: the equation was printed with $\lvert\nabla W\rvert^2$ for a complex $W$, while the identity holds, and the checker computes, the bilinear square $\sum_j(\partial_jW)^2$. With a conjugated square the identity is false: for $W=-t/2+ix^2/2$, $V=x^2/2$, $\hbar=m=1$, the wave is exact, the bilinear form gives 0 and the conjugated form gives $x^2$ | The two papers, the note, record TFQ-2636 and the check text write $\nabla W\cdot\nabla W$ and state that no conjugation is taken. The oscillator case is a new check, `complex_action_gradient_square_is_bilinear_not_hermitian`, with general $\hbar$, $m$, $\omega$ |
| P3: "the Schrödinger equation written for $W=-i\hbar\ln\psi$ wherever $\psi\neq0$" is true locally only. $\psi=x+iy$ off the axis $x=y=0$ is nowhere zero, solves the free equation, and has $\oint d\psi/\psi=2\pi i$, so no single-valued $W$ exists on that domain | Both papers state the forward identity for a supplied smooth $W$ and the converse as local, with this example. It is a new check, `nonvanishing_wave_need_not_have_single_valued_action` |

The checker now has 20 checks. That review did not repeat the reading of the publisher's edition; the agreement of the premise table with the printed text remains the reading of one reader. No status changed.
