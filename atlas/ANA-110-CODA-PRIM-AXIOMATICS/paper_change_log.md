## 2026-12-28 — CODA pass III return audit record

AuthorityEffect: None. No paper, ledger, or code text was changed by this entry; it records audit findings against the current tree.

- The Lean modules cited as package-local in `docs/lean_claim_map.md` and in this package's ledger (`lean4/TriangleReplay.lean`, `KappaWellDefined.lean`, `ExactSequence.lean`, `ClosureRatioBound.lean`, `ObserverPassivity.lean`, `ObserverFamilyPoset.lean`, `GrammarBound.lean`, `ConstructorIncrement.lean`, `Core.lean`) are absent from this repository tree: the package has no `lean4/` directory and no `.lean` file exists anywhere in it. The claim map's statement that they "compile under Lake with zero errors" is therefore UNVERIFIED in this repository. The map's anchor is the external sealed derivation `sealed-derivation-v1` (`3100c4e`, 2026-08-17); locating and verifying the modules there, or correcting the citations, remains open.
- Version skew: `paper.md` is v2.10.0 Pre-Print, while the claim ledger's passes are recorded against v2.5.1/v2.5.2 and entry W3 refers to a v2.8 quarantine. The ledger has not been re-issued against v2.10.0.
- Python receipts from the audit (system Python 3.12.3; augmented environment with numpy for collection): `code/test_l000_replay.py` 81 passed; `code/search_s6_countermodel.py` reproduces its recorded status (216 systems, 192 witnesses, 0 valid increments, INCONCLUSIVE). S6 / PL-000-1 remains open, as the ledger states.

## 2026-12-15 — Aleph alignment fence

AuthorityEffect: None.

Source prose was aligned with ANA-666 One and with `fm/lean/Aleph`. No `Aleph.CODA` module was added. The deposited PDF, TeX, and checksum manifests were not regenerated. Those historical checksums no longer match this source. Candidate crosswalk rows are not `EXACT`. Declarations cited here were opened and not recompiled.

The working manuscript and a fence in the markdown source separate raw closure from ANA-108 repaired closure. The deposited PDF and TeX were not rewritten. The proposed exact sequence is not a theorem of this package.

Primitive Axiomatics of Finite Obstruction Calculus — Change Log
================================================================

Paper MetaData
--------------

* **Author:** Jeremy H. Carroll
* **Date:** 2026-09-09

All process / version history for this paper lives here only.

Extracted from paper body (2026-07-24)
--------------------------------------

Changelog
---------

### v002 — Core Axiomatics Split

* Renamed the paper to foreground finite obstruction calculus rather than every branch of cohomological model geometry.
* Moved vector-valued SO(k), mixed `l1(E;l2)`, quantum trace-norm, CPTP, and triangle-example material out of the core body.
* Added explicit finite/separated quotient caveats for faithful quotient norms and infimum attainment.
* Preserved extracted branch material in `000_branch_notes_vector_and_quantum_observer_geometries` and pointed to Papers 003 and 005 as the active branch papers.

### v2.1 — Canonical Gap Disposition

* Added cross-paper gap disposition table separating Paper 000 claims from CODA-MUR, GTLA, CODA-CS, and Paper 020 obligations.
* Repaired the simplicial bridge: $N(P)$ is a simplicial set; the cochain carrier is obtained only after free-module, normalized-chain, dualization, and 2-truncation choices.
* Added continuum duality boundary for Banach/separated quotients and $\varepsilon$-approximate witnesses.
* Added grammar-cardinality observer resolution bound (Theorem O6).
* Added non-claims for Dold-Kan identity, transport coherence, global role coordination, and composition-level $Q^2/H^2$ gluing theory.

### v2.2 — Hygiene Pass and Targeted Corrections

* Added §0.0 Related Work positioning (cohomology/obstruction theory, convex duality, functional-equation aggregation, sheaf-theoretic contextuality, persistent homology/TDA, matroid rank).
* Added an explicit falsifiability statement and a front-matter notation table.
* Added a worked, dually-certified triangle example ($\Phi_1=\Gamma_2=2$, $R_{cl}=1$, saturating $\lVert d_1\rVert_{1\to1}$) with a minimal replay snippet.
* **Corrected Theorem O4:** the finite-poset claim now applies to the *declared finite observer family* $\mathfrak O$, with an explicit caveat that the set of all observer quotients over a finite-dimensional $Q^1$ is generally infinite (infinitely many subspaces, hence kernels). Summary table updated to match.
* **Corrected $R_{cl}$ Guarded Descent:** separated the per-step bound (finite or infinite sequences) from the limit claim (infinite sequences only).
* Added a Claim-Type Ledger typing every principal result; flagged Conditional Reflection (§1.9) as [CONJECTURE, CONDITIONAL] pending an initiality lemma.
* Added references: Abramsky & Brandenburger (2011); Edelsbrunner & Harer (2010).
* *Correction (superseded by v2.3):* an earlier version of this bullet stated D-3's proof was "correct as written." That was an error. D-3's *monoid* was already restricted to contractions, but the converse step of its proof was logically invalid — it inferred $j(Dx)\le\|D\|j(x)$ from the weaker $j(Dx)\le j(x)$. The repair appears in v2.3.

### v2.3 — Second Hygiene Pass

* **Repaired Theorem D-3's converse proof** with the scaling argument: $D=mD'$, $m=\max_i|a_i|=\|D\|$, giving $j(Dx)=m\,j(D'x)\le m\,j(x)=\|D\|j(x)$. (The prior step established only $j(Dx)\le j(x)$, which does not imply $M$-compatibility when $\|D\|<1$.)
* **Corrected the homotopy classification** to $Q^1$-consistent language: closed non-exact $\iff \Theta\in\ker\kappa^1\setminus\{0\}$; open $\iff \kappa^1(\Theta)\ne0$. Removed pre-quotient "image of $d_0$" wording inconsistent with $H^1:=\ker\kappa^1$ used elsewhere; demoted to a Proposition.
* Added a "Why a researcher should care" paragraph after the abstract.
* Added an **Open Lemmas / Future Work** section (S1–S7) recording the lemmas that would discharge conditional claims or upgrade the conjecture.
* Demoted theorem-inflated headings with local labels: Carrier-General Defect → Proposition; Trace Lawvere Shadow split into a [PROVEN, CONDITIONAL] Lemma plus an [INTERPRETIVE] reading; Closure Ratio Bound → Corollary; Lift Contract Soundness → Lemma; Conditional Reflection heading → [CONJECTURE, CONDITIONAL].
* Added a front-matter pointer to §1.11 NOT CLAIMED, a citation-status note to §0.0, and an explicit reproducibility-pointer placeholder at the worked example.
* *Remaining for a manual pass:* a full rhetorical-intensifier cleanup, and filling the real repo/commit pointer if/when a repository is published.

### v2.4 — Consistency Closure

* **Made Conditional Reflection internally consistent with its conjectural label.** The body is now a "proof sketch / required obligation (pending Lemma S6)"; the left-adjoint conclusion is stated as conditional (step 6 *assumes*, rather than proves, increment initiality); the idempotent closure monad is marked conditional on the reflection; and the status reads CONJECTURE, CONDITIONAL. (The heading, body, and claim ledger now agree.)
* **Corrected O3 (now Proposition O3).** A positive shared preimage establishes *core-compatibility*, not a unique "same core event"; uniqueness holds only when the positive fiber is a singleton. Proof framing updated to match.
* **Resolved the Theorem F / S5 mismatch.** The converse is now explicitly [PROVEN, CONDITIONAL ON the component-independence axiom], with deriving that axiom named as the open obligation Lemma S5; the claim-ledger row was updated to match.
* **Replaced the replay placeholder** with honest "inline-reproducible only; no external certificate claimed in this version" wording.
* **Added local claim labels** to the remaining theorem headings (Theorem E; Evaluation Preorder → Proposition [STANDARD]; O1, O2, O5 → Lemma; O3, O6 → Proposition; O4 retained as Theorem), so claim status sits on each heading, not only in the final ledger.

### v2.5 — Rhetoric and Scope-Narrowing Pass (audit response)

Response to the external review audit (decision **B — publishable after hard narrowing**). The repair narrows the theorem surface and cuts language. Apart from the §1.5 M-taxonomy canonicalization (last bullet), it changes no mathematical statement, hypothesis, proof body, or displayed equation; §1.5's classification theorems are *moved* — not deleted — to their canonical home in Paper 002.

* **Completed the deferred rhetorical-intensifier cleanup** flagged in v2.3: removed the load-free intensifiers ("strictly", "exactly", "uniquely", "inherently", "rigorously", "definitively", "natively", "perfectly", "precisely", "exclusively") wherever they carried no mathematical content. Genuine mathematical uses were preserved (e.g., "strictly positive", "strictly decreasing", iff-"exactly", non-uniqueness "uniquely").
* **Replaced loaded/undefined terms** with algebraic language: "physical obstruction" → "edge-local defect"; "topological faulting" → "non-closed residual"; prose "curvature" → "closure charge / $d_1$-charge"; deleted "continuous operator obstruction engine"; "three core topological invariants" → "three associated diagnostics". The symbol `Curv¹(P)` is kept but glossed as an interpretive label for $\operatorname{im}(d_1)$, not a differential-geometric curvature.
* **De-foregrounded the Lawvere analogy:** removed "(Lawvere Shadow)" from the §1.1 heading; the Lawvere naming now lives only in the existing [INTERPRETIVE] note.
* **Renamed Lemma O5** "No Omniscient Observer" → "No Finer Repair-Compatible Quotient Observer", and scoped its statement to quotient observers of $Q^1$ (an agent with access to raw data outside $Q^1$ is out of scope). The O5 label is unchanged.
* **De-overclaimed Theorem A:** "strictly reduces the gauge class" → "reduces (by inclusion)", and the statement/proof now use $\subseteq$ — matching the proof, which establishes containment, not proper containment.
* **Added the $d_1 = 0$ guard** for the normalized closure ratio $r_{cl}$: defined only when $\|d_1\|_{(1\to1)}>0$; if $d_1=0$ all residuals are closed and $r_{cl}$ is degenerate.
* **Clarified $d_1 d_0 = 0$ scope:** automatic in the simplicial construction ($\partial^2=0$); a required certificate for an arbitrary declared carrier.
* **Added §0.2 Standing Assumptions and Scope** near the front (A0–A9 + "what this paper proves / does not prove"), consolidating existing scattered caveats with pointers to the §1.11 Claim-Type Ledger and NOT CLAIMED. No new commitment is introduced.
* **Added a companion-dependency note** at §1.4 (Theorem 003-A → Papers 002 Thm 4.2, 004 Thm 1, both load-bearing). The §1.5 dependency note was superseded by the canonicalization below.
* **Labeled framework layers:** $R_{cl}$-guarded repair policy (§1.3) and the $M$-compatible taxonomy (§1.5) marked as engineering/framework layers, not foundational axioms; §1.9 Reflective Completion banner-flagged as deferred/future-work.
* **Executed the M-taxonomy split (audit §7), Option R — canonicalized to Paper 002.** Verified that all six §1.5 classification theorems already hold in Paper 002 (Thm A = §2.4 Cor 1; Thm B = §2.4 Cor 2 / Thm 4.2; Thm C = Prop 7.1; Thm D-1 orbit form = §5 Stage 3 / §6; Thm D-2 = §3.2; Thm D-3 = §3.3), then slimmed §1.5 from full inline statements + proofs to the $M$-compatible gauge definition plus a provenance table mapping each former theorem to its canonical proof in Paper 002. No result lost; Paper 000 stops duplicating Paper 002 (the duplication Gemini flagged across 000/002/004). The Claim-Type Ledger row, the Banach-stalk INJECTED row, and the S1 reference were redirected to Paper 002. A standalone sketch of the alternative (Option U — an import-only survey paper) is recorded in `m_taxonomy_split_sketch`.
* **Release pre-flight scrub (Zenodo candidate).** Repaired a markdown artifact in §1.8.1 (literal escape sequences had collapsed the Homotopy Path Defect Classification proposition and its proof onto one line; restored as a proper paragraph plus numbered proof). Removed two orphaned references — Bhatia (1997) and Watrous (2018) — whose only uses lived in the vector/quantum branches relocated to Papers 003 and 005; no in-text citation remained. No mathematical statement, hypothesis, proof body, or displayed equation changed.

### v2.5.1 — Claim-Typing & Ledger Pass (rigorous-editor rubric, Steps 1–4)

Verification + ledger generation pass. The v2.2–v2.5 changelog had already executed the rubric in place (Related Work, falsifiability, worked example, NOT-CLAIMED box, inline claim tags, S1–S7 open-lemmas), so this pass adds no new prose and changes no mathematical statement, hypothesis, proof body, or displayed equation.

* **Added heading-level type tags** to the seven remaining bare `Theorem` headings, each matched to its existing §1.11 Claim-Type Ledger row: Theorem 003-A conditional $\ell^1$ aggregation (§1.4) → `[PROVEN, CONDITIONAL]`; Theorem F disjoint additivity (§1.4) → `[PROVEN forward; PROVEN, CONDITIONAL converse + component-independence axiom (open derivation = Lemma S5)]`; $R_{cl}$ Guarded Descent (§1.3) → `[PROVEN, CONDITIONAL]`; Dual Observability and Primal–Dual Cohomological Duality (§1.6) → `[STANDARD; PROVEN finite application]`; Witness-Rank Invariance (§1.8) → `[PROVEN, CONDITIONAL]`; Termination (§1.9.1) → `[PROVEN, CONDITIONAL]`. Claim status now sits on every theorem heading, not only in the final ledger (completing the v2.4 convention).
* **Generated the standalone companion** `000_Primitive_Axiomatics_Claim_Ledger` (same directory), cataloging every substantive claim with its type, governing hypotheses, and proof/Lean location — the per-claim companion to the inline §1.11 ledger.
* **Registered Paper 000-proper obligations** in the dated global ledger `proof_ledger_20260609` under a new "Paper 000 (proper)" section: PL-000-1 (S6 initiality-to-reflection, the canonical home for the lemma that Papers 002/003 inherit), PL-000-2 (S5 component-independence for Theorem F), PL-000-3 (S7 worked-example reproducibility certificate, largely discharged by `PaperFOC000.L000_01`). S1 noted as migrated to Paper 002; S2/S3/S4 noted as discharged inline.
* **Definition-as-theorem audit: PASS** — the seven bare `Theorem` headings are genuine theorems, not relabeled definitions; no VERIFY tags required; no citations added or invented.

### v2.5.2 — Primitive-Difference & Lean-Backed Core Status Pass

* **Front-loaded the Primitive Difference Contract:** $D$/$d_0$ is typed local comparison under declared carrier, comparison, repair, gauge, closure, and terminal-policy boundaries; it is not metric, ontology, or authority by itself.
* **Revised the public status upward:** Paper 000 is now stated as an EMBED-strength finite degree-1 core with compiled Lean-backed kernel lemmas, not merely prose-backed EMBED structure.
* **Replaced the old future-work framing** for S1–S7 with a Formalization Ledger: L000_01–L000_07 are compiled anchors; only S5, S6, and higher-layer upgrades remain open or out of scope.

### v2.7 — GTOC/GTLA Compliance Pass

* **Paper 000 Core GTOC/GTLA Boundaries:** Refined to explicitly separate $\delta$ from $d_0$, removed uncertified tolerances and $\Xi$, mapped observer quotients as surjective linear maps, and required exact historical enums for the former `GtlaTerminal` and `LiftOutcome` surfaces. The former terminal spelling is decode-only migration evidence; the current non-authoritative domain is `GtocTerminal`. Ledgers synced for "Observer poset".

### v2.8 (2026-09-08) — rip-papers packaging & baseline freeze

* **Reconciled Stale References:** Replaced all occurrences of `000_primitive_axiomatics_v2_6_claim_ledger.md` with package-local `paper_claim_ledger.md`.
* **Standardized Math Delimiters:** Normalized recurring pandoc delimiter breakers (`\(...\)` to `$...$`) in §1.3.
* **Consolidated Package-Local Lean 4 Formalization:** Mirrored and anchored all 7 sorry-free Lean 4 modules into `lean4/` under package `primitive_axiomatics` with standard kernel axioms only (`propext`, `Quot.sound`, `Classical.choice`).
* **Exact Rational Python Replay & 99% Test Coverage:** Built `code/l000_replay.py` using pure standard library `fractions.Fraction` to certify coboundary nilpotency $d_1 d_0 = 0$, exact primal bound $\Phi_1 = 2$, exact divergence-free dual witness bound $\Phi_1 = 2$, zero duality gap certificate, closure charge $\Gamma_2 = 2$, and saturating closure ratio $R_{cl} = 1$. Added unit tests in `code/test_l000_replay.py` achieving 99% statement coverage.
* **Scaffolded Documentation & Artifacts:** Produced `docs/quick_start.md`, `docs/descriptions.md` (Title, Abstract, Why care, Nonclaims, Closed forms, Reproduction, DOI chain), `docs/lean_claim_map.md`, `docs/nonclaims.md`, `docs/claim_code_map.yaml`, `docs/claim_ir.yaml`, `README.md`, `LICENSE` (CC-BY-4.0), `LICENSE-CODE` (Apache-2.0), and `pyproject.toml`.
* **Reframed Section 2.3:** Replaced theatrical Bulgakov dialogue with a formal Academic Adjudication Matrix while preserving mathematical fences and approvals (Claims L1–L7, M1–M5, N1–N4, and S6 open guard).
* **Deposit Scaffolding:** Added `DEPOSIT_CHECKLIST.md`, `zenodo_metadata.json`, deterministic archive builder `scripts/build_deposit_zip.py`, `scripts/capture_axiom_report.py`, and `verify_deposit.py`.

### v2.9 (2026-09-09) — Mathematical Derivations & Extensions

* **Extended Cohomology to Arbitrary Finite Simplicial Complexes (§2.0):** Formulated abstract simplicial complexes, chain/cochain spaces, boundary/coboundary nilpotency (Claims L1, L2), degree-$k$ quotient residuals and descended closure maps (Claim L3), short exact sequences (Claim L4), generalized signature bounds (Claim L5), finite $\mathbb{Z}_p$ torsion coefficients and Bockstein homomorphism (Claim L6), and discrete holonomy/curvature (Claim L7).
* **Discrete Mathematical Physics & Combinatorial Conservation Laws (§2.1):** Formulated discrete gauge orbits as quotient moduli (Claim M1), discrete divergence and Gauss law constraint (Claim M2), exact combinatorial charge conservation via $d_0 \mathbf{1} = \mathbf{0}$ (Claim M3), discrete Bianchi identity and absence of magnetic monopoles (Claim M4), and discrete continuity with commuting invariant projections (Claim M5).
* **Finite Quantum Obstruction Calculus & Non-Commutative $\ell^1$ Structure (§2.2):** Defined local matrix observable algebras and CPTP channels (Claim N1), derived quantum phase 2-cocycles and Pauli matrix witness (Claim N2), formulated Schatten-1 trace-norm oblique projections and dual witness certificates on closed linear subspaces (Claim N3), and proved quantum observer passivity via Ruskai contractivity (Claim N4).
* **Adjudication Matrix (§2.3):** Formalized Bouts 1–4 adjudication receipts (Claims P1–P4).
* **PascalCase Lean 4 Migration:** Migrated all Lean 4 modules to PascalCase (`Core.lean`, `TriangleReplay.lean`, `KappaWellDefined.lean`, `ExactSequence.lean`, `ClosureRatioBound.lean`, `ObserverPassivity.lean`, `ObserverFamilyPoset.lean`, `GrammarBound.lean`, `ConstructorIncrement.lean`).
* **Open Lemmas Formalization:** Formally isolated Theorem F converse dependency to Component-Independence and Aczél (1966) (PL-000-2 / S5). Formalized confluent constructor increment initiality and unconstrained initiality failure in `ConstructorIncrement.lean` (PL-000-1 / S6).

### v2.10.0 (2026-09-21) — Candidate Republication Remediation Pass

Remediation addressing the Red Team Republication Review findings:
* **PA-RP-001 (Release Identity):** Unified canonical identity across all surfaces to version `v2.10.0`, dated `2026-09-21`, concept DOI `10.5281/zenodo.20172394`, explicitly superseding public v2.6.
* **PA-RP-002 (Package Integrity & Cold Reproduction):** Self-contained package with pinned `pyproject.toml`, complete manifest `SHA256SUMS`, dual licensing (`LICENSE`, `LICENSE-CODE`), verified deposit gate `verify_deposit.py`, and content-equivalent unpacked archive reproduction. Cold reproduction documented with `python -m pip install ".[dev]"` for complete test and notebook runner dependencies.
* **PA-RP-003 (S6 Morphism Discipline):** Enforced morphism predicate `eta in find_morphisms(S, S')` in `code/search_s6_countermodel.py`; retracted spurious 432 count (which evaluated non-morphisms); confirmed minimal constructor initiality is category-sensitive and remains open conjecture Lemma S6 / PL-000-1 (explicitly labeled INCONCLUSIVE).
* **PA-RP-004 (Lean Project Replay):** Verified clean Lean 4 (`v4.34.0-rc1`) Lake build across all 9 modules (`lake build` 11 jobs, 0 errors, 0 warnings, 0 sorries, standard kernel axioms only).
* **PA-RP-005 (Quantum State & Exact RP2 Ranks):** Fixed `DensityMatrix._validate()` in `code/l000_replay.py` to check all $2^d - 1$ principal minors, rejecting non-PSD states. RP² rational ranks compute exact Gaussian elimination over `fractions.Fraction`; mod-2 ranks compute exact GF(2) row reduction. Quantum trace distance uses Schatten-1 distance via eigensolvers with explicit tolerance contract (`tol = 1e-12`).
* **PA-RP-006 (Publication PDF Synchronization & Formatting):** Regenerated authoritative PDF `primitive_axiomatics.pdf` (49 pages) and LaTeX source `primitive_axiomatics.tex` using `scripts/build_paper_artifacts.py` with Pandoc and XeLaTeX. Reformatted the long RP² homology display equation to eliminate margin clipping. Automated PDF text verification in `verify_deposit.py` confirms absence of stale "appears exact over Q" wording and presence of corrected non-rational-cocycle Claim L6 language.
* **PA-RP-007 (Notebook Execution):** Added standard `ipykernel` kernelspec to `jupyter_notebooks/001_reviewer_primitive_axiomatics.ipynb`, resolved mojibake, fixed fixture potential, corrected 3D trace distance test to assert exact $2/3$, and added headless execution gate of all 8 code cells in an isolated context inside `verify_deposit.py`.
* **PA-RP-008 (Scope Coherence):** Reconciled front matter and body: Section 2 framed as explicitly included finite extensions; fixed broken §1.11 references to §2.4 and §0.2. Removed non-deposited dossier assertions.
* **PA-RP-009 (Lean Scope Alignment):** Synchronized formalization ledger and claim ledger with exact Lean types in `lean4/`, clarifying that `ObserverPassivity.lean` packages the passivity inequality and contrapositive, `ObserverFamilyPoset.lean` proves kernel preorder/equivalence, and `ConstructorIncrement.lean` proves factorization under explicit surjectivity/congruence hypotheses. All 14 claim-map entries in `docs/claim_code_map.yaml` resolve.
* **PA-RP-010 (Theorem M5 Noether Conservation):** Corrected Theorem M5 to state that $P_H$ is an invariant projector commuting with $H$-equivariant discrete updates ($P_H \circ T = T \circ P_H$) preserving the invariant subspace; time-conservation holds if additionally $P_H \circ T = P_H$.
* **PA-RP-011 (Theorem 003-A Nondegeneracy):** Added explicit aggregator nondegeneracy / faithfulness hypothesis $A_{\{e\}}(1) > 0$ to exclude the degenerate zero aggregator.
* **PA-RP-012 (Theorem F Range Richness):** Added explicit Range Richness hypothesis for $J$ in Theorem F converse.
* **PA-RP-013 (Theorem N3 Trace-Norm Projection):** Formulated Theorem N3 on a closed linear subspace $V \subset M_d(\mathbb{C})$, noted non-strict convexity and set-valued argmin, and used real dual pairing $\operatorname{Re}\operatorname{Tr}$ in non-commutative Fenchel duality.
* **PA-RP-014 (Theorem L6 RP2 Concrete Witness & Stale PDF Elimination):** Implemented concrete 6-vertex triangulation of $\mathbb{R}P^2$ with 15 edges and 10 triangles in `code/l000_replay.py` (`compute_rp2_torsion_witness()`), verifying nilpotency, $H_1(\mathbb{Q})=0$, $H_1(\mathbb{F}_2)=\mathbb{F}_2$, non-zero coboundary $\delta_1(\tilde c) \ne 0$ in $\mathbb{Z}$, and non-zero Bockstein action $\beta \ne 0$. Synchronized Markdown, TeX, and publication PDF to state that the integral lift is not a rational cocycle and not a rational coboundary, eliminating the rejected "appears exact over Q" statement from all publication artifacts.
* **PA-RP-015 (Guarded Descent Index):** Added initial-index hypothesis $R_0 \le R_{\max}$ (or $t \ge 1$) to Theorem E10.
* **PA-RP-016 (Pauli Phase Sign):** Corrected phase convention to $U(xz) = i \sigma_x \sigma_z = \sigma_y$.
* **PA-RP-017 (Notebook Mojibake & Fixture):** Fixed UTF-8 mojibake and fixture potential `[0, 1, 1]` in notebook.
* **Policy Compliance:** Strictly eliminated all `AuthorityEffect: None.` occurrences across all documents. Verified 81/81 Python tests pass with 99% branch coverage.
