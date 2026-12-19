# Derivations Distilled (`experiments/ana_000_to_cog_war_asi/derivations/`)

**AuthorityEffect:** None.  
**Source commit:** `b6045bea8bf904f69224d61b1f6e472e1b66a6ed` (`origin/main`)

Consolidates the valuable, nonredundant mathematical, computational, and provenance content from `experiments/ana_000_to_cog_war_asi/derivations/` (`297` files, `103,665,379` bytes) prior to deleting that directory.

---

## 1. Unique Mathematical Definitions

- **Doubled-unit integer fibre minimax** (`integer_fiber_minimax/`): For finite integer observations $v \in [\ell(o), u(o)]$ on an occupied record $o$, represent predictions $c$ and radii $r$ in doubled units ($2v$, $c = \ell(o)+u(o)$, $r = u(o)-\ell(o)$) so odd midpoints and half-widths remain exact integers without rational division (`lean4/FiberMinimax.lean`, `code/rust/src/fiber_minimax.rs`). **CHECKED / PROVED (integer representation).**
- **Greatest sound report-only acceptance rule** (`whole_fiber_acceptance/`): Given $r : X \to R$ and correctness predicate $P : X \to \mathrm{Prop}$, define
  $$W(b) \iff \forall x,\; r(x)=b \Rightarrow P(x).$$
  Unoccupied fibres ($r^{-1}(b)=\varnothing$) satisfy $W(b)$ vacuously (`lean4/WholeFiberAcceptance.lean`, `code/rust/src/whole_fiber.rs`). **PROVED.**
- **Signed-measure Bell extension** (`bell_neg_mass_next20/`): A finite behaviour $p$ admits a normalized signed extension $q$ ($\sum_\lambda q_\lambda = 1$, $p = Tq$) with negative mass $N(q) = \sum_{q_\lambda < 0} |q_\lambda|$, distinct from ordinary probability measures ($N(q) = 0$) (`BellNegMass.lean`, SHA-256 `aa6f88de1acbbb791d426e9e7e3a1e1182d447c23fdac25a251d5e6e94e4ea45`). **ASSUMED** (signed weights are not physical probabilities).

---

## 2. Theorems and Necessary Hypotheses

- **Integer fibre minimax** (`lean4/FiberMinimax.lean`):
  - *PROVED* (`FiberMinimax.midpoint_within`, `FiberMinimax.endpoints_force_radius`, `FiberMinimax.attained_minimax`): For $\ell(o) \le v \le u(o)$, $|2v - (\ell+u)| \le u-\ell$; conversely $2u - c \le r$ and $c - 2\ell \le r$ force $u - \ell \le r$.
  - *Axioms:* `[propext, Quot.sound, Classical.choice]` (no `sorryAx`).
- **Whole-fibre acceptance** (`lean4/WholeFiberAcceptance.lean`):
  - *PROVED* (soundness, maximality $A \subseteq W$ for any sound report-only rule $A$, and vacuous satisfaction on empty fibres; `0` axioms).
  - *Hypothesis:* $W$ is a set specification; decidability on arbitrary fibres requires a supplied finite table.
- **Observer-context separation** (`observer_context_2026_11_15/`, `papers_009_011/`):
  - *PROVED* (upstream `Paper 013`/`014`/`009 v0.2`/`011 v0.2`): Report warrant depends on `FiberConstant` / `HasReportDecoder`, not salience; `grantedAuthority` requires an independent mandate (`e ∧ m`); `processStrategicWitness` separates strategic flips from encoding faults (`authorityEffect = false`); `suppression_prevents_reopen` vs `retained_dissent_enables_reopen`.
- **Bell negative-mass helpers** (`bell_neg_mass_next20/`):
  - *CHECKED* (20 declarations `qsum_*`, `ite_*`, `K_pm1`, `sumK_zero`, `sumCoef_zero` in `BellNegMass.lean` under Lean `4.35.0`, standard axioms only).
- **Pedagogy finite-QM checks** (`anomalon_pedagogy/`):
  - *CHECKED* (`S1`–`S9` in `aps_finite_checks.py`): $L^1$ triangle residual $r_{01}+r_{12}-r_{02}=2$ (min cost $2$), Hadamard separation of $50:50$ states, Englert $V^2+D^2=1$ ($w=9/10,\gamma=1$), rational Kraus channel $K_0=\operatorname{diag}(1,3/5), K_1=\operatorname{diag}(0,4/5)$ with $4\times 4$ unitary dilation, and rational-root exclusion for $5x^2-5x+1=0$.

---

## 3. Minimal Finite Counterexamples

- **Representative-level vs whole-fibre acceptance** (`whole_fiber_acceptance/`): A rule that succeeds on selected representatives fails soundness when an unobserved state in the same report fibre violates $P(x)$; empty fibres satisfy $W$ vacuously without witnessing realization.
- **Equal-weight Hadamard separation** (`anomalon_pedagogy/`): $c_\pm = (1, \pm 1)/\sqrt{2}$ both report $(1/2, 1/2)$ in the path basis, yet $Hc_+ = (1, 0)$ and $Hc_- = (0, 1)$.
- **Raw Maxwell count vs Laman rigidity** (`anomalon_pedagogy/`): $K_4$ on $\{A,B,C,D\}$ plus triangle $\{A,E,F\}$ has $n=6, e=9$ ($2n-e-3=0$) yet hinges around $A$ because $K_4$ violates $e' \le 2n'-3$ ($6 \le 5$).
- **Feed-provenance spoofing** (`feed_provenance/`): `feed_item_provenance_residual_v1.json` (`omega.cogwar.feed-screen-case.v1`) exhibits a synthetic item whose claimed publisher cannot be separated from a spoof within budget; a Woland checker must refuse (`ACCEPTED` forbidden). **COUNTEREXAMPLE.**

---

## 4. Exact Computational Certificates

- **Rust `fiber_minimax`** (`code/rust/src/fiber_minimax.rs`, `tests/fiber_minimax.rs`): Arbitrary-precision integer generator/verifier; compares `1,555` small input lists against all-pairs width and rejects forged extrema/mismatched radii. **CHECKED.**
- **Rust `whole_fiber`** (`code/rust/src/whole_fiber.rs`, `tests/whole_fiber.rs`): Enumerates all `8` rules over `3` labels for `216` assignments on `3` states. **CHECKED.**
- **APS finite checks** (`aps_finite_checks.py`): `9/9` checks (`S1`–`S9`) pass under `py -3.12`. **CHECKED.**
- **Lean axiom policy** (`lean_axiom_policy.json`): Recorded zero `sorryAx` across `27` Lean modules (`AdaptiveQueries`, `BinaryCycleFeasibility`, `BoundedLoss`, `CapBoundedElimination`, `CheckedArchive`, `CochainExactness`, `ContextGraphBoundary`, `Divergence`, `FiberMinimax`, `FinitePrefixBudget`, `FiniteSupportGluing`, `InterventionPlanning`, `JointReportStopping`, `LatencyEndpoints`, `MinimumRSI`, `OneClickGluing`, `PairwiseGlobalObstruction`, `ProofKnowledgeObligations`, `RationalChshGluing`, `ReportFibers`, `ReportGroundedRanking`, `SharedReportRanking`, `WeightedProfileDefect`, `WholeFiberAcceptance`, etc.). **HISTORICAL.**

---

## 5. Observer-Relative Evidence and Provenance

- **Assertion vs supported finding** (`observer_context_2026_11_15/`, `feed_provenance/`): Recording a claim, salience score, or intent mark does not confer warrant or mandate; defensive screening cases with unresolved publisher/spoof separation must not be accepted.
- **Standalone vs canonical replay**: Scripts `bell_neg_mass_next20/replay_next20.py`, `observer_context_2026_11_15/replay_observer_context.py`, and `papers_009_011/test_papers_009_011.py` targeted the pre-migration `atlas/archive/` layout (absent from `omega_codex_1`) and are retired with this directory.

---

## 6. Remaining Mathematical Obligations

- **OPEN** (`observer_context_2026_11_15/`): HoTT / higher-category lift of the triangle cover is not formalized; `320` unread archive digests remain open gaps.
- **OPEN** (`bell_neg_mass_next20/`): General signed-measure vs physical-probability bridge remains outside finite checks.
- **OPEN** (`anomalon_pedagogy/`): Legacy `dag/derivations/anomalon_pedagogy/aps` path references in `experiments/ana_000_to_cog_war_asi/code/rust/src/bin/verify_repository/commands.json` and `audit_cogwar/planning.rs` if those binaries are invoked.

---

## 7. Canonical Ownership References

- **Obstruction, descent, refinement, and reports:** `fm/lean/Aleph/0.0.0.0.2.Reports.lean`, `0.0.0.0.3.Obstruction.lean`, `0.0.0.0.4.Refinement.lean`, `0.2.1.3.2.ImageFactorBridge.lean`, `0.2.3.1.3.FiberDescent.lean`, `0.2.3.1.7.ObserverRelativeNonidentifiability.lean`, `0.4.3.0.0.PresentationTransport.lean`.
- **Projection Obstruction papers:** `atlas/papers/003_projection_obstruction/`.
- **Finite QM & Bell:** `atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/`, `fm/lean/Aleph/Sciences/Relativity/FiniteQFTAndGravity.lean`, `fm/lean/Math/QuantumInfo/RationalSector.lean`.
- **PFP & Situated Inquiry:** `fm/lean/Aleph/0.8.6.0.0.ProposalFidelityCore.lean`, `1.2.0.0.45.SituatedInquiry.lean`, `atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS/009_situated_inquiry_coupling_feedback_and_retained_distinctions/code/aps_finite_checks.py`.

---

## 8. Publication Provenance and Compression Receipt

- **Original commit SHA:** `b6045bea8bf904f69224d61b1f6e472e1b66a6ed`
- **Deleted source directory:** `experiments/ana_000_to_cog_war_asi/derivations/` (`297` files, `103,665,379` bytes, including `279` files / `103,499,171` bytes in `publication_records/evidence/`).
- **Retained document:** `experiments/ana_000_to_cog_war_asi/documentation/derivations_distilled.md`.
- **Compression:** `>99.99%` byte reduction (`103,665,379` bytes → `~7 KB`).
---

## 9. APS pedagogy distillation (recovered 2026-12-18, sole remaining derivations file)

Source: `derivations/anomalon_pedagogy/aps/docs/aps_distillation.md` (7,441 B, blob `63298bb06f90e61e397270ae0a162964bde71dea`, SHA-256 `ccbecbf3e293532ac0697e9364d3e1c73d596c32e604c05200de644605d53c2d`), re-added in `f1900210a50a` after the 297-file removal `8a9d116b5afb`. Class UNIQUE+HISTORICAL+COUNTEREXAMPLE. Its S1–S9 checker is canonical at `atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS/009_situated_inquiry_coupling_feedback_and_retained_distinctions/code/aps_finite_checks.py` (blob `e002663891f71576bb4f0e9b4db92263dc02fba9`, run exit 0). Exact-rational: S1,S2,S6,S8. Float tol 1e-12 (weaker, CHECKED only): S3–S5,S7,S9.

- **S1 CHECKED:** triangle `delta=(1,1,0)`, `r01+r12-r02=2`, L1 repair cost min 2, witnesses f=(0,1,2),(0,1,0). Not fiber minimax.
- **S2 CHECKED:** normalisation (3,1)/(6,2)->(3/4,1/4); Born (1/5,4/5) vs L1 (1/3,2/3) separate assumptions.
- **S3–S4 CHECKED:** Hadamard c± same (1/2,1/2) report, opposite readouts; `P_A=1/2+sqrt(w1w2)cosθ`. ReportFiberDescent instance, not whole-fiber theorem.
- **S5 CHECKED:** w=9/10,γ=1: V=3/5,D=4/5; `V=|γ|` only at w=1/2 (counterexample retained).
- **S6 CHECKED exact:** Kraus diag(1,3/5),diag(0,4/5); rho01=[1/2,3/10,9/50,27/250], P_A=[1,4/5,17/25,76/125]; log deletion ≠ U^T.
- **S7 CHECKED:** relative state retains phase absent convention. **S8 CHECKED:** roots (5±√5)/10, rational candidates excluded. **S9 CHECKED:** Bell basis identity only, no negative-mass content.
- **COUNTEREXAMPLES retained:** Laman K4+triangle n=6,e=9, 6≤5 false (raw 2n-e-3=0 insufficient); (2,7,3) infeasible; gap≠area; coboundary≠conservation; Bloch/Regge/geometric-phase corrections.
- **Provenance UNIQUE:** five evidence tiers computed/replayed/source-reported/supplied/open; bridge discipline assuming≠therefore.
- **Pedagogy UNIQUE:** prediction before formalism; one control one question; inline qualifications; optional participation, no dark patterns.
- **OPEN:** dangling S10 reference, no fixture; 25-file/432,600 B source claim supplied unverifiable, not lossless evidence. Duplicate `fiber_minimax.rs` blob `53f84b5f…` two copies, single-owner transfer owed outside scope.
- **Deletion fence:** whether re-add in Jeremy's `jhc local changes` was deliberate is unestablished; confirm before deleting sole remaining file. Inbound refs: exact path 1 (this doc), aps_distillation 0 (search index lag fence), CI/lakefile/Cargo clean; legacy dag/derivations/anomalon_pedagogy refs already dangling pre-existing.
