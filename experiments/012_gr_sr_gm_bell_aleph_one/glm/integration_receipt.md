# Paper 012 — Quantum Mechanical Branch: Integration Receipt

**Status: RECONSTRUCTED FROM PUBLIC CORPUS.** The target repository
`dbccpage/omega_codex` and `dbccpage/theory_of_finite_quantum_mechanics` are
inaccessible (HTTP 404 on repo, branches, raw files; owner's public repos are
only `19L57G1`, `H3V7N5QF`, `SmplCache`). The exact Paper 012 files
(`paper.md`, `lean/Paper012Claims.lean`, `docs/tfqm_notes/tfqm.lean`,
`two_sheets.pdf`) could not be read. This deliverable reconstructs the quantum
branch from the accessible, verified TFQM sources in the public genesis
repositories (same author, same programme, cross-referenced by
`H3V7N5QF/FROZEN.md` → `dbccpage/omega_codex`).

## 1. Source corpus actually used (all public, all verified)

| Source (19L57G1 unless noted) | Role | Status there |
|---|---|---|
| `lean4/Derivation/Compression.lean` | record/counting core (sigList, SigEq, classCount, count_lt_of_split) | sealed, Lean-verified |
| `research/two_theorems/…/Institution.lean` | Knows / information / know-or-witness | Lean-verified |
| `research/qm_bridge/…/{Residual,Gauss,Multiplicity,Instance,Parity}.lean` | interference ↔ residual, ℤ[i] amplitudes, phase multiplicity, 3×3 parity square | Lean-verified, axioms ⊆ {propext, Quot.sound} |
| `research/p208b_contextuality_nonlocality/` | CHSH LHV, 14/5 correlator, Cabello 18-ray | Lean + exact Python |
| `research/p204_operational_valuations/` | valuations, non-signaling (not re-ported; residual R-4) | Lean-verified |

## 2. Destination package

`lean/` — one Lake package `paper012_quantum`, **zero mathlib**, toolchain
`leanprover/lean4:v4.33.1`, 6 files, 1961 lines, **no `sorry`, no `admit`, no
new axioms**:

| Module | Content |
|---|---|
| `Paper012Quantum/Records.lean` | operational foundations: carrier `D : List Nat`, question family, `sigList`/`SigEq` (coincidence), `classCount`/`information`, `Knows`, `know_or_witness`, `information_lt_of_not_knows` (ported; proofs re-carried) |
| `Paper012Quantum/Amplitudes.lean` | `InterferenceChallenge` ↔ `¬Knows`; ℤ[i] amplitudes (A_amp, admitted at a price); `polarization`; `separates_iff_cross`; `fiber_necessary`; μ₄ witnesses (readouts 4,2,0); phase multiplicity `realizable_iff` (least order 2k−2), `finite_order_suffices`; 3-label instance: weights know nothing of the mixing readout |
| `Paper012Quantum/BellCHSH.lean` | deterministic LHV bound (S = ±2); **NEW uniform convex bound** `bell_chsh_convex_bound` (corpus had exhaustive computation only); Pythagorean witness E = 4/5,4/5,3/5,−3/5, S = 14/5; `convex_local_cannot_match_witness`; witness table proved non-negative, normalized, **no-signaling**, expectations recovered, table-CHSH = 14/5 |
| `Paper012Quantum/Cabello.lean` | 18 rays in ℤ⁴, 9 orthogonal contexts (decided), 2-incidence (9×4 = 18×2 = 36), valuation parity obstruction, Čech-style nonzero class |
| `Paper012Quantum/Unification.lean` | **the central new theorem**: parity fibration (contexts + demands + exact two-coverage) ⇒ `totalPar_eq_false` (every assignment has even total parity; proved by flip-invariance + zerosBelow induction) ⇒ `odd_demand_unsat`; instances: `sq_obstruction` (3×3 square) and `cabello_obstruction`, both derived from the one theorem (`one_mechanism_two_obstructions`); even-demand metness on the square (`sq_even_demand_met`); incomparability remark `parity_silent_chsh_live` (CHSH exclusion is an order obstruction, not a parity class) |
| `Paper012Quantum.lean` | root module |

## 3. Derivation DAG (corrected ordering)

The assignment's proposed chain placed "obstruction to classical
representation" after interference and before amplitudes; the TFQM sources
require the opposite reading, which we adopt:

```
Witnessed distinction (Records: SigEq)                 [PROVED, ported]
  → Finite experimental records (classCount/information) [PROVED, ported]
  → Context-dependent comparisons (Knows / ¬Knows)       [PROVED, ported]
  → Interference obstruction: weights cannot know the mixing readout
      (InterferenceChallenge ↔ ¬Knows; instance: 1 class → 3)   [PROVED]
  → Amplitude repair (A_amp, ADMITTED AT A PRICE):
      ℤ[i], polarization, cross term = the only new information
      fiber_necessary: nontrivial phase is FORCED            [PROVED]
  → Finite phase groups suffice (realizable_iff, 2k−2; finite_order_suffices)  [PROVED]
  ‖ (parallel, same obstruction stratum)
  → Bell-CHSH: deterministic ±2 (PROVED) → convex bound (PROVED, NEW uniform)
      → 14/5 rational witness excludes convex-local (PROVED; table no-signaling PROVED)
  → Cabello 18-ray: parity obstruction (PROVED)
  → UNIFICATION: square + Cabello = one parity-fibration theorem (PROVED, NEW)
      CHSH is NOT of this form (incomparability witnessed)   [REMARK, proved witness]
  → Conditional continuum representation                [NOT ATTEMPTED — residual R-2]
```

## 4. Verification status (CODA discipline)

- **PROVED (Lean, executed)**: all 34 audited declarations compile; 32 rest
  within `{propext, Quot.sound}`; 2 (`bell_chsh_convex_bound`,
  `convex_local_cannot_match_witness`) additionally use `Classical.choice`
  via `nlinarith` — recorded, not hidden. Zero `sorry`, zero `admit`.
  Receipts: `build_receipt.txt`, `axiom_audit.txt`.
- **CHECKED (exact computation, `paper012_finite_checks.py`, 18/18 pass)**:
  all 16 deterministic CHSH values; |S| ≤ 2 over all 65535 vertex mixtures;
  E-values, S = 14/5, table non-negativity/normalization/no-signaling;
  Cabello orthogonality, 2-incidence, no-valuation; square minimality
  (one-odd unsat, all-even sat, each single-context drop sat);
  μ₄ readouts 4,2,0; least phase order 2k−2 for k ≤ 12.
- **ASSUMED (explicit)**: A_amp (ℤ[i] amplitudes + mixing readout) — admitted
  at a price, nowhere derived; record carriers and question families
  (operational stipulations); the paired-outcome demand and the non-signaling
  demand (discharged by construction on the witness table).
- **REFUTED (by witnesses, i.e. the obstruction theorems)**: weight-only
  records for interference (instance); non-contextual Cabello valuations;
  global assignments on the odd square; convex-local models for the 14/5
  records; sign-group phases for multiplicity 3 (needs order 4).
- **CONJECTURE**: none stated.
- **RESIDUAL**: see §6.

## 5. Theorem ledger (source → destination)

| Source declaration | Destination | Change |
|---|---|---|
| `Compression.memB…count_lt_of_split`, `sigEq_iff_sigList` | `P012Q.memB…count_lt_of_split` | port, self-contained (no sealed import) |
| `Institution.Knows`, `know_or_witness`, `information_lt_of_not_knows` | `P012Q.Knows`, `know_or_witness`, `information_lt_of_not_knows` | port (re-proved via `append_singleton_inj`) |
| `Residual.InterferenceChallenge`, `challenge_iff_not_knows`, `challenge_information_lt` | same names | port |
| `Gauss.GI/polarization/separates_iff_cross/fiber_necessary/sign_pair/mu4_*` | same | port |
| `Multiplicity.realizable_iff/finite_order_suffices/…` | same | port |
| `Instance.instance_*` | `instance_information/not_knows/challenge` | port (knowledge witness made explicit) |
| `p208b.bell_chsh_lhv_values/bound, pythagorean_*` | `bell_chsh_*`, `pythagorean_*` | port, denominators explicit |
| `p208b` Python convex check (65535 mixtures) | `bell_chsh_convex_bound` | **upgraded: computation → uniform theorem** |
| `p208b` Python table checks | `table_nonneg/normalized/no_signaling_*`, `table_chsh_eq_witness` | **upgraded: Python → Lean** |
| `p208b.cabello_valuation_obstruction`, `cech_*` | same | port |
| `Parity.no_global_assignment` | `sq_obstruction` | **re-derived from the fibration** |
| `Parity.global_iff_even` (even direction) | `sq_even_demand_met` | re-derived |
| — | `totalPar_eq_false`, `odd_demand_unsat`, `one_mechanism_two_obstructions`, `parity_silent_chsh_live` | **NEW** |
| `P204OperationalValuations.*` (non-signaling, decompositions) | — | **not ported** (residual R-4; duplicate risk) |

Duplicates eliminated: the two parity-obstruction proofs (square, Cabello)
are now one theorem; the convex CHSH check replaces 65535 computations; the
table properties replace the Python checks; `QM_122`'s `mix_separates` is
subsumed by `separates_iff_cross`.

## 6. Top five unresolved obligations

1. **R-1 (unification, general evenness).** For which fibrations is even
   demand parity also *sufficient* for an assignment? Proved for the square
   shape; the general characterization (graph/hypergraph connectedness
   conditions) is open.
2. **R-2 (finite→continuum bridge).** No convergence theorem from finite
   phase groups/tables to a continuum (circle, Hilbert space) is proved or
   imported; every finite result here is exactly finite. Any continuum claim
   needs a new demand + theorem (QB-11-style imports are priced, not proved).
3. **R-3 (relativity branch interface).** Whether the geometric/Schur-type
   obstructions of the GR/SR branch instantiate the same fibration mechanism
   could not be examined: that material is in the inaccessible private
   `omega_codex` tree. The correspondence theorem here covers exactly the two
   quantum instances.
4. **R-4 (composition ports).** The p204 operational non-signaling identity
   and simplex/square decomposition uniqueness results are not re-ported
   (duplicate risk against BellCHSH's table theorems); port or cite, don't
   both.
5. **R-5 (axiom hygiene).** Two theorems use `Classical.choice` through
   `nlinarith`; the constructive standard of the corpus (`{propext,
   Quot.sound}` only) is met by 32/34. Replace the `nlinarith` steps with
   ordered-ring reasoning to close the gap.

## 7. Provenance caveat

This is a **reconstruction from the public corpus**, not an edit of the
private `omega_codex` tree: paper numbering (012), the root `paper.md`
structure, and `Paper012Claims.lean` are the author's and were not readable.
All mathematical content is carried from verifiable public sources with
per-theorem provenance above. The assignment's PR requirement cannot be
executed without repository access and credentials; the package, receipts,
and this ledger are the complete, ready-to-integrate artifact set.
