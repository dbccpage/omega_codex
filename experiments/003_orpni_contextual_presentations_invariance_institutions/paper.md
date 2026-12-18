# ORPNI-002 completed: contextual presentations, invariance, and institutions

**Date:** 2026-12-17
**Status:** recovery complete for the mathematical core; the empirical programme in the source document remains open and unchanged.
**Formal artifact:** `lean/ContextualPresentations.lean` — a genuine import-based formalization: it imports seven Aleph owner modules and adds new bridge theorems on top. Compiled with the repository's pinned toolchain `leanprover/lean4:v4.33.0` against an assembled closure of those modules (plain `lean`, `LEAN_PATH` at the assembled root — the standalone-build practice recorded in the repository's receipts): 0 errors, 0 warnings, no `sorry`; embedded `#print axioms` census: `propext`, `Quot.sound`, and `Classical.choice` only in `fiber_policy_iff_common_action` (its finite witnesses are choice-free).
**Companion ledgers:** `paper_claim_ledger.md`, `paper_change_log.md`.

## 1. Scope and method

The source document (`orpni-002_contextual_presentations_invariance_institutions_2026-10-30.md`) is preserved unchanged. This paper records what the existing Aleph mathematics already supplies for its mathematical claims, what had to be composed, and what remains open. Nothing here validates the DOWN observations, the product-defect reading, or any empirical hypothesis in the source document.

Recovery method. The repository is private and the sandbox has no clone credentials, so a full `lake build Aleph` was not reproduced. Instead the dependencies of the imports were assembled locally module-by-module (23 Aleph modules fetched at main `e47dfa4f`, compiled bottom-up into `.olean` files with the pinned toolchain, and the experiment file compiled against that assembled root with `LEAN_PATH` — the repo's own recorded practice). The experiment file therefore GENUINELY IMPORTS the owners listed in §2; every bridge theorem below is kernel-checked against the real owners, not against restatements. The assembled-closure file list and per-module compile receipts are recorded in the change log.

## 2. Imported owners

| Owner module | Content exercised by this experiment |
|---|---|
| `Aleph.«0.0.0.0.2.Reports»` | `Report`, `Demand`, `Occasion`, the one-valued report `pi`, `keepCase`, `cases_distinct`, `report_identifies` |
| `Aleph.«0.0.0.0.3.Obstruction»` | `O`, `Factors`, `O_blocks_factors`, `ReportKernel`, `RealizedReportFiber`, `realized_fiber_decode_iff`, the occasion witness `occasion_obstruction` |
| `Aleph.«1.2.0.0.41.ReportDescent»` | `Descends`, `FibreConstant`, `descends_iff_fibre_constant` (constructive on `Fin n` records), `two_records_one_report`, the reunion witnesses |
| `Aleph.«1.2.0.0.30.LocalCompatibility»` | `local_section_compatibility_necessary`, `three_window_frustrated_parity_obstruction` |
| `Aleph.«0.3.5.0.0.Paper001Contextual»` | `swap_not_descends`, `same_report_differs_after_swap`, `noninvariant_first_token_separates`, `invariant_export_blind`, `internal_check_is_not_completeness`, `verifyFrom`/`tip`/`completeAgainst`, the relabeling orbit |
| `Aleph.«0.3.5.1.0.Paper002Institutions»` | `chainSat` pair-locals vs joint emptiness, `collision_blocks`, `vote_count_inconsistent`, `inAll` shared/opposed actions, `relative_non_identification` |
| `Aleph.«0.2.4.9.0.InstitutionRecovery»` | `recoverable_iff_fiber_constant`, `side_recovery_iff`, `relative_non_identification`, `joint_action_respects_each_constraint` |

Referenced but not imported: `Aleph.«0.4.3.0.0.PresentationTransport»` (owner of the bundled `Bij`/`compare_sent`/`obstruction_transport`/`descent_transport` shapes; its import chain reaches `WitnessedDifference.WitnessedIdentityGroupoid` and `UniversalImageDescent`, outside this slice's closure) — the comparison-only translation layer below is NEW WORK in that shape, not a restatement. `Aleph.«0.4.4.0.97/98/99»` are not Lake targets (per the Aleph README) and are not relied on.

## 3. New bridge theorems (kernel-checked against the imports)

- **Translation layer** (`Bij`, `Presentation`, `Translation`, `send`/`pull` with both round-trip laws, `compare_sent`): the comparison-only reduced shape.
- **`satisfaction_condition`** — the finite analog of the institution satisfaction condition: along a translation, `phi (translated comparison of the translated pair) ↔ phi (original comparison)`, i.e. `Mod(σ)(M') ⊨ Sen(σ)(φ) ↔ M' ⊨ φ` at the level of comparison results.
- **`obstruction_transport`** — a witnessed obstruction holds at the translated pair under the pulled-back demand exactly when it holds at the original pair, in both directions.
- **`constant_report_invariant_yet_obstructing`** — the constant report is invariant under every endomap and still obstructs the case-keeping demand (S-02 boundary).
- **`fiber_policy_iff_common_action`** — the institutional fiber theorem (E-01) in both directions, with finite witnesses `opposed_actions_no_policy` and `shared_action_policy`.
- **`parity_side_record_refines`** — the imported `side_recovery_iff` applied to a concrete compression: parity plus the value recovers the value; parity alone does not.

## 4. Does the satisfaction condition recover an institution?

The source document asks whether the standard compatibility condition `M' ⊨_Σ' Sen(σ)(φ) ⟺ Mod(σ)(M') ⊨_Σ φ` can be recovered from existing presentation and transport laws. On the recovered mathematics:

**What holds.** Along a *translation* — a carrier bijection and a readout bijection commuting with the comparison report — the condition holds in both directions, for obstruction verdicts (`obstruction_transport`) and for sentence satisfaction (`satisfaction_condition`). This is exactly the covariance/equivariance reading of calibrated invariance in the source document's §4.2, with `T_τ` the readout bijection.

**What does not hold without further hypotheses.** A non-invertible change of presentation does not support the condition. The imported projection-plus-swap example (`same_report_differs_after_swap`, `swap_not_descends`) exhibits two carriers with the same projection whose post-operation presentations differ; there is no well-defined `Sen(σ)` on report values at all, so no satisfaction condition can even be stated. The constant report satisfies every invariance test and keeps no sentence discriminable.

**Additional hypotheses identified.** For an Aleph presentation family to constitute an institution in the full sense, the missing pieces are: (i) a signature category with functorial `Sen` and `Mod` (Aleph supplies the objects — bundled presentations — and the arrows — witnessed presentation isomorphisms — but no signature category is defined in the buildable aggregate); (ii) invertibility of the presentation change (bijections on carrier and readout, commuting); (iii) a satisfaction relation defined on comparison results rather than raw outputs. Under (i)–(iii) the condition is a theorem, not an assumption; without them it is unsupported. This is the precise content of the instruction "do not assume every Aleph presentation constitutes an institution."

## 5. Local compatibility versus global coherence (imported and exercised)

Overlap agreement is *necessary* for a global section (`local_section_compatibility_necessary`) and *not sufficient*: the three-window parity frustration is pairwise compatible on every shared vertex with no global assignment (`three_window_frustrated_parity_obstruction`); the paper-002 chain constraints are pairwise satisfiable and jointly empty (`pair_locals`, `joint_chain_empty`); a local chain check passes on a truncated history while the pinned tip separates (`internal_check_is_not_completeness`). All three are imported and exercised by the file's witnesses.

## 6. Finite examples (executed)

Compiled at `v4.33.0`; the file's thirteen `#eval` witnesses all print `true`:

- **Successful transport.** `base_obstruction` at `(true, false)/(false, true)`, moved by the negation translation to `(false, true)/(true, false)` (`transported_obstruction`).
- **Failed invariance / failed descent.** The projection identifies `(false, false)` and `(false, true)` while the swap separates their presentations; relabeling the carrier flips `firstIsZero`.
- **Local vs global.** `verifyFrom` passes on the truncated ledger while `completeAgainst` fails; pair constraints satisfiable with `chainSat` jointly empty.
- **Institutional fibers.** `inAll [[0],[1]] 0 = false` against `inAll [[0,1],[0,2]] 0 = true`; `vote_count_inconsistent`; the reunion report descends for separations and not for people (`reunion_witness`).

## 7. Boundaries

No claim is made that any application's implementation behaves as modeled, that institutions in the wild satisfy or violate the fiber condition, or that the finite analog of the satisfaction condition constitutes an institution-theoretic result about the classical definitions. The empirical claims (O-01..O-04, H1–H5), the cost problem, and the compression-failure hypothesis of the source document are untouched and remain OPEN. Claim-by-claim status: `paper_claim_ledger.md`.
