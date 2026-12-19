# ORPNI-001 completed: observer-relative presentation non-identifiability

**Date:** 2026-12-17
**Status:** the experiment's mathematical content is recovered by genuine imports from the existing Aleph mathematics and extended with composition bridges; the empirical programme is unchanged.
**Formal artifact:** `lean/ObserverNonidentifiability.lean` — import-based: eight Aleph owner modules imported, new bridges composed on top. Compiled with the repository's pinned toolchain `leanprover/lean4:v4.33.0` against an assembled closure (plain `lean`, `LEAN_PATH` at the assembled root): 0 errors, 0 warnings, no `sorry`; axiom census `propext`, `Quot.sound`, plus `Classical.choice` only inside the fenced subtype-decoder converse (matching its owner).
**Companion ledgers:** `paper_claim_ledger.md`, `paper_change_log.md`.

## 1. Scope and method

The source note (`observer_relative_presentation_nonidentifiability_2026-10-30.md`) is preserved unchanged. Its claims C1–C14 were already atomized and formalized into Aleph at `Aleph.«0.2.3.1.7.ObserverRelativeNonidentifiability»` (whose header records exactly this provenance). That owner module is IMPORTED here together with its dependency closure (assembled locally at main `e47dfa4f`, compiled bottom-up with the pinned toolchain). The new work is composition only. No privileged observer, universal representation, or external container is introduced: every carrier in the file is a parameter of the theorem that uses it.

## 2. Imported owners

| Owner module | Content exercised by this experiment |
|---|---|
| `Aleph.«0.0.0.0.3.Obstruction»` | `O`, `Factors`, `Cert`, `ReportKernel`, `RealizedReportFiber`, `realized_fiber_decode_iff`, `O_blocks_factors`, `demand_descends_to_realized_fibers`, `empty_source_no_pair/no_factors`, `emptyReport`/`emptyAnswer`, the occasion witness |
| `Aleph.«0.0.0.0.4.Refinement»` | `Joint`, `joint_eq_iff`, `joint_adequate`, `adequate_preserves` |
| `Aleph.«0.2.3.1.7.ObserverRelativeNonidentifiability»` | the C2/C5/C7/C10 residue: `FiniteModel`, `M0`/`M1`, `transcript`, `reverseAnswer`, `transcript_agree`, `reverse_answer_disagree`, `no_decoder_over_uncoupled_class`, `Residual`/`Identifiable`/`identifiable_iff`, `transcript_residual_not_identifiable`, the coupling boundary (`Coupled`, `M0_not_coupled`, `coupled_transcript_identifiable`), one-bit receipts (`one_bit_receipt_separates_pair`, `constant_receipt_fails`, `one_bit_cannot_separate_three`), conditional minimum completion |
| `Aleph.«1.2.0.0.34.MirrorNonIdentification»` | the two-model completion criterion pattern (`decodes_iff_fiber_constant`, `extra_observation_completion`, `constant_extra_fails`) |
| `Aleph.«1.2.0.0.41.ReportDescent»` | `Answers`, `answers_iff_joint_descent`, `memory_separates` (owner proves the biconditional constructively on `Fin n` carriers) |
| `Aleph.«1.2.0.0.46.SummarySufficiency»` | `iterStep`, `summaryClosed_iter`, the Hadamard phase-erasing counterexample (`hadamard_magnitude_summary_insufficient`, `signed_summary_sufficient`) |
| `Aleph.«0.2.4.9.0.InstitutionRecovery»` | `side_recovery_iff` (multi-observer refinement) |
| `Aleph.«0.0.0.0.2.Reports»` | `Report`, `Demand`, the occasion witness |

Fenced (referenced, not imported): `Aleph.«0.2.1.3.2.ImageFactorBridge»` — its chain reaches `0.2.3.1.3.FiberDescent` → `0.2.3.1.0.QuotientDescent` → `1.2.0.0.8.ObsDescent` → the `0.0.2.3.x` family, outside this slice's closure. Its residue is restated in the file's clearly marked `Orpni001.Fenced` namespace, composed from the imported obstruction pieces (the subtype-decoder block plus `empty_source_two_encodings`).

## 3. The distinction lattice (each item an imported theorem or a checked bridge)

- **Observational indistinguishability vs identity.** Imported `pi_erases_occasion` (owner `Aleph.«0.0.0.0.2.Reports»`): the occasion report identifies `alpha` and `omega` while they are distinct. Equal reports never imply equal carriers.
- **Realized-image reconstruction vs total reconstruction.** Fenced block `empty_source_two_encodings`: on the empty carrier, no `O` pair exists, total reconstruction (`Factors` on the ambient codomain) is impossible, and yet reconstruction over `RealizedReportFiber` and over `SubtypeImage` both exist. The two decoders' domains are distinct carriers (`subtype_decoder_iff_fiber_constant`).
- **Reconstruction by admitted operations.** Bridge `memory_reconstruction_requires_joint_descent`: an actor keeping a memory beside the report forces the demand to descend through the joint `(q, m)` — reconstruction by admitted operations is joint refinement with the operations' records (owner `Aleph.«1.2.0.0.41.ReportDescent»` proves the biconditional on `Fin n`; the generic choice-free direction is the bridge).
- **Nonidentifiability under multiple observers.** Bridge `demand_factors_joint_iff`: the demand factors through the joint of two admitted reports iff it is constant on the fibers of each. A second observer helps exactly to the extent that its fibers refine the demand (owner `side_recovery_iff`).
- **One-sided non-identifiability.** Imported C5: `M0`/`M1` agree on A's entire transcript and disagree on B's reverse answer; `no_decoder_over_uncoupled_class` blocks every decoder; the residual contains both reverse values and the query is not identifiable, by the exact criterion `identifiable_iff` (nonempty class + constant on it).
- **Coupling boundary.** Imported: adding the coupling law flips the verdict on the same transcript (`coupled_transcript_identifiable`); `M0_not_coupled` shows the law is not automatic. Its absence in C5 is load-bearing.
- **One-bit receipts.** Imported: a discriminating one-bit B-side receipt separates the fixed pair; a constant receipt does not; three distinct reverse values defeat every one-bit receipt. Fixed-pair sufficiency, no universality.
- **Two-model completion.** Bridges `two_model_decoding_requires_separation` / `two_model_decoding_of_separation` recover the imported MirrorNonIdentification pattern (`extra_observation_completion`) as standalone statements.
- **Stable future distinguishability and irreversible erasure.** Imported `summaryClosed_iter` plus bridge `erased_stays_erased`: what a step-closed presentation identifies stays identified downstream at every horizon; the imported Hadamard counterexample shows the erased phase is required after one step (energies 4 vs 0) and never returns.
- **Joint refinement and correction.** Bridge `correction_after_obstruction`: after a witnessed obstruction, the joint report both factors the demand and separates the witnessed pair.

## 4. Carrier scoping

The assignment's rule that a carrier used in a formal theorem must be explicitly scoped to that theorem is satisfied structurally (every `X`, `R`, `Q`, `M` is a binder of its own declaration) and made checkable by the bridge `no_decoder_needs_no_carrier_terms`: for every carrier, every report and every demand, one witnessed `O` pair blocks total reconstruction — no finiteness, decidability, or other term on the carrier is used.

## 5. Finite witnesses (executed)

Compiled at `v4.33.0`; the file's ten `#eval` witnesses print the transcript pair `(visible, hidden)` in both models (agreement), the reverse-answer disagreement, `reverseChanges` true in `M1` and false in `M0`, and the Hadamard erasure (summaries equal, downstream energies 4 vs 0).

## 6. Smallest counterexamples preserved

The occasion pair (two cases, one-token report); the two-model class `M0`/`M1`; the empty carrier (realized-image reconstruction exists while total reconstruction does not); the three-value pigeonhole against one-bit receipts.

## 7. Boundaries

The residual `R(E_A; q)` remains a compatible-output set: no cohomological, irreducibility, or metric reading is claimed (C6/C8 fences stand, as the owner's header records). Conditional minimum completion is owner-proved for `Nat` cost and non-unique in general; the sharp C9 problem (existence of a completing extension in a permitted family; a cost separating extensions) remains OPEN. Nothing here identifies a reverse view, validates the app report, or claims novelty over established identifiability theory. Claim-by-claim status: `paper_claim_ledger.md`.
