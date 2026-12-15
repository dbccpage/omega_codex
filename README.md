# Omega Codex

Genesis to Cosmos studies: one home for the developing account of marks, questions, judgment, witnessing, difference, and persistence.

## New here?

[U1 Genesis](atlas/papers/000_anomalon_cosmos/ANA-003-GEN/education/README.md) brings together the historical lessons and the reconstruction. Its [beginner wiki](atlas/papers/000_anomalon_cosmos/ANA-003-GEN/education/start_here/README.md) teaches each idea through a toy you can hold, then gives the project's exact statement, its status and its limits. It needs no mathematics beyond school arithmetic.

## Setup and review

[CONTRIBUTING.md](CONTRIBUTING.md) gives the local Lean and Rust commands and our user–Codex–friend review loop. We preserve existing files, agree one bounded reconstruction slice before implementing it, and review its result before moving on. The approved mirror and quotient slices and the deferred proposals are recorded there; each completed slice returns to discussion before further reconstruction.

## Current research map

The **[Finite to Continuum monograph](experiments/ana_000_to_continuum/paper.md)** starts with two marks on a sheet, derives what survives finite refinement, and tests when all the readings have one actual state. Its [claim ledger](experiments/ana_000_to_continuum/paper_claim_ledger.md) connects each proof and countermodel to its source.

The [research map and adversarial review](dag/derivations/01_pregenesis/foundation_notes/research_map.md) collects the current repository inventory, the idea DAG rooted at `<>`, legacy source links, and proposed paths. It distinguishes checked results from additional admissions and open witnessing obligations. The map now includes the checked quotient bridge and its information-loss limits. The proposed two-position C2 torsor bridge remains deferred.

## Zero-equivalence and specified preservation

The [zero-equivalence report](dag/derivations/01_pregenesis/foundation_notes/zero_equivalence.md) records the new 62-theorem Lean slice. E is the largest identification relation preserving its declared zero-status; exact values and named readouts have separate descent conditions. Four finite cases, an isolated-edge counterexample, relabeling invariance, and a continuation comparison expose the limits of this characterization. Its [dependency receipt](dag/derivations/01_pregenesis/lean_receipts/zero_equivalence_verification.json) permits only `propext` and `Quot.sound`. The next discussion will adversarially review the coarsest-identification theorem and the four-case classification.

## Approved mirror investigation

The [mirror non-identification slice](dag/derivations/01_pregenesis/der_04/evidence/mirror_non_identification.md) now constructs two models with identical accessible presentation relations and different referent assignments. It proves that an observation-only decoder cannot answer both identity targets correctly, and characterizes when a supplied additional observation suffices. Its 19 Lean theorems and finite code example keep the availability of that extra observation explicit. The result is ready for our next review; it does not authorize a further reconstruction slice.

## Start here

Our current focus is **whether difference can be primary while the identities of its participants remain secondary**.

The [symmetric primitive difference investigation](dag/derivations/01_pregenesis/der_01/evidence/symmetric_primitive_difference.md) now proves that a symmetric two-position relation has a nonconstant, swap-invariant binary distinction while lacking an invariant unary side-labeling into a trivially acted-on Boolean output. Its unique counterpart operation does not privilege either participant. The generic equivalence between irreflexivity and universal relational soundness is checked directly.

The [Lean module](fm/lean/PrimitiveDifference.lean) contains 26 checked theorems and uses Lean core only. A separately admitted transition records a refusal bit; the static relation does not force that behavior. Whether structural obstruction itself deserves the name witnessing remains open.

The earlier [discussion of questions and judgment](dag/derivations/01_pregenesis/foundation_notes/genesis_discussion.md) preserves the candidate with two admitted items and one unary question, followed by the user's challenge that a performed judgment may already assume witnessing. Its formal separability result does not by itself establish an executing or registering subsystem.

## Normal-form contracts

The simplex normal-form contracts and diagrams live in [`omega_engine_normal_forms/`](omega_engine_normal_forms/README.md). The tree comes from `simplex-normal-forms` commit `17a9adfd`. Contract file bytes match that commit. The Rust port that reads them is [`code/rust/src/checks/normal_forms`](code/rust/src/checks/normal_forms); the source Python is kept as an archive copy in [`atlas/papers/080_simplex_normal_forms_source/code/python/`](atlas/papers/080_simplex_normal_forms_source/code/python). AuthorityEffect is None.

## Existing evidence

[Atlas](atlas/atlas.md) · [Claim ledger](atlas/atlas_claim_ledger.md) · [Change log and paper inventory](atlas/atlas_change_log.md).

The [Atlas seed audit claim](atlas/atlas_claim_ledger.md#der-20) describes DER-20 and links to the exact 25-prompt protocol, nine independent conversation histories, model answers, raw requests and responses, source-development transcript, and a response-by-response audit. The run used GPT-6.1 Sol through OpenRouter. Its results concern that finite run and its explicit constructions; no global minimum or physical-universe claim follows.

The [DER-20 migration record](dag/derivations/01_pregenesis/der_20_seed_audit/migration.md) describes source custody, the frozen archive, and the offline verification command.

The [PR 1 review response](dag/derivations/01_pregenesis/der_20_seed_audit/pr1_review_response.md) records the verification repairs and the limit of the first-publication provenance anchor.

## Research discipline

- Record what is supplied, what is admitted, and what follows under those admissions.
- Keep constructions, witnessed acts, and philosophical existence claims distinct.
- Specify the task, allowed alternatives, and comparison rule before claiming a minimum.
- Count capabilities and assumptions even when an encoding combines them into fewer fields.
- State which change a distinction must survive before claiming persistence.
- Develop new Genesis study material here. Treat the earlier PFP location and the 19L57G1 implementation as provenance and references; claims about their current code require a fresh source check.

This repository begins with the study record. It does not yet implement or verify a Genesis-to-Cosmos theory.
