---
title: "ANA-053-SYMBOLGAME"
author: "Jeremy H. Carroll"
version: "v0.0.0.1"
authority_effect: "None"
---

# ANA-053-SYMBOLGAME

**AuthorityEffect:** None.
**Status:** Draft scaffolding (`v0.0.0.1`); §3 added at the rewriting consolidation (see `paper_change_log.md` in the consolidation report — the change log itself is not edited by this pass).

## 1. Scope & Organization

- **Claim ledger:** [paper_claim_ledger.md](paper_claim_ledger.md)
- **Change log:** [paper_change_log.md](paper_change_log.md)
- **Code & tests:** `code/`, `code/tests/`
- **Docs & formalizations:** `docs/`, `lean/`

## 2. Claim Hygiene

1. **What it supports:** Initial package layout and claim/change tracking stubs for `ANA-053-SYMBOLGAME`.
2. **What it does not support:** Any mathematical, architectural, or empirical claims (none authored yet).
3. **Narrowest defensible claim:** Directory and stub documentation structure for `ANA-053-SYMBOLGAME` are present on disk.
4. **Next test needed:** Populate `paper.md`, `paper_claim_ledger.md`, `code/`, and `lean/`, then run targeted checks on the added artifacts.

## 3. Rewriting techniques — consolidated state

The ANA-053 Lean rewriting techniques are consolidated in a single owner,
[`lean/Rewriting.lean`](lean/Rewriting.lean) (namespaces `PFP.Rewriting` and
`SymbolGame.Grammar`), transferred byte-identically (body) from the former
`lean/GrammarRewriting.lean`, which is retired through the consolidation
deletion ledger. The specification sources remain in `lean/rewriting/`
(`README.md`, `rewriting_strategies_pfp_wire.md`, `rewriting_types.yaml`):
they are prose/YAML specifications, not Lean, and are retained.

The consolidated file compiles standalone under Lean v4.35.0
(`import Std` only; no Mathlib, no `sorry`/`axiom`/`admit` declarations).
Axiom audit of all 31 theorems (kernel `#print axioms`, consolidation pass):
13 depend on no axioms, 15 on `[propext]` only, 1 on `[propext, Quot.sound]`,
and 2 on `[propext, Classical.choice, Quot.sound]` —
`PFP.Rewriting.diagonal_refused_under_irreflexive` and
`SymbolGame.Grammar.suffixes_sound`. Those two footprints are inherited from
the source file, not introduced by the consolidation, and are fenced here
rather than laundered: the consolidated module is **not** choice-free.

### 3.1 Technique catalogue (exactly the techniques in `lean/Rewriting.lean`)

| # | Technique | Consolidated declarations |
|---|---|---|
| T1 | Wire inscription; flat-packet refusal | `Letter`, `Input`, `payload`, `inscription`, `flat` |
| T2 | Observational sameness; replay necessity | `Internal`, `Same`, `quiescent`, `forcedLift`, `replayNecessary` |
| T3 | Semi-Thue packet rewriting, rules in context | `Word`, `Packet`, `SemiThue`, `AtRule` |
| T4 | Boundary wire `mss-boundary-v1`: dialects, roles, byte spans, codebook, lossless decode, wire rendering | `Dialect`, `Role`, `Span`, `Entry`, `book`, `decode`, `texts`, `lossless`, `wire` |
| T5 | Boundary codec; digit normalization; boundary repair | `Boundary`, `Codec`, `noCollision`, `normalizeDigits`, `leadingZero`, `boundaryRepair` |
| T6 | Polygraph paths and confluence (Newman's lemma form) | `Path`, `Path.append`, `Join`, `newman` |
| T7 | Section retraction and S(n) descent; licensed rewrite; non-descent law | `Section`, `cancel`, `descend`, `composite`, `rewrite09`, `outside`, `section_injective`, `nonDescent_iff` |
| T8 | Prompt expansion `P → P*`, sub-prompt trees | `Prompt`, `expand`, `Tree`, `cardinality` |
| T9 | Gate evaluation and sealed receipts; fail-closed refusal | `Gate`, `Signals`, `fires`, `Clear`, `missingRefuses`, `Receipt`, `Refusal`, `sealResult`, `pass` |
| T10 | Genesis / pre-genesis grammar recognition (EBNF productions, fuelled recognizer, conformance cases) | `SymbolGame.Grammar.Expr`, `production`, `Matches`, `strip`, `suffixes`, `recognizes`, `strip_sound`, `suffixes_sound`, `Case`, `cases`, `mismatches` |
| T11 | Future-sensitive rewrite contracts (partial steps, observational futures) | `partialStep`, `observe`, `Future`, `future_stable`, `future_of_stable`, `refusal_separates`, `path_preserves_future` |
| T12 | Genesis wire rewriting strategies G1–G10 (regime state, item/event admission, diagonal refusal, sealing; two executable `#guard` checks) | `GenesisState`, `GenesisState.empty`, `GenesisState.snapshot`, `GenesisItem`, `GenesisEvent`, `GenesisError`, `isDiagonal`, `applyItem`, `applyDelta`, `stepEvent`, `sealGenesis`, `supply_preserves_state`, `admitDatum_dedup_idempotent`, `admitDatum_occurrence_grows`, `unadmitted_form_refused`, `diagonal_refused_under_irreflexive`, `sealGenesis_blocks_unsatisfied`, `sealGenesis_ok_of_sat` |

### 3.2 What the catalogue does **not** claim

- The specification's Woland Retinue **13-gate verification matrix**
  (`rewriting_strategies_pfp_wire.md` §4) has no Lean counterpart in the
  consolidated file: the Lean `Gate` type is an 8-stage gate (`Fin 8`
  indexed), not the 13 character gates. The 13-gate matrix remains
  specification prose only.
- The specification's companion documents for S(n) and MSS-N rewriting
  strategies (`002_s_n/…`, `003_minimal_symbol_system_n_mssn/…`) do not
  exist as files in this repository at the consolidation base; the links
  in `lean/rewriting/README.md` and in the PFP wire specification are
  dangling references. The GEN wire strategies do exist
  (`rewriting/rewriting_strategies_gen_wire.md`) and their Lean
  transcription is T12.
- The typed contracts in `lean/rewriting/rewriting_types.yaml` are a
  Python-side (Pydantic) contract catalogue; the Lean file embodies the
  same span/partition/wire concepts (T4) but is not a translation of the
  YAML, and `rewriting_types.py` named in the README is not in-tree.
- Generic rewriting owners elsewhere in the estate are **not** PFP
  prompt-rewriting owners and are not consolidated here: `fm/lean`
  `Math/Computation/Rewriting.lean`, `Math/Computation/WordRewriting.lean`,
  `Math/Computation/TuringRewriting.lean`,
  `Math/Computability/FiniteCompiler/Rewriting.lean`, and
  `Math/Computability/ConfluenceFlip.lean` cover generic word/term
  rewriting and confluence. No `fm/lean` file owns the PFP/SymbolGame
  prompt-rewriting techniques above.
- Nothing in this section promotes any claim in
  `paper_claim_ledger.md`; that ledger still contains only its initial
  scaffolding row and is not updated by this pass.
