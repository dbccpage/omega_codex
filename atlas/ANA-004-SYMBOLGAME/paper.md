---
title: "ANA-053-SYMBOLGAME"
author: "Jeremy H. Carroll"
version: "v0.2.0"
authority_effect: "None"
---

# ANA-053-SYMBOLGAME

**AuthorityEffect:** None.
**Status:** Draft `v0.2.0`. The paper keeps its ANA-053 name; the folder is `ANA-004-SYMBOLGAME`.

## 1. Scope & Organization

- **Claim ledger:** [paper_claim_ledger.md](paper_claim_ledger.md)
- **Change log:** [paper_change_log.md](paper_change_log.md)
- **Engine and tests:** `code/` (how to run it: `code/README.md`)
- **Formalizations:** `lean/`
- **Programme record:** [REPORT_PROGRAMME.md](REPORT_PROGRAMME.md)

## 2. Claim Hygiene

1. **What it supports:** one small exact game, its executable host, and the Lean statement of the host's optimality check.
2. **What it does not support:** learning, acquisition, discovery, operads, or any claim about what a language model can do.
3. **Narrowest defensible claim:** on a finite weighted graph with rational claims, an accepted dual certificate shows the current vertex values minimise the weighted L1 mismatch.
4. **Next test needed:** a proof that the Rust host computes the Lean model. Today they agree on shared cases (§9).

## 3. Rewriting techniques — consolidated state

The ANA-053 Lean rewriting techniques are consolidated in a single owner,
[`lean/Rewriting.lean`](lean/Rewriting.lean) (namespaces `PFP.Rewriting` and
`SymbolGame.Grammar`), transferred byte-identically (body) from the former
`lean/GrammarRewriting.lean`, which is retired through the consolidation
deletion ledger; two theorems on its limits were added after that. The specification sources remain in `rewriting/`
(`README.md`, `rewriting_strategies_pfp_wire.md`, `rewriting_types.yaml`):
they are prose/YAML specifications, not Lean, and are retained.

The consolidated file compiles standalone under Lean v4.35.0
(`import Std` only; no Mathlib, no `sorry`/`axiom`/`admit` declarations).
Axiom audit of all 33 theorems (kernel `#print axioms`, rerun 2026-12-30):
13 depend on no axioms, 17 on `[propext]` only, 1 on `[propext, Quot.sound]`,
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
  (`rewriting_strategies_pfp_wire.md` §4) is only partly in the Lean file. `Gate`
  names the same 13 characters and a log is indexed by 8 positions (`Fin 8`), but
  each gate is four uninterpreted booleans. The matrix's per-gate rules are prose.
- **The wire is not lossless (T4).** `lossless` recovers the text from the codebook.
  The rendered wire holds only roles and positions: inputs `a` and `b` render
  alike (`wire_drops_text`).
- **Fail-closed has one exception (T9).** `missingRefuses` covers every gate except
  `stravinsky`; a log with no entry for it can still clear (`missing_stravinsky_is_clear`).
- **Newman's lemma is proved in a restricted form (T6):** each step must lower a
  natural-number measure, which is stronger than termination alone.
- **Boundary repair (T5) assumes its two laws.** `boundaryRepair` takes the cancellation
  and square laws as hypotheses; no instance is given.
- **The recognizer (T10) is sound, not complete.** A `false` at finite fuel does not
  show that a string is outside the grammar.
- The specification's companion documents for S(n) and MSS-N rewriting
  strategies (`002_s_n/…`, `003_minimal_symbol_system_n_mssn/…`) do not
  exist as files in this repository at the consolidation base; the links
  in `rewriting/README.md` and in the PFP wire specification are
  dangling references. The GEN wire strategies do exist
  (`rewriting/rewriting_strategies_gen_wire.md`) and their Lean
  transcription is T12.
- The typed contracts in `rewriting/rewriting_types.yaml` are a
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
- These theorems are about the Lean definitions. None is about the Rust engine (§8).

## 4. The game: objects and what it can establish

**Objects.** A finite directed graph without loops or repeated edges; a positive
rational weight w(e) and a rational claim c(e) on each edge. A *section* x gives
each vertex a rational value. The *residual* is r(e) = c(e) - (x(target) - x(source))
and the *defect* is D(x) = sum of w(e)·|r(e)|.

**Solved.** D(x) = 0 exactly when x matches every claim
(`Graph.phi_zero_iff_exact`, Lean).

**Obstructed.** Let y be one rational per edge with zero net flow at every vertex
and |y(e)| <= w(e). Then the pairing of y with any residual is the same number and
never exceeds D. If it equals D(x), no section does better than x
(`Graph.host_check_optimal`, Lean, axioms propext, Classical.choice, Quot.sound).
A positive value shows the claims cannot all be met.

**Every problem can be finished.** For any graph, weights and claims there are a
section and a y that pass the check above (`Graph.certificate_exists`, Lean, same
axioms). So the minimum exists as a rational number, is unique
(`Graph.phi_exists_unique`), and is reached and certified by at most two accepted
moves (`Host.two_moves_decide`). The proof is a Farkas argument over the rationals
(Bartl's induction); it shows that the two moves exist, not how to find them. The
engine has a separate search that does find them (§7), and the host checks what it returns.

**Open.** Neither has been established. A failed or missing check is not an
obstruction, and the engine reports the three cases separately.

**Example.** Three edges around a triangle, each of weight 1 and claim 1, demand a
total rise of 3 around a loop. The section (0,1,2) has defect 3, and y = (1,1,1)
certifies it.

## 5. Moves and their terms

A proposer may `cut` (replace the section, defect not larger, not identical),
`verify_zero`, `verify_dual`, or `retract` (restore the section before an earlier
event; history is kept, and the defect may rise). `assert`, which would change a
claim, is always refused. A proposal names the problem, the parent state and the
state it expects. A refusal is typed and changes no part of the state.

The Lean namespace `Host` models these five moves. In it an accepted cut never
raises the defect (`cut_not_worse`), history only grows (`history_kept`), and after
any sequence of moves a recorded minimum is the true one (`run_sound`), each status is
true of the problem (`status_sound`), and a refused move changes nothing that follows
(`refused_move_is_inert`). The model has no digests, proposer names or log limit. The older `Governor.CutTerms` in the same file
asks for a strict decrease; the engine does not.

**Play need not end.** Equal-defect cuts are allowed, and adding a constant to every
vertex value is one. Two such cuts can alternate until the 500-proposal limit. Refusing
an identical cut stops only the shortest such loop; nothing is learned from it.

## 6. Traces, replay and prompts

A session is the problem and the ordered list of proposals. State is recomputed
from that list, so a stored state is never trusted. Each event binds its parent
event, state digests, section, defect and evidence. A digest identifies bytes: two
isomorphic problems with edges listed in another order have different digests.
Events do not cover rationales or refused proposals, so the replay also reports one
digest of the whole log. Digests are not signatures: anyone can rebuild a consistent
record, so a digest detects a change only against a copy held elsewhere.
The registered prompt `sg.prompt.move/v1` gives an external proposer the problem,
values, residuals, event names and certified minimum. Its reply is a proposal and passes the same host.

## 7. Open questions

- **Finding certificates.** The engine finds them by repeated exact descent: it tries to
  balance the forced edge flows, and where that fails, moves the unbalanced vertices to
  the weighted median. Each step lowers a nonnegative integer, so it ends; this argument
  is on paper only, and no useful step bound is known. Reading each claim whole can take
  more than 100,000 steps on five vertices, so claims are read four bits at a time. If the
  step limit is reached the engine says `SEARCH_EXHAUSTED`, which is not a statement
  about the problem.
- **Refinement.** No proof connects the Rust host to the Lean `Host` model.
- **Literal lengths.** The engine bounds its input so that some optimal section and
  dual always fit its literal limit. That rests on total unimodularity of incidence
  matrices, a classical fact that is not mechanized here; a 63-edge case is tested.
- **Normal forms, operads, antibodies, acquisition.** No result is claimed. The only
  normalisation in the engine is that each rational has one accepted spelling.

## 8. Rewriting inside the engine

The engine replays a declared rewrite path and enumerates reachable terms within a
bound. `closed: true` means the enumeration finished; `closed: false` establishes
nothing about unreached terms. This is tested, not proved, and is separate from the
Lean catalogue of §3.

## 9. Realization and limits

Rust (`code/src`) owns execution. Python (`code/frontend`) validates shape, serves
the API and the page, and computes no game result. The Lean model can be run: it
answers 275 shared cases, whole games among them, and the Rust host must give the same
answers. This is a test, not a formal verification. `code/correspondence.json` states the
evidence for each link and what remains unproved. Weights and claims are at most 96
characters each and 4096 together; `code/README.md` lists every limit.

