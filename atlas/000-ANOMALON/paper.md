# Anomalon

**AuthorityEffect:** None. **Version:** 1.0 (2026-12-30), a consolidation. It adds no theorem.
**Records:** [claim ledger](paper_claim_ledger.md) · [change log](paper_change_log.md)

## The question

How can a system learn, from its own failures, which distinctions a demand
forces it to make and which its present way of asking has imposed?

Start with a demand and a presentation. A **report** is what one reading of the
presentation makes available. **Terms** are what must hold between the parties
for a result to count: what may be used and what each party can check. A reader,
a persistent object, a comparison or a common space can each supply part of the
answer without saying so. The system owes an account of where it came from.

Everything below is finite or states its carrier. † marks a claim whose only
source does not compile. ‡ marks a claim that is stated but not proved.

## 1. What a report can answer

A report suffices exactly when the cases it cannot tell apart share an
acceptable answer ([ANM-049](paper_claim_ledger.md#anm-049)). When it does not, a tag repairs it exactly when
conflicting presentations get different tags ([ANM-050](paper_claim_ledger.md#anm-050)). Agreement in pairs is
not agreement altogether ([ANM-051](paper_claim_ledger.md#anm-051)), and repairs can work only as a group
([ANM-052](paper_claim_ledger.md#anm-052)). Invariant reports factor through orbit labels ([ANM-054](paper_claim_ledger.md#anm-054)). A closed
language can leave a distinction only an outside context sees ([ANM-055](paper_claim_ledger.md#anm-055)).

## 2. Obstruction and repair

When a goal survives adding capabilities, failure is described by minimal
obstructions, and success means hitting all of them ([ANM-004](paper_claim_ledger.md#anm-004), [ANM-005](paper_claim_ledger.md#anm-005), [ANM-006](paper_claim_ledger.md#anm-006)).
Search by counterexample finds a cheapest repair ([ANM-007](paper_claim_ledger.md#anm-007), [ANM-009](paper_claim_ledger.md#anm-009)). Without that
monotonicity, obstructions both require and forbid ([ANM-010](paper_claim_ledger.md#anm-010), [ANM-056](paper_claim_ledger.md#anm-056) †). Failures
carry certificates ([ANM-057](paper_claim_ledger.md#anm-057), [ANM-058](paper_claim_ledger.md#anm-058)). Hitting every obstruction still does not
build a repair that runs ([ANM-066](paper_claim_ledger.md#anm-066), [ANM-064](paper_claim_ledger.md#anm-064), [ANM-065](paper_claim_ledger.md#anm-065)), and order of application
matters ([ANM-067](paper_claim_ledger.md#anm-067) †). Every finite obstruction family is realized by a smallest
assignment space ([ANM-062](paper_claim_ledger.md#anm-062), [ANM-063](paper_claim_ledger.md#anm-063)).

## 3. Paths and games

Protected reachability has certificates and a cut law for added capabilities
([ANM-011](paper_claim_ledger.md#anm-011), [ANM-012](paper_claim_ledger.md#anm-012), [ANM-068](paper_claim_ledger.md#anm-068), [ANM-013](paper_claim_ledger.md#anm-013), [ANM-069](paper_claim_ledger.md#anm-069) †). Against an adversary, the sure-win region is
a least fixed point with a matching trap ([ANM-014](paper_claim_ledger.md#anm-014), [ANM-070](paper_claim_ledger.md#anm-070), [ANM-072](paper_claim_ledger.md#anm-072) †). The terms must
require every action to have an outcome ([ANM-071](paper_claim_ledger.md#anm-071)). A player who cannot see the
state needs a plan over possible states ([ANM-015](paper_claim_ledger.md#anm-015), [ANM-044](paper_claim_ledger.md#anm-044)). Asking adaptively can
save exponentially many tests ([ANM-076](paper_claim_ledger.md#anm-076), [ANM-032](paper_claim_ledger.md#anm-032)).

## 4. New operations

A target can be generated exactly when no invariant excludes it
([ANM-016](paper_claim_ledger.md#anm-016), [ANM-079](paper_claim_ledger.md#anm-079)). So an addition helps only if it breaks each such invariant,
and a least addition need not exist ([ANM-077](paper_claim_ledger.md#anm-077) †, [ANM-078](paper_claim_ledger.md#anm-078)). Protection does not
transfer from reachable states to all states ([ANM-017](paper_claim_ledger.md#anm-017)). A lift must preserve
steps and reflect obstructions, or it invents success ([ANM-018](paper_claim_ledger.md#anm-018), [ANM-036](paper_claim_ledger.md#anm-036), [ANM-039](paper_claim_ledger.md#anm-039)).

## 5. Sequences, contexts and memory

Agreement now says little about agreement later ([ANM-020](paper_claim_ledger.md#anm-020), [ANM-090](paper_claim_ledger.md#anm-090)). The coarsest
report that predicts every future is the future equivalence, reached by
refinement ([ANM-019](paper_claim_ledger.md#anm-019), [ANM-021](paper_claim_ledger.md#anm-021), [ANM-082](paper_claim_ledger.md#anm-082) †, [ANM-083](paper_claim_ledger.md#anm-083)). The price of an insufficient report is
the number of extra labels its worst fibre needs ([ANM-085](paper_claim_ledger.md#anm-085), [ANM-087](paper_claim_ledger.md#anm-087) †, [ANM-088](paper_claim_ledger.md#anm-088) †). Joining
two computations needs a specific interface summary ([ANM-022](paper_claim_ledger.md#anm-022), [ANM-084](paper_claim_ledger.md#anm-084)).

## 6. Local pieces and the whole

Local answers glue on trees and under running intersection, and fail on cycles
([ANM-037](paper_claim_ledger.md#anm-037), [ANM-046](paper_claim_ledger.md#anm-046), [ANM-092](paper_claim_ledger.md#anm-092), [ANM-093](paper_claim_ledger.md#anm-093), [ANM-097](paper_claim_ledger.md#anm-097)). A map can hide an incompatibility that was
there before it ([ANM-094](paper_claim_ledger.md#anm-094)). A fixed table of correlations can have no local
account at all ([ANM-099](paper_claim_ledger.md#anm-099)). A verdict that ignores relabeling sees only orbits
([ANM-101](paper_claim_ledger.md#anm-101), [ANM-031](paper_claim_ledger.md#anm-031)).

## 7. Learning and judging evidence

Monotone learning over finitely many facts stops ([ANM-023](paper_claim_ledger.md#anm-023), [ANM-024](paper_claim_ledger.md#anm-024)). Success on
one case does not license the next ([ANM-025](paper_claim_ledger.md#anm-025)), and withdrawing a premise must
remove circular support ([ANM-026](paper_claim_ledger.md#anm-026)). Detectors, gates and votes need stated
joint behaviour ([ANM-030](paper_claim_ledger.md#anm-030), [ANM-045](paper_claim_ledger.md#anm-045), [ANM-102](paper_claim_ledger.md#anm-102), [ANM-103](paper_claim_ledger.md#anm-103), [ANM-104](paper_claim_ledger.md#anm-104)). Averages and finite samples
do not fix a rule ([ANM-038](paper_claim_ledger.md#anm-038)).

## 8. Carrying a correction

This is the question the project is for. One small case is worked. A law carries
a solution to every presentation that satisfies it ([ANM-106](paper_claim_ledger.md#anm-106)). The law is not
necessary ([ANM-107](paper_claim_ledger.md#anm-107)). Banning a restatement of the target cannot be done by
syntax ([ANM-108](paper_claim_ledger.md#anm-108)), and failed cases cannot choose among sound laws ([ANM-109](paper_claim_ledger.md#anm-109)).
A near match shows why each use needs its own check ([ANM-110](paper_claim_ledger.md#anm-110)). Finite probes
cannot discharge a law ([ANM-111](paper_claim_ledger.md#anm-111) ‡). Learning the law from failures, without
being given it, is open ([ANM-112](paper_claim_ledger.md#anm-112) ‡).

## What is checked

| | |
|---|---|
| Claims | 110 |
| Backed by Lean core code built on this move | 95 |
| Resting only on files that do not compile | 12 |
| Lean with a Python test, not rerun | 1 |
| Draft or open | 2 |
| Claims linked to the atlas and DAG | 45 |

19 Lean files in [anomalon_v000/lean](anomalon_v000/lean) do not compile: all 18
that import Mathlib, against Mathlib v4.35.0, and
[OnlineMemory.lean](anomalon_v000/lean/OnlineMemory.lean). Some have pasted
copies or end mid-statement. Their theorem counts are not evidence.

## Open work

- Repair or retire the 19 files that do not compile.
- [35 ranked proof targets](foundations/recovered_mathematics/PHASE3.md) from the recovered claims.
- Discovery of rules from samples (C15-099 and C15-105 in [Phase 2](foundations/recovered_mathematics/PHASE2.md)).
- Carrying a correction without a supplied law ([ANM-112](paper_claim_ledger.md#anm-112) ‡).

## Where things are

| Folder | Holds |
|---|---|
| [lean4](lean4/README.md) | New home for the Lean files, filled as claims are worked through |
| [code](code/README.md), [docs](docs/README.md) | Code with its tests, and supporting documents |
| [anomalon_v000](anomalon_v000/paper.md) | The first formalization, its ledger and draft modules |
| [foundations/recovered_mathematics](foundations/recovered_mathematics/RECOVERY_REPORT.md) | Claims recovered from the discussions, with Lean |
| [foundations/anomalon_aleph_alephir_lean](foundations/anomalon_aleph_alephir_lean) | Essays and merged source dumps, not audited here |
| [foundations/to_review](foundations/to_review) | Drafts on carrying a correction |
| [CHANGE_REGISTER.md](CHANGE_REGISTER.md) | Earlier edits to the foundation question |

Related: the wider [project status paper](../ANA-003-WOLAND/paper_foundation.md)
and [ANA-000-ALEPH](../ANA-000-ALEPH/paper.md).
