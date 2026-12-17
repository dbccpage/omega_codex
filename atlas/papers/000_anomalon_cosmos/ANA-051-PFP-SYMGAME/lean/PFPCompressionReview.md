# ANA-051-PFP-SYMGAME — Reconstruction & Compression Review (updated)

AuthorityEffect: None. GenesisEffect: None. No source file is deleted by this
change; superseded-file deletion is proposed only after the accounted residue
below is reconciled and replacements are accepted.

## What this pass is

A smallest coherent verified kernel library reconstructed from the five
supplied attachments, plus a complete inventory/audit accounting of the
attachments and of the repository `lean/` tree (listing-level for large
files). It is **not** a claim that every one of the 9,351 attachment
declarations was individually ported: the residue is named explicitly below.
Line-count reduction is not presented as verified mathematical equivalence.

## Inventory findings (CHECKED, census script, comment/string-masked)

Attachments: 5 files, 59,651 lines, 2,194,006 B, 9,351 declarations
(def 3,795 / theorem 3,114 / structure 1,339 / inductive 933 / abbrev 102 /
instance 18 / example 48 / axiom 1 / opaque 1), 252 namespaces.
SymbolGame 23,613L/4,078d, Supplement 18,412/2,397, OmegaEngine 13,295/2,346,
NormalForms 3,636/458, GrammarRewriting 695/72.

1. Attachment `SymbolGame.lean` is a concatenation, INVALID as one module:
   imports repeat at line 12979; the PFP half (2,079 decls) is exactly
   428,792 B = repo `PFP.lean` size.
2. Supplement ≈ duplicate of that PFP half: 1,685 exact normalized-decl
   hashes shared Supplement↔SymbolGame (next pair 34); only 502/2,397
   Supplement decls are hash-unique. Exact-duplicate groups: 1,718 groups /
   3,865 decls. Duplicate short names cross-file: 1,718 (`AuthorityEffect`
   ×108, `RefusalCode` ×51).
3. Audit (code-masked): `sorry` SymbolGame 183 (all PFP half) + Supplement
   87, others 0; DRAFT-decl lines 591; axiom `ModeEntered` (SymbolGame:22036),
   opaque `digestLexLE` (23143); `native_decide` 7+12; Float code lines
   51+72. `admit`/`unsafe`/`partial` hits are constructors only. No Mathlib
   import anywhere (Lean/Std/Init.Data.Rat; GrammarRewriting Std-only).
4. Repo `lean/` (30 top entries, listing ref recorded in working inventory):
   PFP002–PFP021 review modules (prior review claims 126 theorems / 205
   checks, equivalence partial, no deletions — supplied, not recomputed);
   `DiscreteCochainRetractionAndInvolutions.lean` (51,329 B) and
   `normal_forms/AlephIR.lean` (21,349 B) are not in the attachments and
   were not fetched in full — UNVERIFIED residue. Grammar/Omega/Supplement
   byte sizes match attachments exactly; NormalForms differs by 1,604 B.

## `pfp/` artifacts

7 entries. `exe_inventory.csv` fetched: one custody row
(`g01_second_checker.exe`, ANA-050 folder 011, NotSigned, SHA256 recorded) —
establishes custody only, no executable spec. Both JUnit files share one
blob SHA: a single historical pytest run (2026-10-02, 19/19
`test_paper011_genesis_g03`) recorded twice — CHECKED as historical record,
establishes nothing about ANA-051 Lean; control strength UNVERIFIED.
`mergedlean.lean` (2,104,057 B), `mergedbin.bin` (232,279 B),
`mergedenvelope..oeos-envelope` (139,457 B): metadata only, UNVERIFIED,
never executed. No PROVED/REFUTED label is earned inside `pfp/`.

## Reconstructed library (all PROVED = kernel-checked, Lean core only)

Nine standalone modules, namespace `Ana051`, no imports (acyclic trivially),
no `sorry`/`axiom`/`admit`/`unsafe`/`partial`/`opaque`/`native_decide`,
exact Int/Nat accounting. Each module header cites the source declarations
mined for it.

| Module | Lines | Theorems | Content |
|---|---:|---:|---|
| SymbolGame.lean | 238 | 26 | G38 alphabet (10+26+`<`/`>`; no `=` glyph, proved), raw vs grammatical, typed packets, admission/refusal, witnessed distinction, presentation-relative equivalence, lift/forget retraction + diagonal non-descent |
| GrammarRewriting.lean | 230 | 16 | Grammar as data, semi-Thue step, rewrite paths, termination by measure, local/global confluence, **Newman (measure form) proved**, normal forms existence/uniqueness, lossless section, boundary repair, adversarial gate |
| ProjectionFidelity.lean | 127 | 19 | Shared factorization theorem: fiber-constancy ⇔ decoder on realized image (unique, no arbitrary total decoder); obstruction witness ⇔ ¬fiber-constant; persistence under postprocessing; joint kernel = intersection |
| PFP.lean | 335 | 36 | Proposal vs `CheckedEvidence` (private constructor, only `check` produces it; claimed receipt provably inert), detector admission, contract (authority none), custody chains, archive replay, failure memory/lessons, gates, reentry iff exact-repair ∧ dual-witness, agent composition, operadic repair arity refusal, workflow DAG acyclicity |
| OmegaEngine.lean | 250 | 26 | Forge/sieve with recomputed defect, scoped receipts, finite budget exhaustion, strict progress, oriented integer triangle: curl, exact ⇔ curl = 0, L1 residual sharp lower bound + attainment, local-not-global |
| DiscreteStructures.lean | 153 | 20 | Signs, signed edges, coboundary, telescoping walks, holonomy, retractions, tower composition |
| NormalForms.lean | 97 | 21 | Abstract normalization system, canonical = fixed point, uniqueness, sign NF, exact cost preservation, retraction NF |
| Examples.lean | 27 | 0 (21 examples) | Executable finite examples + negative controls (`rfl`/`decide`) |
| Frontier.lean | 54 | 0 | CONJECTURE/OPEN Props only, none asserted: braid, harness evolution, general convergence, unweighted Newman, operadic completeness, future faithfulness, Hodge repair |

## Source-to-target crosswalk

| Original | Canonical replacement | Disposition | Proof status |
|---|---|---|---|
| SymbolGame first half (Glyph/Packets/LiftForget/Grammar) | SymbolGame, GrammarRewriting | UNIQUE/SPECIALIZATION, reconstructed | PROVED (kernel) |
| SymbolGame PFP half (= repo PFP.lean size) | PFP, ProjectionFidelity | DUPLICATE of Supplement; spine reconstructed | PROVED spine; residue UNVERIFIED |
| Supplement (PFP11–22, IG02–10, Modes, B0–B19) | PFP, Frontier | DUPLICATE (1,685 shared hashes) + OPEN; 502 hash-unique decls not individually ported | OPEN/UNVERIFIED residue |
| GrammarRewriting attachment | GrammarRewriting | UNIQUE+EXECUTABLE, cleanest source (0 sorry/admit/axiom) | PROVED incl. Newman measure form |
| OmegaEngine attachment | OmegaEngine, DiscreteStructures | SPECIALIZATION+EXECUTABLE (0 sorry, 25 examples) | PROVED spine incl. triangle |
| NormalForms attachment | NormalForms, DiscreteStructures | UNIQUE | PROVED spine |
| PFP002–PFP021 repo modules | retained as-is | UNIQUE distillation/OPEN, contents not refetched | supplied, UNVERIFIED here |
| DiscreteCochainRetractionAndInvolutions.lean, normal_forms/AlephIR.lean | DiscreteStructures (partial theme) | not in attachments, unfetched | UNVERIFIED residue |
| pfp/mergedlean.lean, mergedbin.bin, envelope | none | OBSOLETE/DUPLICATE candidate, metadata only | UNVERIFIED |
| pfp JUnit pair, exe_inventory.csv | none | historical record / custody row | CHECKED-historical |

Equivalence claims: duplicate status above rests on exact normalized
declaration hashes (identity of text modulo whitespace/comments), not on
name similarity. Reconstructed theorems are new kernel-checked statements
mined from named source declarations; they are not claimed definitionally
equal to source statements where adaptations are noted in module headers
(e.g. packet payload, productions as association list, `Realized→Image`).

## Validation

Toolchain: pinned Lean v4.33.0, core only.
`lean <Module>.lean` for each of the nine staged modules: all compile clean
(9/9, exit 0). Examples/negative controls execute via `rfl`/`decide` during
compilation. `#print axioms` on 33 main theorems across slices: only
`propext`, `Quot.sound`, and `Classical.choice` where the source used it
(decoder construction, obstruction extraction); several main theorems
(Newman, joint kernel, check soundness, claimed-receipt inertness, DAG
acyclicity, sieve soundness) depend on no axioms. No `sorryAx`.
Downstream consumers / external theorem-name compatibility: NOT verified —
private theorems are rare in sources, so the compat surface is nearly
everything; compatibility declarations are owed before any deletion.

## Compression receipt (exact integer pairs)

| Metric | Before (attachments) | After (this library) |
|---|---:|---:|
| Lean files | 5 | 9 |
| Lean lines | 59,651 | 1,511 |
| Declarations (def/struct/inductive/abbrev) | 6,169 | 146 |
| Theorems | 3,114 | 164 |
| Executable examples | 48 | 34 |
| Duplicate declarations identified | 3,865 in 1,718 exact groups | 0 in library |
| Shared general theorems introduced | — | factorization iff, Newman, joint-kernel, custody/replay, triangle exactness (5 spines) |
| Unresolved obligations | 270 sorry + 591 DRAFT lines | 7 Frontier Props, labelled |
| Compilation failures | SymbolGame concatenation INVALID as module | 0/9 |
| Downstream compatibility failures | unknown | unverified (owed) |

Line compression ratio (after : before) = **1511 : 59651** exactly.
This ratio measures the verified kernel against the attachment corpus; it
does not assert that the unported residue (502 hash-unique Supplement
decls, repo-only DiscreteCochain/AlephIR/PFP002–021 contents, mergedlean)
is mathematically contained in the kernel. That residue remains in place,
accounted above, and blocks any source deletion until reconciled.
