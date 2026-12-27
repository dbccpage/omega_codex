# ANA-053 Rewriting Consolidation — Coverage Ledger

**AuthorityEffect:** None.
**Base:** live main `dcf97bc1703a846237c51de9a7107deaf392af33` (re-pinned at pass start).
**Consolidated owner:** `atlas/ANA-053-SYMBOLGAME/lean/Rewriting.lean` (new).
**Source owner retired:** `atlas/ANA-053-SYMBOLGAME/lean/GrammarRewriting.lean`,
blob `346757c6c9285f0baf6606878b46fc84b82d02fb` (byte-verified locally against the fetched body).

## Transfer identity

The consolidated file is `import Std` + a consolidation header comment +
the **byte-identical body** of `GrammarRewriting.lean` after its own
`import Std` line (verified programmatically: staged body == source body,
exact string equality). Therefore every source declaration appears exactly
once in the consolidated file with an identical statement and proof; no
declaration was edited, renamed, strengthened, or dropped. Declaration
census: **90 top-level declarations** (33 `def`, 31 `theorem`, 15
`inductive`, 10 `structure`, 1 `abbrev`), plus 1 `private def`
(`trace1Result`) and 2 `#guard` executable checks in the GenesisWire
section, and the source's own 7 trailing `#print axioms` commands — all
carried over.

## Technique coverage (specification → consolidated declarations)

Specification sources: `lean/rewriting/README.md` (blob
`bb9a2ca283deff67c785af4bae364c19a21b93d9`),
`lean/rewriting/rewriting_strategies_pfp_wire.md` (blob
`85568dc9ae3e51bd27463033a1d1356e2e6e3fdd`),
`lean/rewriting/rewriting_types.yaml` (blob
`ebc7758e025191f373b1e19b781e0175452f0301`). All three are prose/YAML
specifications containing **zero Lean declarations**; the coverage below is
at technique level, mapping each specified technique to the consolidated
declarations that embody it.

| Spec technique (source) | Consolidated declarations | Status |
|---|---|---|
| Γ38 wire substrate, Tier S/H/D stratification (wire §1, §1.1) | `Dialect` (strict/headWord/directive), `Letter`, `Input`, `payload`, `inscription`, `flat` | covered |
| Prompt expansion P → P⋆ (§2, rules 1–2) | `Prompt`, `expand`, `Tree`, `cardinality` | covered |
| Two-signal danger gate, gate receipt (§2 rules 3) | `Gate`, `Signals`, `fires`, `Clear`, `missingRefuses`, `Receipt`, `Refusal`, `sealResult`, `pass` | covered (Lean form: 8-stage gate; see paper §3.2 for the 13-gate fence) |
| S(n) retraction identity & non-descent (§2 rule 4) | `Section`, `cancel`, `descend`, `composite`, `rewrite09`, `outside`, `section_injective`, `nonDescent_iff` | covered |
| Polygraph rewriting, critical peaks, Newman confluence, termination weight (§3) | `Path`, `Path.append`, `Join`, `newman` (termination is a hypothesis `drop`, not a proved weight function — as in source) | covered as stated in source |
| Semi-Thue / contextual packet rules (MSS-N substrate) | `Word`, `Packet`, `SemiThue`, `AtRule` | covered |
| Boundary wire `mss-boundary-v1`, byte-exact spans, codebook, receipt guarantees (README §§1–3; types.yaml) | `Role`, `Span`, `Entry`, `book`, `decode`, `texts`, `lossless`, `wire`, `Boundary`, `Codec`, `noCollision` | covered (Lean embodiment; YAML/Pydantic contracts themselves stay in `lean/rewriting/`) |
| Observational sameness / replay (PG1–8 block) | `Internal`, `Same`, `quiescent`, `forcedLift`, `replayNecessary` | covered |
| Digit normalization & boundary repair | `normalizeDigits`, `leadingZero`, `boundaryRepair` | covered |
| Grammar recognition for genesis/pre-genesis EBNF (conformance suites in `rewriting/`) | `SymbolGame.Grammar.*` (11 declarations, T10) | covered |
| Future-sensitive rewrite contracts | `partialStep`, `observe`, `Future`, `future_stable`, `future_of_stable`, `refusal_separates`, `path_preserves_future` | covered |
| Genesis wire strategies G1–G10 (`rewriting/rewriting_strategies_gen_wire.md`) | GenesisWire section, 20 declarations + 2 `#guard` checks (T12) | covered |
| Woland Retinue 13-gate verification matrix (wire §4) | — | **NOT covered in Lean** (spec prose only; fenced in paper §3.2) |
| Legacy ADR consolidation mapping (wire §5) | — | document-level claim about retired legacy docs; no Lean content |

## Duplicates / other owners checked

- Repo-wide search: `SemiThue` occurs in exactly one file
  (`GrammarRewriting.lean`); `PFP.Rewriting` namespace occurs in exactly
  one Lean file. No competing Lean owner of these techniques exists.
- No importer of module `GrammarRewriting` exists in the repo (search hits
  are prose mentions in ANA-000 audit documents and a work-register CSV);
  the transfer strands no consumer.
- `fm/lean` generic rewriting owners (`Math/Computation/Rewriting.lean`,
  `WordRewriting.lean`, `TuringRewriting.lean`,
  `Math/Computability/FiniteCompiler/Rewriting.lean`,
  `Math/Computability/ConfluenceFlip.lean`) are generic word/term
  rewriting — statement-level different techniques, not duplicates; cited
  in paper §3.2, not moved.
- Other ANA-053 `lean/` files (`SymbolGame.lean`, `Supplement.lean`,
  `PFP.lean`, `OmegaEngine.lean`, `DiscreteCochainRetractionAndInvolutions.lean`,
  `PFP016*`) contain no `PFP.Rewriting` namespace and no Newman/confluence
  declarations (repo search); `lean/pfp/mergedlean.lean` is a merged
  envelope artifact, not a technique owner.
