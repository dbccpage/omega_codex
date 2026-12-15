# OP-18 review: prototype oracle vs live Moscow operads

**AuthorityEffect:** None
**authorized_by:** null

**Terms:** This review `holds_on` direct source comparison of the two
implementations below at the v013 implementation base. It
`supplies_terms` the v014 OP-18 port-binding milestone
(`07_roadmap_v013_v025.md`). No adapter is added by this review.

## The two implementations

| | Prototype (independent oracle) | Live (owner) |
|---|---|---|
| Path | `experiments/pfp/operads/code/pfp_operads/subcolours.rs` | `code/rust/omega_engine/moscow/operads/src/subcolours.rs` |
| Package | std-only single file, `rustc --test` | workspace member `omega_moscow_operads` |
| License | (PFP experiment; standalone Woland manifests declare `MIT OR Apache-2.0`) | `PolyForm-Noncommercial-1.0.0` |
| Binding | string constants: ten `C_10` bases, eight settled subcolours, five facet names | typed operations bound to `omega_operad_canon::{OperadColour, TermsFacet, SUBCOLOUR_SCHEMAS}` (`code/rust/protocol/operad_canon/`) |
| Input type | `&str` | `serde_json::Value` (JSON intake boundary) |
| Parity evidence | nine string-compatible cases asserted in Rust; the JSON non-string case (`42` → `OI2_PORT`) belongs at a JSON intake boundary and is inapplicable at the prototype's type level | `tests/parity_vectors.rs`: 17 `subcolours_op18` cases (`port_base`, `strict_sub`, `exact_sub`, `tree_refines`, `facet_names`, `lifecycle`) against the canon parity vectors |

Both check the ten base colours, the eight settled subcolours
(`Audit.hype_hits`, `Audit.layout_findings`, `Audit.lint_diff`,
`Audit.sfh_findings`, `Audit.shadow_violations`, `Audit.verdict`,
`Code.purged`, `Ledger.source_hashes`), exact subcolour swaps, and
the five lifecycle facet names (`Declaration`, `SchemaBinding`,
`ExecutorBinding`, `Validation`, `Terms`). The live crate additionally
types facet payloads (`DeclarationFacet`, `SchemaBindingFacet`,
`ExecutorBindingFacet`, `ValidationFacet`, `TermsFacet`) and tree
refinement (`check_tree_refines_coarse`).

## Mismatches, recorded explicitly

Each row was exercised by reading both sources; the v014 adapter must
freeze caller-specific behavior under named profiles or document an
intentional, versioned conversion for every row.

| # | Case | Prototype | Live | Disposition for v014 |
|---|---|---|---|---|
| 1 | Base-only actual: port expects `Audit`, actual is `"Audit"` | `check_port` refuses: strict `Base.sub` parser returns `OI2_PORT` | `check_port_refines_base` accepts: `parse_port` admits a canonical base, erasure equals `Audit` | Profile-specific: strict-subcolour callers keep the refusal; base-port callers keep the acceptance. The adapter names which it is. |
| 2 | Well-formed unlisted subcolour, e.g. `"Audit.unknown"` | `COLOUR_MISMATCH` (from `parse_subcolour`) | `OI2_PORT` (not in settled `Base.sub` set) | Versioned conversion: one code chosen for the v014 wire, the other recorded as the oracle's historical code. |
| 3 | Facet list with a missing required facet **and** an unknown name | reports missing first (`FACET_MISSING`) | `check_facet_names` reports unknown first (`FACET_UNKNOWN`); `LifecycleFacets::parse` also checks unknown keys before missing | Order frozen per profile; the adapter test pins both orders under their profile names. |
| 4 | Exact swap: expected `Audit.verdict`, actual `Audit.hype_hits` | refuses `COLOUR_MISMATCH` | refuses `COLOUR_MISMATCH` | Agreement. Required refusal even though both erase to `Audit`; this is the v014 falsifier. |
| 5 | Non-string JSON input (`42`) | inapplicable at the type level (`&str` parameter) | `OI2_PORT` at the JSON intake boundary (`parse_port`/`parse_subcolour` take `&Value`) | Exercised at the v014 JSON boundary; the prototype remains the string-level oracle. |
| 6 | Facet payloads (values, not just names) | not checked (names only) | typed facet enums with `FACET_INVALID` refusals; `LifecycleFacets::is_executable` conjunction | Live owner behavior; v014 binds payloads through the live types or a recorded equivalent, not by copying source. |

## Decisions

- Keep the PFP experiment as an independent oracle. Do not delete or
  silently align it; its disagreements above are evidence.
- Do not add the full Moscow operads crate to the thin v013 default
  binary. Its dependency graph (operad canon, operad theory, PFP
  operads, obstruction transfer, symbol host runtime, engine types)
  is the opposite of the v013 thin boundary.
- Check license compatibility before any source reuse: live crate
  `PolyForm-Noncommercial-1.0.0` vs standalone Woland
  `MIT OR Apache-2.0`. This review copies no live-crate source.
- Keep v001's seven response colours distinct from OP-18's `C_10`.
  They are different alphabets owned by different contracts; the
  v014 adapter matches interfaces by semantic operation before
  comparing codes.
- `OBS-04`, `OBS-11`, and `CHAL-12` stay OPEN. This review closes
  none of them.
