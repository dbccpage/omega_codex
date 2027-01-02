--- yaml
title: parser_constraints
file_name: parser_constraints.md
file_location: ~/anomalon_kernel/docs/autop/autop/textbook/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: be62d583b05aeed2914fcd3d204f93f152fb6a6a3b0e96daefc6f63b2574b1e0
version: 1
---
# AutoP Parser Ordering Constraints

This document describes parser limitations in the AutoP recursive-descent parser
and the ordering rules `.atp` authors must follow to avoid parse failures.

## Background

The AutoP parser uses a **greedy, recursive-descent** strategy: each
`parse_<declaration>` function consumes tokens in a loop until it encounters
a token that doesn't belong to the current declaration. Two constructs are
sensitive to the order in which declarations appear in an `.atp` file:

1. **Categories** — consume `object` and `proof` tokens
2. **Functors** — consume `object` and `morphism` mapping entries

## Rule 1: Morphisms belong at top level, not inside categories

Categories contain only `object` and `proof` declarations. A `morphism`
token at the top level after a category block is parsed as a separate
top-level declaration.

```
-- CORRECT: morphism is a separate top-level declaration
category C where
  object A
  object B
  proof p : ok

morphism f : A -> B where
  f(x) = x
  proof total : ok
```

Do **not** expect morphisms to be nested inside categories. Even though
the category docstring mentions `<morphisms>`, that field is reserved
for future use and the parser does not consume `morphism` tokens inside
category blocks.

## Rule 2: Functor mappings use `ident -> ident`, not typed morphism syntax

Inside a `functor ... where` block, the parser recognizes two mapping forms:

- `object SourceName -> TargetName` (object mapping)
- `morphism SourceName -> TargetName` (morphism mapping)

Both forms are simple `ident -> ident` pairs. The parser distinguishes
functor mappings from top-level morphism declarations by lookahead:

- `morphism Name -> Target` — functor mapping (consumed by functor)
- `morphism Name : Type -> Type where` — new top-level declaration (breaks functor loop)

The distinguishing signal is the **second token after `morphism`**: an `->` (arrow)
means "mapping entry", while a `:` (colon) means "new declaration".

```
-- CORRECT: functor mappings use -> syntax, then a new morphism follows
functor F : C -> D where
  object A -> B
  morphism f -> g

morphism h : X -> Y where
  h(x) = x
  proof total : ok
```

## Rule 3: Recommended declaration ordering

To avoid parser ambiguity, follow this ordering in `.atp` files:

```
1. manifold declarations
2. sheaf declarations
3. category declarations
4. morphism declarations (top-level)
5. functor declarations
6. adjunction declarations
7. natural transformation declarations
8. tensor declarations
9. orbit declarations
10. proof declarations (top-level, if any)
```

The critical constraints are:

- **Categories before morphisms** — ensures the category's `proof` isn't
  consumed by a preceding morphism's `parse_body_equations_proofs`.
- **Morphisms before functors** — ensures top-level morphisms are parsed
  before functors that might share `morphism` token prefixes.

## Rule 4: Every declaration with `where` must have at least one body element

The parser expects at least one `object`, `section`, `morphism`, or `proof`
token after a `where` keyword. Empty bodies cause parse errors:

```
-- WRONG: empty category body
category C where

-- CORRECT: at least one object and one proof
category C where
  object A
  proof p : ok
```

## Examples from the textbook

### L006 — Category with top-level morphisms (correct pattern)

```
category GrowthHierarchy where
  object Logarithmic
  object Polynomial
  object Exponential
  proof dominance : forall f g, exists h, f = h

morphism dominates_lp : Logarithmic -> Polynomial where
  dominates_lp(f) = f
  proof dom_lp : forall f, exists g, dominates_lp(f) = g
```

### L013 — Category + functor with morphism mappings (correct pattern)

```
category VectorSpaces where
  object FiniteDim
  object InnerProduct
  proof identity : forall v, v = v

morphism linear_map : FiniteDim -> InnerProduct where
  linear_map(v) = v
  proof linearity : forall u, exists w, linear_map(u) = w

functor Spectral : VectorSpaces -> DiagonalMatrices where
  object FiniteDim -> DiagMatrix
  object InnerProduct -> Eigenvalues
  morphism linear_map -> extract_eigenvalues
```

## Troubleshooting

| Symptom | Likely Cause | Fix |
|---------|-------------|-----|
| Parse error on `morphism` after category | Category consumed the morphism | Move morphism after category block (already top-level) |
| Functor consumes following morphism | Following morphism looks like a mapping | Ensure the following morphism uses `: Type -> Type where` syntax |
| Missing proof error | Proof consumed by preceding morphism body | Ensure proofs are within their parent declaration's scope |
| Empty category body | No objects or proofs after `where` | Add at least one `object` and one `proof` |
