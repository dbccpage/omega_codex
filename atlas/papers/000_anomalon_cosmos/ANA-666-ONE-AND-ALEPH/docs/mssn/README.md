# Minimal Symbol System N

**AuthorityEffect:** None.

MSS-N is an externally specified atlas of glyph languages and mathematical
capabilities. Genesis (S(n)) records provenance-bearing derivation stages.
The Symbol Game is the host protocol for checking submitted claims on declared
carriers. Their indices and evidence have different meanings. For example,
MSS-2 specifies directed and obstructed relations, while Genesis (S(2))
retains inscriptions under observational collapse. The crosswalk for those
relations points to (S(3)). A declared successor identifies an obligation,
a candidate lift proposes a construction, and a licensed lift carries
verification of that transition. [Levels catalog](mssn_levels.md#minimal-symbol-system-levels-catalog-level-00-to-level-100)

## Glyphs and their manipulation

Bare inscriptions such as `a>b>c>a` and `a0>b2>c1>a0` are valid starting
examples. Under a declared path profile the first is a directed walk. A
label-identity policy gives it three vertices and four vertex occurrences.
Under a suffix profile the second attaches the lexemes `0`, `2`, and `1`.
Their attachment, identity and numerical interpretation depend on the profile.

A profile gives the spelling and token boundaries, grammar and start rule,
layout, treatment of empty input, and ambiguity policy. It distinguishes
occurrences, glyph identities, displayed spellings, tokens, parsed structures
and interpretations. The empty word, absent input, the two literal marks
`<>` and a declared ground symbol are separate cases. EBNF describes syntax.
A checker handles reference resolution, distinctness, value agreement,
nonzero denominators and other semantic conditions. Record unrecognized syntax,
multiple parses, undecided conditions, invalid moves and exhausted search as
distinct outcomes.

Mode 01 concerns inscription and manipulation. Path, graph, tree, prefix,
infix, postfix, annotation and codec families vary by declared profile.
Delimiters, Unicode normalization, leading zeros and missing annotations
require explicit policies. Boundary packets and bytecode are possible
downstream profiles with their own terms.

Each move states its domain, required witness and retained information.
Injective token renaming transports a presentation when the grammar and
interpretation move with it. For variable-length encoding, distinct codewords
can still collide: `a ↦ 0` and `b ↦ 00` send both `aa` and `b` to `00`.
Parser and renderer checks state which object survives the round trip: source
text, the parse tree, or an explicitly defined quotient. Reversal can change
walk order, edge direction, root and annotations. A lossy move needs a separate
lift, with nonunique representatives retained when the task cannot choose
between them. Termination and confluence are obligations for a specified
rewrite system.

The research brief calls for enumeration over bounded alphabets, productions,
literal and syntax-tree sizes, and parse and rewrite lengths. Report accepted
and rejected words, ambiguity, counterexamples and verified laws separately.
For compression, measure glyphs, bytes, grammar and codebook overhead, and
tokenizer output on their own terms. These are research obligations recorded
in the original brief. [MSS-N and Mode 01 research brief](mssn_prompt.md)

## The 101-row atlas

| Rows | Main progression |
| --- | --- |
| 00–21 | Ground, glyphs, directed relations, simplices and discrete geometry, tower maps, rewriting, observation and authority |
| 22–46 | Dependent contexts, descent, localization, coherence, obstruction, statistical structure, games, resources and proof kernels |
| 47–73 | Finite complex and quantum structures, gauge and gravity interfaces, signed models, verified numerics, mesh and continuum boundaries |
| 74–100 | Relational data, receipts, lineage, model proposals, typed translation, proof extraction, reproducibility and release |

Each row supplies a proposed carrier, grammar or interface, an acceptance
obligation, a counterexample and a successor rationale. The catalog's evaluator
names and error codes identify proposed interfaces. Its historical evidence
flags refer to the original work. Specification coverage, verified capability,
and depth of a chain of licensed lifts have separate accounting.
[Full row ledger](mssn_levels.md#2-complete-101-stage-levels-ledger) ·
[Domain packages](../../levels/mssn/README.md)

## Witnessed difference, descent and retraction

- **Placing a witness.** A negative comparison receipt
  (w : \neg Z(D(a,b))) together with (z : Z(D(a,a))) establishes
  (a \ne b) by transport along hypothetical equality. A singleton with a
  constantly negative comparison refutes the claim with (w) alone.
  Identifying a presentation with its bearer requires a further comparison.
- **Reading through erasure.** A visibility-only report on the four
  presentations ((u,L),(u,R),(v,L),(v,R)) supports a constant visibility
  reader. Equal reports with different side or identity answers obstruct
  either reader. A new channel must actually supply the coordinate it claims
  to reveal.
- **Transport between fibers.** For units modulo 12 reported modulo 4, the
  fibers are ({1,5}) and ({7,11}). The sign table ((+,+,-,-))
  descends, and ((+,-,+,-)) fails. A single check on the first fiber suffices
  for a multiplicative sign character because translation preserves the
  character comparison. The hybrid table ((+,+,+,-)) shows why a shared
  operation alone supplies no uniform law.
- **Direction and recovery.** A rule (P \Rightarrow Q) transports (P)
  forward and (\neg Q) backward. Reverse transport needs the reverse rule.
  A section and typed partial inverse give recovery on the image. Protecting
  an answer requires its commuting square, and preserving a future operation
  requires its own. A total map back need not exist, as the injection
  (\varnothing \to {b}) illustrates.

The source records Lean checks for the receipt and character examples and a
finite Python check of 16 sign tables, four characters, implication,
reflection and shear. It reports zero axioms for the receipt-logic theorems and
at most `propext` and `Quot.sound` for the listed sign, descent and section
results. Model replies and later sketches retain research status.
[Mirror cases and receipt inventory](mirror_erasure_mss.md#1-six-mirror-prompts-condensed)

## Open lift obligations

For basis erasure, an integral unimodular shear preserves the embedded lattice
and its covolume and can destroy pointwise shortness. Quantitative use needs a
common family satisfying all required bounds at once. The pinned
`Data.IndexLe` rebasing lemma and simultaneous-family packaging remain open
in the source record. The primitive-character reduction relies on upstream
Euler-factor and functional-equation inputs.

Reflection symmetry and partial recovery alone give no quantitative
improvement per lift. Duplicating one witness tests any proposed (1/m)
gain. The extended prompts ask for the terms that rule out the duplication,
the access and output bounds of new observation channels, concrete off-image
refusal laws, and a compiled certified-step kernel. An identity report already
separates its domain, so eliminating an obstruction need not create a new
one. Any renewal rule needs separately stated terms. The source leaves proof
compression and a forced continuation open.
[Open prompts and falsifiers](mirror_erasure_mss.md#4-extended-prompts) ·
[Pre-Genesis](../pregen/README.md)
