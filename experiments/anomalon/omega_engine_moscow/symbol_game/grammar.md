# Grammar bundle

This folder is four files. They contain the Moscow grammar sources and copies of the ANA-001 S(n), ANA-002 MSS-N, and ANA-003 Genesis grammar trees. Those atlas directories were not edited.

<!-- source: README.md -->

# EBNF Grammars & Syntax Verification Recognizers

**AuthorityEffect:** `None`  
**Governing Standard:** ISO/IEC 14977 EBNF, Fail-Closed Byte-Exact Parsing  
**Architectural Synthesis:** [`../docs/06_prompt_packet_stage_synthesis.md`](../docs/06_prompt_packet_stage_synthesis.md)  
**Detailed Contracts Monograph:** [`grammars_readme.md`](grammars_readme.md)  

This directory houses the authoritative EBNF grammar specifications, syntax profiles, conformance test cases, and the Python EBNF parsing engine (`check_grammars.py`) for the Proposal Fidelity Protocol (PFP v0.2).

---

## 1. Grammars Inventory

| Grammar File | Profile ID | Canonical Start Symbol | Focus & Scope |
|---|---|---|---|
| [`pfp.ebnf`](pfp.ebnf) | `pfp-v0.2` | `pfp_packet` | Proposal Fidelity Protocol wire envelope, 6 frozen slots, and 8 canonical PFP terminals. |
| [`cycle_repair.ebnf`](cycle_repair.ebnf) | `pkt00-k0-v1` | `cycle_repair` | K0 simplicial cycle repair candidate wire expressions with fixed incidence matrices. |
| [`ddc_trace.ebnf`](ddc_trace.ebnf) | `ddc-tape-shape-v1` | `ddc_trace` | Discrete Deformation Calculus 8-letter operational alphabet trace tapes. |
| [`glyph_graph.ebnf`](glyph_graph.ebnf) | `glyph-graph-v1` | `glyph_graph` | Single-glyph vertices, directed edges, and simplicial 1-complex graphs. |
| [`historical_packet.ebnf`](historical_packet.ebnf) | `historical-packet-v1` | `packet` | Postnikov tower historical packets: ground, atom, or `op<…>` application. |
| [`quiz_packet.ebnf`](quiz_packet.ebnf) | `quiz-packet-v1` | `quiz_message` | Educational `ask`, `ans`, and `ref` quiz packets. |

---

## 2. Conformance Test Suites & Recognizers

- **[`check_grammars.py`](check_grammars.py):** The canonical recursive descent parser engine validating inputs against arbitrary ISO/IEC 14977 EBNF grammars.
- **[`pfp_conformance_cases.json`](pfp_conformance_cases.json):** 28 positive and negative conformance test cases validating `pfp.ebnf`.
- **[`conformance_cases.json`](conformance_cases.json):** Multi-profile test vectors covering `cycle_repair.ebnf`, `ddc_trace.ebnf`, `glyph_graph.ebnf`, `historical_packet.ebnf`, and `quiz_packet.ebnf`.

---

## 3. Running Conformance Tests

To run the PFP grammar conformance tests locally:
```bash
py -3.12 -m pytest pfp/tests/protocol/test_pfp_grammar.py pfp/tests/types/test_grammar_types.py
```

The cross-grammar checker is at
`education/documentation/004_oepfp/grammar/check_grammars.py`:
```bash
py -3.12 education/documentation/004_oepfp/grammar/check_grammars.py
```

> **Status at `201dc8d` (2026-10-15).** The pytest command above passes (14
> tests). `check_grammars.py` fails: it reads `../python/domain/boundary.ebnf`,
> which does not exist. `pfp/scripts/check_pfp_grammar.py` also
> fails, with `ModuleNotFoundError: check_grammars`. Earlier versions of this
> page named `education/code/check_pfp.py` and a
> `030_the_symbol_game_proposal_fidelity_protocol_pfp/` path; neither exists.

---

## 4. Typed Contracts

- [`grammar_types.py`](grammar_types.py): Pydantic v2 models (`GrammarProfileEntry`, `GrammarRegistry`, `PfpConformanceCase`, `ProfileConformanceCase`, `ConformanceVerdict`).
- [`grammar_types.yaml`](grammar_types.yaml): the inventory table and alphabets as data.

<!-- source: grammars_readme.md -->

# Grammar contracts

**AuthorityEffect: None. GenesisEffect: None.** Select a profile before parsing.
Every start below consumes one complete input. Syntax acceptance supplies no
mathematical witness, level activation, fidelity judgment or execution permission.

## Retained profiles

| Profile | Canonical EBNF / start | Implementation and scope |
|---|---|---|
| `mss-boundary-v1` | [`../python/domain/boundary.ebnf`](../python/domain/boundary.ebnf) / `packet` | [`parse_boundary`](../python/domain/rewrite.py): ground, atom or packet-only composite. The checker reads the existing receipt-bound EBNF directly. |
| `historical-packet-v1` | [`historical_packet.ebnf`](historical_packet.ebnf) / `packet` | Existing [tower parser](../../../pfp/domain/tower/grammar.py): ground, atom or `op<…>` application. Opcode/arity/activation checks follow parsing. |
| `pkt00-k0-v1` | [`cycle_repair.ebnf`](cycle_repair.ebnf) / `cycle_repair` | Rendered K0 candidates from the [cycle transcoder](../python/infrastructure/mssn_transcoder.py). Fixed incidence, dimensions, field order and claim literals; runtime also checks edge uniqueness, integer range and diagnostic overflow. |
| `quiz-packet-v1` | [`quiz_packet.ebnf`](quiz_packet.ebnf) / `quiz_message` | Teaching `ask`, `ans`, `ref` packets. Tested syntax specification; the legacy quiz helper is not a conforming parser. |
| `glyph-graph-v1` | [`glyph_graph.ebnf`](glyph_graph.ebnf) / `glyph_graph` | Quiz 11/13 single-glyph vertices and edges. Tested syntax specification; graph filling and mathematical checks are separate. |
| `ddc-tape-shape-v1` | [`ddc_trace.ebnf`](ddc_trace.ebnf) / `ddc_trace` | Quiz 09 tape shape. Repeated C is allowed; event-state replay and licensing are outside this language. |

`Sigma36` is ASCII `a-z0-9`; `Gamma38` adds `<` and `>`. Graph arrows also use
these glyphs but do not form boundary packets. Punctuation, layout and underscores
are accepted only by the profile that explicitly includes them.

## Source and wire boundaries

Boundary, historical, quiz, graph and tape inputs are checked byte for byte:
no trimming, fence extraction, comment removal, guessed profile or accepted suffix.
`<a><b>` is two packets and fails both single-packet parsers.

PKT-00 is a source format. Its sole checked-in example is
[`cycle_balance/00_genesis_cycle_balance_wire.mssn`](../cycle_balance/00_genesis_cycle_balance_wire.mssn).
The fixture reader removes `#` line comments only for explicitly declared source
paths. Raw conformance cases receive no preprocessing. The EBNF covers the
transcoder's rendered form; its source adapter also accepts some other layout,
such as spaces between vector entries. That adapter's result must render back
into the declared grammar and preserve the parsed four-object suite on replay.
This round trip applies to suites produced by the parser, not arbitrary external
verifier or receipt metadata.

The grammar fixes K0's 4 vertices, 5 edges, 1 existing face, incidence matrices,
5-entry obstruction/repair columns and 2-entry preimage. It rejects unknown edge
names, missing or reordered clauses, empty numeric fields, leading zeros and
negative zero. Carrier/face labels are identifiers; relabeling cannot change the
pinned incidence. Duplicate edges and out-of-range integers remain well-formed
syntax but are rejected by the runtime. A false preimage can still parse:
`qed<exact>` is a submitted claim, and parsing must leave the receipt `UNVERIFIED`
with no terminal decision or exact witness.

## EBNF convention

The retained files use `,` for concatenation, `|` for alternatives, `[]` for
optional syntax, `{}` for repetition, `()` for grouping and `(* … *)` for grammar
comments. Quoted terminals use JSON-style escapes. There is no implicit input
whitespace. There are no external productions or unspecified payload fallbacks.
This is a small documented subset, not a full ISO 14977 implementation.

[`check_grammars.py`](check_grammars.py) is a development recognizer for trusted,
bounded fixtures. It checks defined/unique productions and full consumption;
it is not a production intake parser, ambiguity proof or resource governor.
The boundary runtime separately limits input to 65,536 bytes, 4,096 nodes and
depth 32 (root depth 0). Other profiles do not inherit those limits.

## Verification

From the repository root, Python 3.12 or later:

```sh
python ow/pfp_v0.2/grammar/check_grammars.py
python ow/pfp_v0.2/grammar/check_grammars.py --runtime
```

The default run needs only the standard library. `--runtime` also needs Pydantic 2
for the existing boundary module. It compares all declared boundary, historical
and PKT-00 cases with their real parsers, replays the historical golden corpus,
checks boundary budget edges and verifies accepted PKT-00 round trips and
unverified receipt fields. Quiz/graph/tape cases are specification checks only.

[`conformance_cases.json`](conformance_cases.json) records `profile`, `text` and
`accept` for each unique case ID. PKT-00 may additionally declare `runtime_accept`
when a source-layout or semantic restriction intentionally differs from the
rendered syntax. The checker rejects unknown profiles, undeclared grammar/source
files and profiles without both positive and negative cases. Add or rename a
source fixture only together with its explicit `SOURCE_STARTS` declaration.

## Retired drafts and migration

The cleanup closes this directory around the six contracts above:

| Removed surface | Replacement |
|---|---|
| Mixed `mssn.ebnf`, including stream/opcode/number sub-starts | Select the canonical boundary, historical or K0 entry above. Numeric codecs and opcode typing stay with their existing owners. No stream entry is published. |
| `pure_mss_packet` and five `level_*.mssn` examples | The atlas remains curriculum/presentation material. No tagged all-level parser or evaluator is claimed here. Ground/atom examples remain in the conformance corpus. |
| `pfp.ebnf` and its duplicate `symgame_v0.n.ebnf` | The unimplemented directional-envelope draft is retired. Current [Gate 01](../python/use_cases/gate_01_syntax_and_schema.py) uses JSON extraction and schema checks, not that angle-bracket envelope. |
| Duplicate `00_terse_wire_packet.mssn` | The existing packet fixture linked above. |

Retired drafts can be recovered from [PR 495](https://github.com/dbccpage/the_symbol_game/pull/495)
and Git history. They are not retained as compatibility grammars. No runtime
parser, pinned boundary grammar or receipt digest definition changes in this
refactor. Broader atlas semantics and old teaching-helper findings remain outside
these syntax contracts. The dated quiz review was removed with `5_quizzes_and_puzzles`. Recover it from git history. Plan acceptance `P07` requires each removed artifact to become its own pilot.

The [MSS-N research paper](../../../../atlas/archive/000_genesis/paper/paper.md)
explains how to choose and interpret these formats.

<!-- source: atlas copy: ANA-001-SN/education/grammar/sn_guide.md -->

# S(n) Grammar and Mathematical Reading Guide

**AuthorityEffect:** None. Status: Active.\
**Genesis & WDP Alignment:** Standardizes wire tokens and mathematical invariants for the binary germ, the Witnessed Irreflexive Relation (WIR) endpoint support ($`\Delta_{\mathrm{support}} = 2`$), and later presentation constructions related to Genesis through the [source correspondence](../source_correspondence.md).

---

## 1. The Binary Germ & $`\Delta_{\mathrm{support}} = 2`$

For an irreflexive relation $`R`$,

```math
R(a,b) \implies a \neq b
```

Otherwise $`R(a,b)`$ would become $`R(a,a)`$, contradicting irreflexivity. Consequently, every admitted primitive cut has **exactly two distinct endpoints**:

```math
\Delta_{\mathrm{support}}(a,b) := \lvert\{a,b\}\rvert = 2
```

This provides the mathematically defensible meaning for the constant $`\Delta_w = 2`$. It applies wherever an inhabited primitive cut exists (the ground and singleton stages contain no such cut).

### Separation of Quantities

| Quantity | What Follows from an Inhabited Irreflexive Cut | Verification / Lean 4 Source |
| :--- | :--- | :--- |
| **Distinct endpoints of that cut** | **Exactly 2** ($`\Delta_{\mathrm{support}} = 2`$) | `PrimDiff.irrefl_witness_ne` |
| **Minimum carrier size supporting it** | **2** | `PrimDiff.no_witness_on_subsingleton` |
| **Witness occurrences or certificates** | **May be 1, 2, or more** | `PrimDiff.single_oriented_witness_consistent` (1 witness fwd, 0 rev) |
| **Newly supplied carrier elements** | **May be 0** (when both endpoints already exist) | Already admitted endpoints; no new datum is needed |
| **Operator count or description cost** | Depends on the declared accounting model ($`\mu_1, \mu_2`$) | `cost1_insufficient_general` |
| **Total carrier size** | Can grow arbitrarily while each primitive cut remains binary | Carrier growth across stages |

`PrimDiff.lean` makes this distinction concrete: `irrefl_witness_ne` establishes distinct endpoints ($`a \neq b`$), while `single_oriented_witness_consistent` constructs an explicit model with one witness occurrence from false to true and none in the reverse direction. Thus, **two endpoints** is established; "two witness occurrences everywhere" is contradicted by explicit models.

### Universal Binary Germ ($`D_2`$)

Let $`D_2`$ have carrier $`\{0, 1\}`$ and the single directed edge $`0 \to 1`$. Given any admitted pair $`R(a,b)`$, there is exactly one point-preserving function

```math
f \colon D_2 \longrightarrow (A, R), \qquad f(0) = a, \quad f(1) = b
```

and it preserves the edge. Irreflexivity makes its two endpoint images distinct. At the level of relation-preserving functions, this constitutes the universal binary germ (`D2_initial_pointed`).

### Tagging Collision Resolution

Suppose an observation $`q \colon A \to O`$ collapses an admitted distinction: $`q(a) = q(b)`$. Supply a binary tag $`t \colon A \to \{0, 1\}`$ with $`t(a) = 0`$ and $`t(b) = 1`$, and define

```math
q'(x) = \bigl(q(x),\, t(x)\bigr)
```

Then

```math
q'(a) \neq q'(b), \qquad \mathrm{pr}_O \circ q' = q
```

The lifted presentation resolves that collision while retaining the previous observation. Two tag values suffice for one conflicting pair; multiple conflicting pairs generalize to a graph-coloring problem whose primitive constraints remain binary.

---

## 2. Inscription vs. Admission

- **Ground Inscription `<>`:** One opaque presentation lexeme, two ASCII bytes (`len = 2` bytes, 1 token), with **zero admitted carrier elements** ($`\lvert V_0 \rvert = 0`$, proved inertia under `CL-0-INERTIA` and `supply_no_op`).
- **Supplied Mark `<a>`:** Records a single mark. `<a>` alone does not force admission or $`\lvert V_1 \rvert = 1`$. Under quiescent equilibrium, admission requires an explicit consumer or retention receipt.
- **Pair syntax `<ab>`:** This grammar parses two glyphs. The source Genesis token `<ab>` is instead one opaque whole. Parsing this local pair does not admit either glyph or a relation.

---

## 3. Section and Retraction Dynamics

For presentation stages $`P_n`$ and $`P_{n+1}`$, write $`\bot_{\mathrm{ND}}`$ for the refusal value that the wire profile spells `NON_DESCENT`.

- **Section Lift:** $`u_n \colon P_n \hookrightarrow P_{n+1}`$.
- **Typed Retraction Down-Map:** $`\widehat{r}_n \colon P_{n+1} \to P_n \sqcup \{\bot_{\mathrm{ND}}\}`$.
- **Exact Typed Retraction Law:**

  ```math
  \widehat{r}_n \circ u_n = \mathrm{inl}
  ```

  On the image $`\mathrm{im}(u_n)`$, $`\widehat{r}_n(u_n(x)) = \mathrm{inl}(x)`$, recovering the lower stage exactly.
- **Descent Refusal:** For novel terms $`y \notin \mathrm{im}(u_n)`$, $`\widehat{r}_n(y) = \mathrm{inr}(\bot_{\mathrm{ND}})`$, that is, the wire token `NON_DESCENT`. This defines exact recovery from the image, kept separate from a total forgetful projection or Postnikov down-map.

### Homotopy Truncation ($`j`$) vs. Construction Stage ($`n`$)

Calling $`S(n)`$ a Postnikov tower adds mathematical requirements:

- $`n`$ = construction stage
- $`j`$ = homotopy truncation depth

For a fixed space $`X`$, its Postnikov stages $`P_j X = \tau_{\le j} X`$ preserve homotopy groups through degree $`j`$ and remove higher ones. Downward maps are total; upward sections are additional structure and need not exist. Successive truncations preserve $`\pi_0`$. Therefore, an empty-space stage followed by a point cannot be successive truncations of the same space $`X`$.

After supplying an explicit realization $`\rho(S(n))`$, $`P_j(\rho(S(n)))`$ is the candidate Postnikov tower at fixed $`n`$. Growth across construction stages $`n`$ remains a separate construction requiring its own preservation proofs.

---

## 4. Wire Profiles & Conformance Testing

The flat grammar `sn.ebnf` uses **50 distinct characters**: the 26 lowercase letters and 10 digits of $`\Sigma_{36}`$, the seven punctuation marks `<`, `>`, `[`, `]`, `,`, `-` and `_`, and the seven capitals `N`, `O`, `D`, `E`, `S`, `C`, `T` that occur only in the literal `NON_DESCENT`. The lift and retraction prefixes `u_` and `r_` use the ordinary letters `u` and `r` with an ordinary underscore.

1. **Version 1 Flat Profile (`sn-wire-v1`):**
   - Ground: `<>`
   - Mark: `<a>`
   - Pair: `<ab>`
   - Cut: `<a->b>`, `[a,b]`
   - Section/Retraction: `u_6<a->b>`, `r_6<ab>`
2. **Recursive Profile (`sn-wire-v2`):**
   - Permits complete presentations inside lift/retraction enclosures:
     - `u_0<<>>` (stage 0 lift enclosing ground token)
     - `r_6<u_6<<ab>>>` (nested retraction of lift)

### Automated Conformance & Auditing

Run from the repository root:

```sh
# Standalone CLI checker
py -3.12 education/002_sn/code/check_sn.py

# Grammar conformance test suite (syntax cases SN_001–SN_085)
py -3.12 -m pytest education/002_sn/code/tests/test_sn_grammar.py

# Comprehensive audit & WIR verification test suite
py -3.12 -m pytest education/002_sn/code/tests/test_sn_audit.py
```

The recursive profile is implemented by `sn_audit.py`; it is not a production
in `sn.ebnf`. `sn_codec.py` normalizes stage numerals such as `u_006<a>` to
`u_6<a>`; use the audit codec when exact source spelling must be retained.

<!-- source: atlas copy: ANA-002-MSSN/education/grammar/README.md -->

# Grammar

**AuthorityEffect:** None.

`mssn.ebnf` is written in the EBNF subset of
[`check_grammars.py`](../../../atlas/papers/000_genesis/code/grammar/check_grammars.py):
`=`, `;`, `,`, `|`, `{ }`, `[ ]`, `( )`, `(* *)` comments and double-quoted
terminals; lowercase rule names; exact full-length matching with no whitespace
skipping; no nullable repetition.

There is no default start. Each case in `mssn_conformance_cases.json` names its
public start, and [`../code/check_mssn.py`](../code/check_mssn.py) replays the
cases across the 22 public starts.

```bash
py -3.12 education/003_mssn/code/check_mssn.py
```

<!-- source: atlas copy: ANA-003-GEN/education/primitives/grammar/README.md -->

# Grammar

**AuthorityEffect:** None.

`genesis.ebnf` is written in the EBNF subset of
[`check_grammars.py`](../../../../atlas/papers/000_genesis/code/grammar/check_grammars.py):
`=`, `;`, `,`, `|`, `{ }`, `[ ]`, `( )`, `(* *)` comments and double-quoted
terminals; lowercase rule names; exact full-length matching with no whitespace
skipping; no nullable repetition. Its master start is `genesis_statement`; the
cases in `genesis_conformance_cases.json` name their start, and
[`../code/check_genesis.py`](../code/check_genesis.py) replays them.

The regime before the first admission event is described by
[`../../../001_pregenesis/grammar/pre_genesis.ebnf`](../../../001_pregenesis/grammar/pre_genesis.ebnf).

```bash
py -3.12 education/004_u1_genesis/primitives/code/check_genesis.py
```

<!-- source: atlas copy: ANA-000-PREGEN/grammar/README.md -->

# Grammar

**AuthorityEffect:** None.

`pre_genesis.ebnf` is later host notation for the recorded inscriptions and lists of them.
It was not a grammar tested by the original trials. It is written in the EBNF subset of
[`check_grammars.py`](../../ANA-003-GEN/code/grammar/check_grammars.py):
`=`, `;`, `,`, `|`, `{ }`, `[ ]`, `( )`, `(* *)` comments and double-quoted
terminals; lowercase rule names; exact full-length matching with no whitespace
skipping; no nullable repetition.

## Alphabet

The inscription alphabet is { `<`, `>`, `a`, `b` }. The list notation additionally
uses `{`, `}` and `,`. The delimiters and payload glyphs occur in
the trial transcripts in [`../education/sources/`](../education/sources/README.md); `<b>` never occurs in them, and `b` occurs only inside `<ab>`.
The Sigma36 glyphs, the directed cut `<a->b>` and the admission events belong
to [`genesis.ebnf`](../../ANA-003-GEN/education/primitives/grammar/genesis.ebnf) and
[`sn.ebnf`](../../ANA-001-SN/education/grammar/sn.ebnf).

## Four states kept apart

| State | In this grammar | Why it matters |
| --- | --- | --- |
| Absent input | Not a word; no start matches it | A missing document is not an empty one. |
| Empty word `""` | Refused by every public start | The recognizer has no empty production, so this is a conformance fact (`PG_002`, `PG_011`, `PG_025`). |
| `<>` | `ground_token` | A literal host word; its shape does not admit a native container. |
| `{}` | `pre_genesis_regime` with zero inscriptions | An empty host list; the grammar specifies no transition semantics. |

## Public starts

| Start | Accepts | Refuses |
| --- | --- | --- |
| `ground_token` | `<>` | `""`, `<a>`, `<><>` |
| `inscription` | `<>`, `<a>`, `<b>`, `<ab>`, `<aab>` | `<`, `>`, `a`, `<c>`, `<<>>`, `<a><b>`, `< >`, `[]`, `<a->b>` |
| `pre_genesis_regime` | `{}`, `{<>}`, `{<>,<a>}` | `""`, `<>`, `{<>,}`, `{`, `{ <> }`, `{supply(<>)}` |

The cases live in `pre_genesis_conformance_cases.json` and are replayed by
[`../education/code/check_pre_genesis.py`](../education/code/check_pre_genesis.py) and
[`../education/code/tests/test_pre_genesis_grammar.py`](../education/code/tests/test_pre_genesis_grammar.py).

```bash
py -3.12 atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/education/code/check_pre_genesis.py
```

This grammar describes inscriptions. It does not assert that any model
produced them, that `<>` forces a carrier, or that a transition exists; the
absence of transitions must be a premise of a declared transition system.

<!-- source: atlas copy: ANA-004-WDP/education/grammar/README.md -->

# Grammar

**AuthorityEffect:** None.

Formal EBNF grammars, dialect specifications, and syntax reference guides.
