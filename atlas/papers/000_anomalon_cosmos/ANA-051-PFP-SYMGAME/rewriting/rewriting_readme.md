<!-- ===== ANA-000-PREGEN_README.md ===== -->

# Grammar

**AuthorityEffect:** None.

The Pre-Genesis profile in `pfp.ebnf` is later host notation for the recorded inscriptions and lists of them.
It was not a grammar tested by the original trials. It is written in the EBNF subset of
[`check_grammars.py`](../../ANA-003-GEN/code/grammar/check_grammars.py):
`=`, `;`, `,`, `|`, `{ }`, `[ ]`, `( )`, `(* *)` comments and double-quoted
terminals; lowercase rule names; exact full-length matching with no whitespace
skipping; no nullable repetition.

## Alphabet

The inscription alphabet is { `<`, `>`, `a`, `b` }. The list notation additionally
uses `{`, `}` and `,`. The delimiters and payload glyphs occur in
the trial transcripts indexed in [`../docs/pre_genesis_primary_sources.md`](../docs/pre_genesis_primary_sources.md); `<b>` never occurs in them, and `b` occurs only inside `<ab>`.
The Sigma36 glyphs, the directed cut `<a->b>` and the admission events belong
to [`genesis.ebnf`](../../ANA-003-GEN/docs/primitives__grammar__genesis.ebnf) and
[`pfp.ebnf`](pfp.ebnf).

## Four states kept apart

| State | In this grammar | Why it matters |
| --- | --- | --- |
| Absent input | Not a word; no start matches it | A missing document is not an empty one. |
| Empty word `""` | Refused by every public start | The recognizer has no empty production, so this is a conformance fact (`PG_002`, `PG_011`, `PG_025`). |
| `<>` | `ground_token` | A literal host word; its shape does not admit a native container. |
| `{}` | `pre_genesis_regime` with zero inscriptions | An empty host list; the grammar specifies no transition semantics. The ground carrier is not this state and is not a word. |

## Public starts

| Start | Accepts | Refuses |
| --- | --- | --- |
| `ground_token` | `<>` | `""`, `<a>`, `<><>` |
| `inscription` | `<>`, `<a>`, `<b>`, `<ab>`, `<aab>` | `<`, `>`, `a`, `<c>`, `<<>>`, `<a><b>`, `< >`, `[]`, `<a->b>` |
| `pre_genesis_regime` | `{}`, `{<>}`, `{<>,<a>}` | `""`, `<>`, `{<>,}`, `{`, `{ <> }`, `{supply(<>)}` |

`<><a><ab>` and `{<><a><ab>}` are refused by the public starts. `{<>,<a>,<ab>}`, `{<a>,<a>}`, `{<a>,<b>}`, and `{<b>,<a>}` are accepted by `pre_genesis_regime`. Acceptance is ordered-list syntax, including repetition. It is not set membership. A nested certificate packet such as `<<cert><t><receipt>>>` is refused.

The cases live in `pre_genesis_conformance_cases.json` and are replayed by
[`../code/check_pre_genesis.py`](../code/check_pre_genesis.py) and
[`../code/test/test_pre_genesis_grammar.py`](../code/test/test_pre_genesis_grammar.py).

```bash
py -3.12 atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/code/check_pre_genesis.py
```

This grammar describes inscriptions. It does not assert that any model
produced them, that `<>` forces a carrier, or that a transition exists; the
absence of transitions must be a premise of a declared transition system.

<!-- ===== ANA-002-MSSN_README.md ===== -->

# Grammar

**AuthorityEffect:** None.

`pfp.ebnf` is written in the EBNF subset of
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

<!-- ===== ANA-004-WDP_README.md ===== -->

# Grammar

**AuthorityEffect:** None.

Formal EBNF grammars, dialect specifications, and syntax reference guides.

<!-- ===== README.md ===== -->

# Prompt Rewriting & Relational Boundaries

**AuthorityEffect:** `None`  
**Governing Standard:** Byte-Exact Role Spanning, Boundary Wire Encoding, Non-Authoritative Transformation  
**Master Specification:** [`rewriting_strategies_pfp_wire.md`](rewriting_strategies_pfp_wire.md)  
**Companion Specifications:** [`../../002_s_n/rewriting/rewriting_strategies_sn_wire.md`](../../002_s_n/rewriting/rewriting_strategies_sn_wire.md), [`../../003_minimal_symbol_system_n_mssn/rewriting/rewriting_strategies_mssn_wire.md`](../../003_minimal_symbol_system_n_mssn/rewriting/rewriting_strategies_mssn_wire.md)  

This directory defines the single canonical PFP prompt rewriting specification, AST diff models, relational normal form transformations, and byte-exact segment partition contracts for PFP.

---

## 1. Role in the Architecture

Prompt rewriting sits strictly between **Prompts** (`../prompts/`) and **Packetization** (`../packetization/`):
- Reads an incoming UTF-8 prompt byte-for-byte.
- Partitions the text into disjoint, contiguous byte spans with explicit semantic roles (`task`, `constraint`, `context`, `output`, `unresolved`).
- Compiles the structured prompt into an `mss-boundary-v1` wire term, isolating natural language inside an external source codebook.
- Produces an immutable compilation receipt verifying that no bytes were dropped, duplicated, or mutated without trace.

---

## 2. Directory Inventory

[Rewriting.lean](Rewriting.lean) combines the strategy contracts from revision 17b6c66384. Select the start named by each conformance case in [pfp.ebnf](pfp.ebnf). Host checks, hashes, and local joins require separate witnesses.

| Item | Type | Purpose & Scope |
|---|---|---|
| [`rewriting_strategies_pfp_wire.md`](rewriting_strategies_pfp_wire.md) | Master Specification | Master PFP rewriting specification consolidating prompt expansion $P \to P^\star \to \{P^\star_{\text{sub } ij}\}$, $\Gamma_{38}$ wire substrate, polygraph confluence, and Woland Retinue 13-gate verification matrix. |
| [`../pilots/pilot_output/`](../pilots/pilot_output/) | Pilot Test Data & Results | Execution outputs, [`results.md`](../pilots/pilot_output/results.md), and [`tests.md`](../pilots/pilot_output/tests.md) from prompt rewriting pilot runs. |

---

## 3. Boundary Wire Format (`mss-boundary-v1`)

For a declared task/constraint split such as:
```json
[
  {"start_byte": 0, "end_byte": 11, "role": "task"},
  {"start_byte": 11, "end_byte": 24, "role": "constraint"}
]
```

The resulting wire expression is:
```
<<p><v1><<q><s0>><<c><s1>>>
```
Where `s0` and `s1` resolve to the exact source substrings in the receipt. Natural language remains in the external codebook; only the structural topology is carried on the wire.


---

## Typed Contracts

- [`rewriting_types.py`](rewriting_types.py): Pydantic v2 models for byte spans, the contiguous partition rule, the `mss-boundary-v1` wire term, and the compilation receipt.
- [`rewriting_types.yaml`](rewriting_types.yaml): catalog of roles, partition rules, wire profile, and a validated example receipt.

