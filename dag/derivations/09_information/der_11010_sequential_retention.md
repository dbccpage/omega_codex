# DER-11010. Sequential retention: a summary read together with a later report

## §1. Statement

`X` is a supplied finite list of states. Four maps are supplied on it:

- `O1`, the record held now;
- `O2`, a report that arrives later;
- `q`, the query;
- `tau`, a summary of the record.

Three definitions:

- **Adequate.** Listed states with equal summary `tau (O1 x)` and equal later report have equal
  query values. The query is then still determined once the summary and the later report are
  both in hand.
- **Conflict.** `Conflict b b'` holds when two listed states have records `b` and `b'`, equal
  later reports and different query values. This is the edge relation of a graph on record
  values, the conflict graph.
- **Proper.** `tau` gives different values to the two ends of every conflict.

Checked in `fm/lean/Math/WitnessedDifference/SequentialRetention.lean` (core only, no imports, axioms
within propext and Quot.sound, 19 theorems):

| Theorem | Content |
| --- | --- |
| `adequate_iff_proper` | a summary is adequate exactly when it is proper; no hypothesis on `O1`, `O2`, `q` |
| `jointlyDetermined_iff_no_loop` | `q` is determined by record and later report together exactly when no record value conflicts with itself |
| `identity_adequate_iff` | keeping the whole record is adequate exactly when `q` is jointly determined |
| `adequate_jointlyDetermined` | an adequate summary exists only for a jointly determined query |
| `adequate_of_factor` | a finer summary of an adequate one is adequate |
| `lookup_decodes`, `adequate_of_decoder`, `adequate_iff_decoder` | adequacy is the existence of a decoder from the summary and the later report; the decoder is a search of the carrier |
| `one_shot` | with a constant later report, adequacy is factoring through the summary |

## §2. Why the one-shot count is not the answer

DER-209 (`SideRecordMinimum`, `code_count_minimum`) settles the one-shot case: a code that must
answer the query alone needs as many values as the query takes. A record that is summarised now
and read later with a second report is a different task, and the count moves in both directions.

| Fixture | Query values | Least summary, read with the later report | Lean |
| --- | --- | --- | --- |
| Parity of two bits; record the first, later report the second | 2 | 2: the bit itself. The record alone does not determine the query at all. | `parity_keep_bit`, `parity_constant_fails`, `parity_needs_two_values`, `parity_not_one_shot` |
| The later report repeats the record | 3 | 1: nothing need be kept | `repeat_constant_adequate` |
| Pentagon: `x` in `Fin 5`, later report `x` or `x + 1`, query `x` | 5 | 3 | `penta_three_adequate`, `penta_two_fails`, `penta_needs_three`, `penta_one_shot_needs_identity` |

On the pentagon the conflict graph is the 5-cycle: records `x` and `x + 1` can meet the same
later report with different query values. A 5-cycle has no proper colouring with two colours and
has one with three.

## §3. Derivation

`adequate_iff_proper` is one unfolding in each direction.

- *Adequate gives proper.* A conflict between `b` and `b'` is a pair of listed states with those
  records, equal later reports and different query values. If `tau b = tau b'`, adequacy makes
  their query values equal.
- *Proper gives adequate.* Take listed states with equal summary and equal later report. If their
  query values differed, their records would be in conflict, and a proper summary would separate
  them. Equality of query values is decided, so no excluded middle is used.

`jointlyDetermined_iff_no_loop` is the same argument with `b = b'`. The decoder `lookup` returns
the query value of the first listed state with the given summary and later report; adequacy makes
that value the same for every such state.

## §4. Minimum: task, comparison class, cost measure

- **Task.** Answer `q` on every listed state from the summary of the record together with the
  later report.
- **Comparison class.** Every summary `tau` of the record, read by an unrestricted decoder.
- **Cost measure.** The number of summary values. The decoder table is not priced.

By `adequate_iff_proper` the adequate summaries are the proper colourings of the conflict graph,
so the least count is that graph's chromatic number. That sentence is the definition of the
chromatic number. It is not a Lean statement here; Lean carries the fixture values 2, 1 and 3.

## §5. Rust check

`code/rust/math/information_theory/information/sequential_retention.rs` mirrors the definitions on carriers of
states `(record, later, query)`. `code/rust/checks/checks_g07/tests/test_sequential_retention.rs`
(7 tests) compares:

- `adequate` with `proper` for every summary into at most three values on 600 generated carriers;
- joint determination with the absence of a self-conflict, and with the existence of an adequate
  summary, on 3000 generated carriers;
- the least adequate summary size, by search over every summary, with the chromatic number of the
  conflict graph, by search over every colouring, on 3000 generated carriers;
- the lookup decoder with the query on every listed state;
- the three fixtures, including all 32 two-valued summaries of the pentagon.

`code/rust/checks/checks_g09/tests/test_sequential_retention_mutations.rs` holds seven statement
mutations of the Lean module that fail to compile.

## §6. What is not carried

- **The count against every later report at once.** For the family of all later reports that
  determine the query jointly with the record, the synthesis states a least count of `m + v`:
  the number of record fibres on which the query varies, plus the number of distinct query values
  on the fibres where it does not. That statement has a written argument and a finite check
  outside this repository. It is open here as OWE-9010.
- **The cost of finding a least summary.** Graph colouring is hard in general; nothing is stated.
- **Any reading.** Nothing here is a statement about a ledger, a review procedure, an
  institution or a language model. The later report is a function of the same state as the
  record, so the correspondence between the two is supplied.

## §7. Provenance

New statements, from the Omega Engine synthesis of 2026-11-16 (document 01, section 3.3, where the
equivalence is called Theorem F4). It was proposed in a review of that synthesis and checked there
by an exhaustive script. Nothing is copied from a legacy repository. The area is zero-error coding
with side information at the decoder. No search of the literature was made and no novelty is
claimed.

Admissions: `S0_lean_core_host`.
