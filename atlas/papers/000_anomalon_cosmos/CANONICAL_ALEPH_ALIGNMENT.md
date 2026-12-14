# Canonical Aleph alignment for ANA-000 through ANA-003

**Base commit:** `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`  
**Owner of reusable mathematics:** `fm/lean/Aleph` (aggregate `fm/lean/Aleph.lean`, toolchain `leanprover/lean4:v4.33.0`).  
**Register:** [`canonical_aleph_claim_crosswalk.tsv`](canonical_aleph_claim_crosswalk.tsv)  
**Gate:** [`check_canonical_aleph_alignment.py`](check_canonical_aleph_alignment.py)

Reading order is not a proof dependency. The papers explain Aleph. They do not own a second cosmos.

`DeclarationOwners.tsv` and `LEDGER.tsv` record an earlier migration cohort. They are not this four-paper inventory, and they are not the 699-path AnomalonCosmos baseline.

## Teaching vocabulary

The words mark, relation, comparison (`C`), sameness (`S`), report (`π`), need (`N`), obstruction (`O`), encoder, decoder, compression, and repair are the teaching names.

`Aleph.Teaching` in `fm/lean/Aleph/0.0.0.0.6.TeachingInterface.lean` is the single-carrier specialization: one comparison and one sameness. `Aleph.Obstruction.O` still has independent report and need codomains. `Aleph.Obstruction.RelWitness` still takes one relation on each. The specialization does not replace those declarations.

## Distinctions the rows keep

- Mark `Unit` versus empty carrier `Empty`. Neither generates the other.
- Requirement A, one witnessed irreflexive pair, versus Requirement B, `UniqueFibers` on a Boolean report.
- Sameness versus equality. No quotient without the equivalence laws.
- An `O` pair blocks a factor. Absence of a pair does not build a decoder.
- An encoder of an unchanged need is not a repair. Minimality is a further contract.
- `receive_exact` and the abbrev `O` are the only `EXACT` rows. A matching name is not `EXACT`.
- Chapter files and the 255-theorem GenesisAtlas census are `HISTORICAL`, not one exact theorem and not automatic Aleph owners.

## Woland W-RUN

`ANA-998` rows record the finished `W-RUN` string gates in `fm/lean/Aleph/Woland/RetinueRun.lean`. They are not ANA-000 through ANA-003 teaching vocabulary. `modelFamily` classifies the recorded model ids by whole-string equality. The general prefix split stays in Python `model_family`.

## Dispositions

`EXACT`, `SPECIALIZATION`, `GENERALIZATION`, `CONDITIONAL`, `COUNTEREXAMPLE`, `HISTORICAL`, `EXTERNAL`, `NOT_PORTED`, `REFUTED`, `WITHDRAWN`, `OPEN`.

`EXACT` requires the audit token `statement-quantifiers-universes-hypotheses-type`, a statement excerpt that occurs in the cited file, the sha256 of that excerpt, and a printed axiom footprint. The gate rejects a corrupted excerpt, a bad hash, a name-match audit, a missing declaration, a stale path, and an `OPEN` row promoted to `EXACT`.

## Concrete obstruction pairs

The pattern is equal report and unequal need. The pairs are not the same objects.

| Paper | Pair | What it is |
| --- | --- | --- |
| ANA-000 | `indexedX`, `indexedY` | `IndexedOffer` collision, which is `O` |
| ANA-000 | history `X` and `Y` | `Type`-valued license split, not `IndexedOffer` |
| ANA-001 | capacity stage | one `minimalLift` of cost 1 under `HasCapacity id`, not every policy |
| ANA-002 | `twistedOneCochain` | nonzero period on the three-edge cycle, not an MSS-row license |
| ANA-003 | `D 10 11`, `D 11 12`, `D 10 12` | purchased nearness, not a quotient |

Rust `FinitePtdRel` is a finite bit-list control. It is not the Lean carrier.

## Open, refuted, unported

`OWE-05`, `Q-01` through `Q-07`, MSS-N licensed depth `D = 0`, and `GCA-C8-06` (the WDP frontier) stay open. `MSS-2 = S(2)`, the Postnikov identification, and the rejected carrier-card formula stay refuted. `SameReportTree`, `MSS-8`, and `MSS-18` stay `NOT_PORTED`. The signed-prime-sum appendix is `EXTERNAL`. The Sn suite zip and `PreGenesisOwe05Bridge.lean` stay historical.
