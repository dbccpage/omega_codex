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

## CODA does not own a second cosmos

ANA-100 through ANA-110 explain consequences of obstruction, repair, descent, and evaluation on terms that are supplied separately. They do not own a second foundational library beside `fm/lean/Aleph`. No `Aleph.CODA` module is added here. The `CODA-*` rows in `canonical_aleph_claim_crosswalk.tsv` are candidate dispositions. None of them is `EXACT`. Reading a declaration is not a recompilation.

| Program | Responsibility |
| --- | --- |
| ANA-666 One | Boundary of what has not been supplied. One does not provide a carrier, a relation, or a witness. |
| Aleph | Reusable definitions, constructions, theorems, and countermodels. |
| ANA-667 Aleph IR | Which distinctions a representation must retain under declared consumers and operations. |
| CODA | Consequences on explicitly supplied terms. |
| ANA-109 GTLA | Passage from a mathematical result to operational evidence and scoped permission. |
| Anomalon | Residuals that survive a declared repair or comparison. |

This table is an editorial relationship. It is not a claim that one program generates the others.

### Reading map

The identifiers stay. This order is not a proof dependency and not a Lean import DAG.

| Order | Paper | Role in the thread |
| --- | --- | --- |
| 0 | ANA-666 One | What has not been supplied |
| 1 | ANA-668 Aleph | Language and ownership |
| 2 | ANA-100 CODA | Common problem and the several meanings of obstruction |
| 3 | ANA-104 CS | Forgetting and refinement |
| 4 | ANA-103 CS-Q | Descent and reconstruction |
| 5 | ANA-106 MUR | Transport and irreversible forgetting |
| 6 | ANA-105 OR | Local-to-global compatibility |
| 7 | ANA-110 | Algebraic evaluation terms, raw closure |
| 8 | ANA-108 FOC | Quantitative residuals and repaired closure |
| 9 | ANA-101 A | Residual retention |
| 10 | ANA-102 Q | Analytic extension, external to Aleph |
| 11 | ANA-107 FDA | Evidence and standing |
| 12 | ANA-109 GTLA | Operational synthesis |
| Parallel | ANA-667 | Computational preservation of distinctions |

The thread is: a distinction is witnessed on supplied terms; a presentation may retain or erase it; a requirement makes that erasure consequential; an obstruction blocks descent; a lawful lift restores enough distinction; a lawful forgetting drops structure the requirement does not use; what survives a declared repair is a typed residual; neither the result nor the residual creates authority.

### Distinctions the CODA rows keep

- Witnessed irreflexive difference is not `Aleph.Obstruction.O`. `O` is symmetric. `directed_not_obstruction_relation` is the countermodel for treating an arbitrary irreflexive relation as `O`. `cert_to_witnessed` sends one obstruction certificate to one witnessed relation. It does not derive the certificate from One.
- `Aleph.Refinement.Joint` keeps the report and the demand. It is a least informational refinement. It is not a cheapest instrument and not an executable repair.
- Total factorization is `factors_iff_recoverable_and_nonempty_of_nonempty_report` in `Aleph.Discovery.FiberWidth`. Image factorization, a witnessed image point, and the report-equality quotient are three representations. They are not declared identical.
- ANA-110 `Γ₂ = ‖d₁h‖₁` is raw closure. ANA-108 `Γ₂([d₁x]) = min_u ‖d₁x + a₂u‖₁` is repaired closure. `gammaRepair_le_gammaRaw` is an integer-list inequality under its stated hypotheses. It is not the proposed exact sequence `0 → H¹_raw → H¹_repair → im(d₁) ∩ M₂ → 0`. That sequence stays `OPEN`.
- Aleph `SevenGuards` is `replayHash`, `matchingReplay`, `terminalizer`, `exhaustive`, `zeroDefect`, `descentWitness`, `fresh`. FDA's seven guards are `accepted`, `deterministic`, `zero_residual_mass`, `skeleton_preserving`, `exhaustive`, `no_pending_lift`, `no_refusal`. The shared count is not an identification. `asserted_guards_not_evidence` and `no_guard_truth_decoder` say an all-green guard record is not evidence and not a truth decoder.
- `Aleph.Completion` is not metric completion. CODA-Q's Mathlib wrappers stay an external analytic extension. Ordinary uniform continuity is not an executable modulus.
- A-T8, `Real₀ = PrimitiveDifference ∪ Structure`, stays a historical commitment. It is not an active foundational claim and not a consequence of One.
- The projection representative `x - Cx` is not the minimum-norm representative. For `C(a,b) = (a+2b, 0)` and `x = (0,1)`, `‖x-Cx‖₁ = 3` and the distance to `im C` is `1`.
- FDA terminal soundness under the canonical embedding is a sufficient implication. The converse needs reachability and coverage hypotheses that the manuscript does not supply.
- Metric attainment of `Φ₁` in finite-dimensional real normed spaces is not attainment over the rationals. Rational data use the rational linear-programming argument. Unrestricted finite-dimensional strong LP duality is not an Aleph theorem.
