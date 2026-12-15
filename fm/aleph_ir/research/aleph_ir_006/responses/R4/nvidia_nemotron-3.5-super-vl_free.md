## D.1 Executive conclusion

Central conclusion: a failed compression can produce a useful mathematical distinction only if the obstruction witness `N(x) = N(y)` with `q(x) != q(y)` is preserved, named, and analyzed rather than discarded or “repaired away.” The packet does not establish that Aleph currently does this. Digest agreement, packed-byte round-trip, and `verified_pairs = 0` are explicitly not mathematical equivalence.

The existing Aleph approach should be **continued** in its engineering repairs (`production.py` budget/resume/verification logic, `ball.py` round-trip, `_save_state` atomicity) and **experimentally challenged** in one particular respect: the inference from an obstruction witness to a new parameter, operation, or invariant is not implemented, and `C0` subtree sharing is not evidence for `C4` shared laws. Do not abandon the approach; do not treat `bucket_pairs` emission cap as a minimality or termination proof; do not promote a name match (`WeightProfile` vs IRNF) to contract satisfaction.

## D.2 Established research

All references below are **unverified**: I did not open them. They are starting points named or implied by the packet, not commitments.

| Title | Authors | Year | Identifier | Why it matters here |
|---|---|---|---|---|
| Equality saturation: a new approach to optimization | Tate, Stepp, Tatarchuk, Lerner | 2009 | POPL 2009 (DOI unverified) | Gives the congruence setting for `N(x) = N(y)`; `q(x) != q(y)` is a predicate not respected by the congruence. |
| egg: Fast and extensible equality saturation | Willsey et al. | 2021 | arXiv:2004.03182 (unverified) | Named in packet as a name to investigate; not adopted. Provides e-graph sharing analogous to `pack_records` DAG. |
| A notion of reduction and its properties | Plotkin | 1970 | (unverified) | Basis for typed anti-unification used by `generalize.py` `anti_unify` and `detect.py` candidate pairs. |
| Abstract interpretation: a unified lattice model for static analysis of programs by construction or approximation of fixpoints | Cousot, Cousot | 1977 | POPL 1977 (unverified) | `N` as abstraction; `q` as concrete property lost by abstraction; obstruction as abstraction gap. |
| Counterexample-guided abstraction refinement | Clarke, Grumberg, Jha, Lu, Veith | 2000 | CAV 2000 (DOI unverified) | Direct analogue of required experiment B: obstruction forces refinement rather than rejection. |
| Partition refinement | Paige, Tarjan | 1987 | STOC 1987 (DOI unverified) | Normal-form candidates as partition blocks; an obstruction witness is a split that the current partition refuses. |
| Universal modeling, coding, and prediction | Rissanen | 1978 | IEEE Trans. IT (DOI unverified) | Cost-delta framing for the conjectured generating system `B = (G, Theta, C, R)`. |

This is not a survey. LeanDojo and `egg` are names to investigate; neither is adopted by this packet.

## D.3 Comparison against Aleph

**Keep:**
- `canon_module`, `module_components`, `dependency_fingerprint` in `fm/aleph_ir/aleph_ir/inventory.py` — preserve the `A.«B.C»` vs `A.B.C` distinction and the invalidation fingerprint.
- `DeclRecord`, `exact_key`, `type_key` in `fm/aleph_ir/aleph_ir/ir.py` — these are the natural carriers of `q` for an obstruction witness.
- `bucket_pairs` in `fm/aleph_ir/aleph_ir/detect.py` — the candidate-pair source; keep the `max_pairs_per_bucket` emission cap but document that it bounds emission, not the combinations loop.
- `anti_unify` in `fm/aleph_ir/aleph_ir/generalize.py` — the generalization step for law patterns.
- `pack_records`, `unpack_records`, `verify_archive`, `budget_exhausted`, `resume_reuse_decision`, `verification_report`, `package_ownership`, `classify_shards` in `fm/aleph_ir/aleph_ir/production.py` — the production repair baseline.
- `obstruction.py` exists; keep it, but it is not currently wired to `detect.py` candidate pairs.

**Missing:**
- No function maps an obstruction witness `(x, y, q)` to a new parameter, operation, or invariant.
- No protected-question interface `q` that can be evaluated on `DeclRecord`s independent of packing.
- No Python normal-form contract evaluator for PDNF, IRNF, or BQNF; the contracts live in `omega_engine_normal_forms/index.yaml` and Lean notes only.
- No code-level distinction among total decoder, realized-image decoder, quotient decoder, and conditional decoder; that distinction exists only in Lean notes (`Factors`, `Descends`, `adequate_iff_quotient`, `no_partition_append_decoder`).
- No lift/forget step driven by an obstruction witness (`lift_forget.py` exists but is not connected to `obstruction.py`).

**Duplicate (do not build):**
- Do not create a second Python IR under `src/aleph/ir/`; that tree is a Rust crate at this revision.
- Do not reimplement `canon_module` or `dependency_fingerprint`.
- Do not treat the `bucket_pairs` cap as proof that enumeration stopped or as a minimality certificate.
- Do not add a normal-form contract unless the proposal says which existing function it calls and which obligation that function does not discharge.

## D.4 Mathematics

No formula below has been executed against the repository. All are on-paper definitions or sketches.

**Definitions.** Let `N` be a representation map on declarations or terms, and let `q` be a protected question (observation, invariant, or carrier predicate). An **obstruction witness** is a pair `(x, y)` such that:

```
N(x) = N(y)   and   q(x) != q(y)
```

Decoder kinds (kept distinct per the packet):
- **Total decoder** `D`: `∀x, D(N(x)) ≃ x`.
- **Realized-image decoder**: `D` is defined on `image(N)` only.
- **Quotient decoder**: `x ~_N y` iff `N(x) = N(y)`, and `D` respects that equivalence.
- **Conditional decoder**: `D(N(x)) ≃ x` under a hypothesis `H(x)`.

**Theorem sketch (not executed, not formalized in Aleph).** If `(x, y)` is an obstruction witness for `N` and `q`, and `q` is invariant under every operation in the current signature `Σ`, then either `N` is the wrong representation for the carrier of `q`, or `Σ` must be extended by a new parameter or operation that distinguishes `x` from `y`.

Proof sketch: without a new symbol, every map definable from `N(x)` alone is equal on `x` and `y`, contradicting `q(x) != q(y)`. This is general algebra; it is a conjecture for Aleph, not a proved property of the code.

**Counterexample (elementary arithmetic, not executed in code).** Let `N(n) = n mod 2` on `ℕ`, and let `q(n) = n`. Then:

```
N(2) = 0 = N(4),   but   q(2) = 2 ≠ 4 = q(4).
```

The witness shows `N` erases magnitude; it is a sign that `N` was the wrong representation for recovering `n`, not evidence for a new operation. Proof: `2 mod 2 = 0`, `4 mod 2 = 0`, and `2 ≠ 4` by trichotomy of natural numbers.

## D.5 Positive example

Use the Aleph declarations named in the packet. `fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean` states `SameProfile` by cross-multiplication, without division:

```
a * d = b * c
```

This preserves orientation and the integer carrier; it is a local difference description that does not erase the structure `q` might need. It is therefore a positive example of what a residual or lift should keep. Packet caveat: `WeightProfile.lean` does not state a gcd-1 primitive representative and is not an IRNF instance; a name match is not contract satisfaction.

Also positive: `fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean` keeps `Descends` (`Factors` of `p` and `p ∘ t`) and `quotientStep` (an endomorphism of `Image p`) as distinct statements; `adequate_iff_quotient` is a different statement from `Descends`. That separation of total/realized-image/quotient is exactly the distinction the Python code currently lacks.

## D.6 Negative example

Counterexample from the packet: `fm/lean/Aleph/0.8.1.0.8.CyclePeriod.lean` `finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1` and does not mention `FiniteCochain`. The assumption that fails is:

> equal normal form ⇒ same carrier / same theorem

If `N` erases the carrier name, then `N(finSum_eq_period)` could equal `N(some FiniteCochain statement)` while `q(carrier)` distinguishes them. The packet note refuses identifying those carriers.

Second negative: `no_partition_append_decoder` in `fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean` shows a representation that survives permitted partition operations but fails after one more operation (append). The assumption that fails is:

> decoder closure under current operations ⇒ closure under append

Third negative: the fresh check reported `verify --digest-only` exited 2 with `full_verification` false and record reconstruction, kernel replay, and mathematical equivalence all false. The assumption that fails is:

> digest agreement ⇒ reconstruction or mathematical equivalence

## D.7 Bounded experiment

This experiment has **not** been run. It is a proposal for later.

**Inputs:**
- The four-module Ball fixture at this revision (172 declarations; reported raw bytes 567,793 and packed bytes 284,716 are packet-reported, not re-measured).
- `detect.py` `bucket_pairs` with `max_pairs_per_bucket = 200`.
- `ir.py` `DeclRecord`, `exact_key`, `type_key`.
- `inventory.py` `dependency_fingerprint`, `canon_module`.
- `production.py` `pack_records`, `unpack_records`, `budget_exhausted`.

**Algorithm:**
1. Load the 172 demo declarations as `DeclRecord`s (fixture only; not the Math corpus).
2. Run `bucket_pairs` with `budget_exhausted(started_at, now, budget_s = 60)`.
3. For each candidate pair `(r1, r2)`, compute `p1 = pack_records([r1])` and `p2 = pack_records([r2])`. If the packed bytes are equal, record an `N`-collision.
4. For each collision, compute `q = (exact_key, type_key, dependency_fingerprint, package_ownership)`. If any component differs, record an obstruction witness `(r1, r2, q)`.
5. For each witness, propose the differing component as a candidate new parameter; check whether that name is already syntactically present in either record’s binder lists or dependency lists.

**Expected outputs:** a list of `N`-collisions, a list of obstruction witnesses, and a list of candidate new parameters.

**How to check:** verify `unpack_records(p1)` reproduces `r1` and `unpack_records(p2)` reproduces `r2`; verify `q` differs despite packed-byte equality; verify the differing component is not a syntactic name already in either record.

**Success:** at least one witness whose differing component is not syntactically present in either record, suggesting a genuinely new parameter.

**Failure:** no collisions, or every collision is explained by an existing key, type, dependency, or package component.

**Resource bound:** 60 seconds wall-clock, single process, at most 200 pairs per bucket and at most 1000 total pairs. Do not claim execution unless the run is shown.

## D.8 Recommendations

- **Continue existing implementation:** `production.py` repairs (`budget_exhausted`, `resume_reuse_decision`, `verification_report`, `package_ownership`, `classify_shards`, `_save_state`) and `ball.py` `pack_records`/`unpack_records` round-trip as the engineering baseline.
- **Repair existing implementation:** document in `detect.py` that `max_pairs_per_bucket` bounds emission, not the combinations loop; wire `obstruction.py` to `detect.py` so candidate pairs can be tagged with a protected question `q`.
- **Prototype an alternative:** a Python function `obstruction_to_candidate(r1, r2, q)` that emits a candidate parameter/operation sketch using `canon_module` and `dependency_fingerprint`, without creating a second IR.
- **Investigate a mathematical obstruction:** whether `no_partition_append_decoder` requires a new operation or indicates `N` was the wrong representation; whether `SameProfile` cross-multiplication satisfies any normal-form contract.
- **Defer pending evidence:** corpus-scale claims about the 190,773 Math files; `C0` subtree sharing as evidence for `C4`; existence of a generating system `B = (G, Theta, C, R)` with positive cost delta.
- **Reject:** using `verified_pairs = 0` or digest-only as mathematical equivalence; using `finSum_eq_period` to identify `FiniteCochain` and `CyclePeriod`; treating the `WeightProfile` name match as IRNF satisfaction; abandoning the approach.

## D.9 Claim classification

- Central question (failed compression can yield a useful distinction in Aleph): **CONJECTURED**. Not established by packet measurements; no execution performed by me.
- Parity counterexample `N(n) = n mod 2`, `q(n) = n`, `N(2) = N(4)` but `q(2) != q(4)`: **PROVED**. Proof given in D.4/D.6: `2 mod 2 = 0`, `4 mod 2 = 0`, and `2 ≠ 4` by natural-number trichotomy. This is elementary arithmetic, not an Aleph execution.
- Theorem sketch that an obstruction witness forces a new parameter or a wrong representation: **CONJECTURED**. General algebra sketch only; not executed, not formalized in Aleph.
- `no_partition_append_decoder` is an obstruction witness: **UNRESOLVED**. Named Lean declaration is present in the packet, but I did not read or re-prove the Lean file.
- `SameProfile` by cross-multiplication without division: **UNRESOLVED**. Stated in the packet as Lean content; not verified by me; packet itself says it is not an IRNF instance.
- `finSum_eq_period` does not mention `FiniteCochain`: **UNRESOLVED**. Packet-reported reading of the Lean note; not re-checked by me.
- 49.85% storage reduction, 544 exported, 237 failed, 158 blocked, 45,527 declarations, 18,180 theorem bodies: **non-claims** for this response. Packet-reported PR 1390 baseline; not re-measured. I make no MEASURED claim about them.
- `pack_records`/`unpack_records` round-trip on one synthetic declaration: **UNRESOLVED**. Reported in the packet as a fresh check; I did not execute `python ballc.py run`.
- `budget_exhausted` 6-hour default, `resume_reuse_decision` four-digest rule, `verification_report` full-verification rule: **non-claims**. Described in the packet; not executed by me.
- Digest agreement is not reconstruction/kernel replay/mathematical equivalence: **UNRESOLVED** from my standpoint. Stated as a current limit in the packet; not re-tested by me.
- `C0` subtree sharing is evidence for `C4`: **CONJECTURED**. Packet labels it conjectural.
- Generating system `B` exists with `Decode(B, i)` equivalent to declaration `i` and positive cost delta: **CONJECTURED**. Not established by the packet.

No claim is labeled CHECKED or MEASURED, because I performed no executions and made no measurements in this call. Agreement with this prompt is not evidence.