# Verification record

All commands run 2026-12-26 in this repository at base
`5167740bbe1049fcd33866fd06650e0ba16cfd7f` (origin/main at build time),
on branch `arlo/tensor-geometry`.

## Toolchain

```
$ ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --version
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)

$ python3 --version
Python 3.12.3
```

## Lean

One file, Lean 4 core only (no Mathlib, no `sorry`/`admit`/`axiom`/
`native_decide`; the only non-`Init` names used are `Int.*`/`Nat.*`
core lemmas). Compiled standalone:

```
$ cd experiments/tensor_geometry/lean4
$ ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean TensorGeometry.lean
```

Exit code 0, no errors, no warnings. The file ends with `#print axioms`
for its ten principal results; the complete output is:

```
'strassen_eq' depends on axioms: [propext, Quot.sound]
'M2_rank_le_7' depends on axioms: [propext, Quot.sound]
'not_rankLE_M2_one' depends on axioms: [propext, Quot.sound]
'not_rankLE_M2_zero' depends on axioms: [propext, Quot.sound]
'D3_rank_le_2' depends on axioms: [propext, Quot.sound]
'not_rankLE_D3_one' depends on axioms: [propext, Quot.sound]
'RankLE_kron' depends on axioms: [propext, Quot.sound]
'M2_kron_rank_le_49' depends on axioms: [propext, Quot.sound]
'wire_product_ne_M2' depends on axioms: [propext, Quot.sound]
'wire_perm' depends on axioms: [propext, Quot.sound]
```

That is: every result depends only on `propext` and `Quot.sound` (the
axioms built into Lean's `funext`/quotient machinery). No `sorryAx`,
no `Classical.choice`, no added axioms.

Principal results, for reference:

| Theorem | Statement (finite content) |
|---|---|
| `strassen_eq` | the post's 7 Strassen terms sum to `M2` (64 entries, `decide`) |
| `M2_rank_le_7` | `RankLE M2 7` |
| `not_rankLE_M2_one` | `¬ RankLE M2 1` (entry argument) |
| `not_rankLE_M2_zero` | `¬ RankLE M2 0` |
| `D3_rank_le_2` | `RankLE (D3 2) 2` |
| `not_rankLE_D3_one` | `¬ RankLE (D3 2) 1` (entry argument) |
| `RankLE_kron` | `RankLE T r → RankLE S s → RankLE (kron T S) (r * s)` |
| `M2_kron_rank_le_49` | `RankLE (kron M2 M2) 49` |
| `wire_product_ne_M2` | `W4 ≠ M2`, witness entry `(2,2,0)` |
| `wire_perm` | `W4 a b c = M2 (bitswap a) b (bitswap c)`, all 64 entries |

## Python checks

Stdlib only; exact arithmetic (`int`, `fractions.Fraction`) in every
check whose result is claimed exact. The one non-rational input,
`cos(120°) = -1/2` in check (iv), is a supplied exact value and is
labelled as such in the output.

```
$ cd experiments/tensor_geometry/code
$ python3 checks.py
```

Exit code 0. Complete output:

```
[PASS] (i) M(2): formula form == printed NumPy array -- 64/64 entries agree
[PASS] (ii) Strassen 7-term decomposition reproduces M(2) -- 64/64 entries agree, integer arithmetic
[PASS] (iii-a) feasibility point a=b=c=2/3: phi(T)=48 < 64=phi(S) -- a+b+c=2, 2^(6a)=16, phi(T)=48
[PASS] (iii-b) AM-HM chain at a=b=c=2/3 -- s=2, (sum 1/a)^-1=2/9, s/9=2/9, s-inv=16/9, 8s/9=16/9
[PASS] (iii-b) AM-HM chain at a=b=c=3/8 -- s=9/8, (sum 1/a)^-1=1/8, s/9=1/8, s-inv=1, 8s/9=1, 2s=9/4 (constraint tight, objective 9/4)
[PASS] (iv) Goemans-Williamson K3 value = 9/4 (cos120=-1/2 supplied) -- ||u_i-u_j||^2=3, per edge=3/4, total=9/4
[PASS] (v) S/T flattening ranks reproduce the post's '64 129' outputs -- T shape=(129, 129, 129); axis 0: rank Flat(S)=64, rank Flat(T)=129; axis 1: rank Flat(S)=64, rank Flat(T)=129; axis 2: rank Flat(S)=64, rank Flat(T)=129
[PASS] (vi-a) wire product W != M(2) as arrays (literal reading) -- 12/64 entries differ; W[2][2][0]=1 vs M(2)[2][2][0]=0; W[1][2][0]=0 vs M(2)[1][2][0]=1
[PASS] (vi-b) repair: W[a][b][c] = M(2)[swap(a)][b][swap(c)] for all 64 -- bit-swap in axes A and C only; identity map elsewhere
[PASS] (vi-c) bit-swap census: exactly one of 8 combinations repairs W -- working combinations (swapA, swapB, swapC): [(True, False, True)]
[PASS] (vi-d) S4^3 census: W is a within-axis permutation of M(2) -- 8 of 13824 permutation triples (pi_A, pi_B, pi_C) satisfy W[a][b][c] = M(2)[pi_A(a)][pi_B(b)][pi_C(c)] for all entries; the identity triple is not among them

ALL CHECKS PASSED
```

## Source provenance

```
$ sha256sum page.html        # fetched 2026-12-26 from the post's URL
0035b6dbfa432996cb72a07239400a0a3b899363654c82eb046c2a087d131ee2  (77,213 bytes)
```

---

# Extension receipts (ALEPH commission, 2026-12-26)

## Lean — `FiniteObstruction.lean` (§§5, 6, 7, 11, 12)

```
$ ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean FiniteObstruction.lean
```
Exit code 0. Complete `#print axioms` output:

```
'obstruction_rule' depends on axioms: [propext, Quot.sound]
'boolWitness_mono' depends on axioms: [propext, Quot.sound]
'boolWitness_values' depends on axioms: [propext]
'boolWitness_circular' depends on axioms: [propext]
'no_single_scalar_monotone_V' depends on axioms: [propext]
'atomCount_orComp_eq_iff' does not depend on any axioms
'dC4_triangle' depends on axioms: [propext, Quot.sound]
'gramC4_witness_neg' depends on axioms: [propext]
'presSwap_injective' depends on axioms: [propext, Quot.sound]
'presBits_injective_at' depends on axioms: [propext, Quot.sound]
'false_identification' depends on axioms: [propext]
```

Note: an early draft of the V-poset relation used core's `BEq (Fin n)`
instance, which routes through `Classical.choice`; the audit caught
it, the relation now compares `.val`s (Nat `BEq`), and
`no_single_scalar_monotone_V` depends on `[propext]` only. No
`sorryAx` and no `Classical.choice` anywhere in the three files.

## Lean — `LggrSlice.lean` (§8)

```
$ ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean LggrSlice.lean
```
Exit code 0. Complete `#print axioms` output:

```
'T5_sliceRank_le_3' depends on axioms: [propext, Quot.sound]
'S5_sliceRank_le_5' depends on axioms: [propext, Quot.sound]
```

## Python — `finite_checks.py` (§§7, 8, 9, 11, 13)

```
$ cd experiments/tensor_geometry/code
$ python3 finite_checks.py
```
Exit code 0. Complete output:

```
[PASS] (A1) C4 metric: triangle inequalities (64 triples, integers)
[PASS] (A2) C4 centered Gram matrix matches the explicit matrix -- B[0] = ['3/4', '1/4', '-5/4', '1/4']
[PASS] (A3) witness v=(1,-1,1,-1): v^T B v = -4 < 0 (not PSD, hence not Euclidean-realizable) -- v^T B v = -4
[PASS] (A4) contrast: equilateral 3-point Gram matrix is PSD (all 7 principal minors >= 0) -- Bt = [['1/3', '-1/6', '-1/6'], ['-1/6', '1/3', '-1/6'], ['-1/6', '-1/6', '1/3']]
[PASS] (B1) T: iterated direct sum == Lean block formula -- 125/125 entries agree
[PASS] (B2) all flattening ranks of S and T equal 5 (flattenings do NOT separate S from T) -- axis 0: Flat(S)=5, Flat(T)=5; axis 1: Flat(S)=5, Flat(T)=5; axis 2: Flat(S)=5, Flat(T)=5
[PASS] (C) spectral comparison: 5 > 3*2^(2/3), by cubing (integers) -- 5^3 = 125 > 108 = (3*2^(2/3))^3
[PASS] (D1) small-m enumeration: m+1 distinct single-swap presentations; 2^m distinct independent presentations
[PASS] (D2) m=500,000: 2^18 = 262144 < 500001 <= 524288 = 2^19, fixed-width description = 19 bits; worst-case discovery = 500,000 probes; independent case = 500,000 bits -- ceil(log2(500001)) = 19
       (E) section-9 instance at m=500,000: C_description: L = 19 bits, U = 19 bits (gap 0, certified optimal relative to the fixed-width model); C_discovery <= 500,000 probes (worst case, separate currency); C_reconstruction = 1,000,000 row positions written; C_verification under the promise = 19-bit code comparison + spot probes (model-relative; see paper).
[PASS] (E) U = L = 19 bits for the section-11 family (description model only)
[PASS] (F1) all five candidate families are monotones on the corpus (validated against the exhaustive truth table) -- corpus of 8 tensors, 64 ordered pairs, 4096 map triples per pair
[PASS] (F2) pairs where flattenings fail but rank/slice separates -- 1 ordered pairs: [('PAR', 'D')]
[PASS] (F3) pairs no candidate family separates (family incomplete on this corpus; the Boolean witness still separates, by construction) -- 1 ordered pairs: [('D', 'PAR')]
       (F) monotone values: 0: flat0=0, flat1=0, flat2=0, rank=0, slice=0; D: flat0=2, flat1=2, flat2=2, rank=2, slice=2; J: flat0=1, flat1=1, flat2=1, rank=1, slice=1; S_post: flat0=2, flat1=2, flat2=1, rank=2, slice=1; T_post: flat0=1, flat1=2, flat2=2, rank=2, slice=1; U1: flat0=1, flat1=1, flat2=1, rank=1, slice=1; PAR: flat0=2, flat1=2, flat2=2, rank=3, slice=2; V: flat0=2, flat1=2, flat2=1, rank=2, slice=1

ALL CHECKS PASSED
```

---

## Addendum v0.3.0 — DTA and reconstruction costs (2026-12-26)

### Lean: `lean4/DtaReconstruction.lean`

```
$ cd experiments/tensor_geometry/lean4
$ ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean DtaReconstruction.lean
```

Exit code 0; no errors, no warnings. The only output is the
`#print axioms` receipts:

```
'attained_length_le' depends on axioms: [propext, Quot.sound]
'message_necessary' depends on axioms: [propext, Quot.sound]
'message_sufficient' depends on axioms: [propext]
'message_bits_iff' depends on axioms: [propext, Quot.sound]
'determined_iff' depends on axioms: [propext]
'determined_total_decoder' depends on axioms: [propext]
'observed_data_recoverable' does not depend on any axioms
'two_rules_agree_train_disagree_new' depends on axioms: [propext]
'demand_determined_rule_not_identified' depends on axioms: [propext]
'witness_not_separator_for_coarser_observation' depends on axioms: [propext]
```

Axioms ⊆ {propext, Quot.sound} throughout; no `sorryAx`, no
`Classical.choice`, no `native_decide`. (Core's
`List.Nodup.length_le_of_subset` carries `Classical.choice`; the
counting is therefore proved in decoder form,
`attained_length_le`.)

### Python controls: `code/dta_controls.py`

```
$ cd experiments/tensor_geometry/code
$ python3 dta_controls.py
```

Exit code 0. Complete output:

```

== S0. Supplied benchmark figures (SUPPLIED; arithmetic audit only) ==
PASS  S0 average row size: 426240 / 512 = 832.5 exactly
PASS  S0 original gap: HSC - DTA = 471
PASS  S0 untying only the repeated reference: +6 bytes
PASS  S0 wrapper removal reverses the comparison: 49,135 (DTA) > 49,104 (HSC) by 31  -- sign flips: -471 -> +31
PASS  S0 frequency-reorder gap 172 has no operands to recompute  -- SUPPLIED only, recorded as such
PASS  S0 dictionary figure 16,593 is a different serialization  -- SUPPLIED only; not comparable byte-for-byte with DTA/HSC
PASS  S0 WSC control arithmetic (paper A-20): 324+16797=17121, 798+42=840

== S1. Discovery frozen before held-out records are opened ==
training rows: 8; distinct normalized contexts: 1; goals: 2; proofs: 8; proof shapes: 2
PASS  S1 training has exactly two normalized proof shapes  -- shapes=2
  frozen rule for shape pair: pattern=['pair', ['app', ['const', ['hole', 0]], ['var', 'v0']], ['app', ['const', ['hole', 0]], ['var', 'v0']]] holes=1 search_ops_so_far=9
  frozen rule for shape app: pattern=['app', ['const', ['hole', 0]], ['var', 'v0']] holes=1 search_ops_so_far=13
PASS  S1 tied rule discovered: one hole at both function slots  -- pattern=['pair', ['app', ['const', ['hole', 0]], ['var', 'v0']], ['app', ['const', ['hole', 0]], ['var', 'v0']]]
  held-out[metadata]: 2/2 matched, 0 exceptions (normalized row + empty vector)
  held-out[new_slots]: 2/2 matched, 0 exceptions (normalized row + empty vector)
  held-out[unseen_template]: 0/2 matched, 2 exceptions (normalized row + empty vector)
  held-out[rule_miss]: 0/2 matched, 2 exceptions (normalized row + empty vector)
PASS  S1 family overlap reported: held-out shapes seen in training  -- overlap=6 of 8 held-out rows (metadata, new-slot AND rule-miss rows share the training shape; only the unseen template is shape-disjoint)
PASS  S1 metadata-only changes all match the frozen rules
PASS  S1 new slots generalize (fresh references match)
PASS  S1 structurally unseen template does not match (kept separate)
PASS  S1 rule misses are exceptions with empty call vectors
  distinct residual vectors over training rows: 4
PASS  S1 residual vectors reported  -- one distinct vector per captured reference; each vector serves one shape-A row and one shape-B row

== S2. g/h control: same context, identical dependent type ==
PASS  S2 g and h carry the identical type term in one context
  (g x, g x): tied-match=True scope_ok=True type_ok=True
  (h x, h x): tied-match=True scope_ok=True type_ok=True
  (g x, h x): tied-match=False scope_ok=True type_ok=True
  (k x, k x) new slot: tied-match=True scope_ok=True type_ok=True
  (g x, g y) changed occurrence: tied-match=False scope_ok=True type_ok=True
PASS  S2 (g x, g x) accepted under the tied rule
PASS  S2 (h x, h x) accepted under the tied rule
PASS  S2 (g x, h x) REJECTED under the tied rule
PASS  S2 (g x, h x) is nevertheless scope- and type-valid (a rule miss, not an invalid input)
PASS  S2 generalization to a new slot (k x, k x) accepted
PASS  S2 changed occurrence (g x, g y): unchanged context and goal, scope and type both still valid
  g retyped, proof fixed: scope_ok=True type_ok=False
PASS  S2 type change of g: scope validity and type validity separate  -- scope VALID, type INVALID, recorded separately

== S3. Exceptions: three distinct outcomes, replay, break-even ==
  outcomes over 12 rows: {'OK': 10, 'RULE_MISS': 2}
PASS  S3 valid rule misses are RULE_MISS, kept in exact order
PASS  S3 independent replay reconstructs every row byte-exactly
PASS  S3 invalid input is INVALID_INPUT, not a rule miss
PASS  S3 budget exhaustion is BUDGET_EXHAUSTED, distinct from a miss
  exception-rate sweep (capsule = rules + calls + exception rows; baseline = exact dictionary over the same rows):
    rate=0.00 exceptions=0 capsule=22747 dictionary=1817
    rate=0.01 exceptions=2 capsule=23540 dictionary=2839
    rate=0.02 exceptions=4 capsule=24334 dictionary=3861
    rate=0.05 exceptions=10 capsule=26716 dictionary=6927
    rate=0.10 exceptions=20 capsule=30706 dictionary=12057
    rate=0.20 exceptions=40 capsule=38686 dictionary=22317
PASS  S3 break-even point reported including overhead  -- capsule first exceeds dictionary at rate=0.0 (None = not within the swept range)

== S4. Scheme comparison, common outer encoding ==
  template schemes (wrapper depth 0): tied=181 untied=215
PASS  S4 tied scheme is smaller than untied (one filler per row instead of two)
  wrapper depth 0: {'dictionary': 4943, 'dag_sequential': 364, 'dag_frequency': 365}
  wrapper depth 1: {'dictionary': 5051, 'dag_sequential': 471, 'dag_frequency': 471}
  wrapper depth 2: {'dictionary': 5159, 'dag_sequential': 571, 'dag_frequency': 571}
PASS  S4 frequency numbering changes the DAG payload size  -- identifier numbering is a real cost variable, as supplied
PASS  S4 wrapper depth strictly increases stored-entry bytes
  currencies for the unwrapped corpus (kept separate):
    C_search (discovery node visits): 13
    C_description: the byte table above (per scheme)
    C_reconstruction (DAG intern visits, depth 0): 176
    C_verification: S3's independent replay (row-wise comparison); not charged in bytes
PASS  S4 no promotion is made on bytes alone  -- four currencies reported separately, per the addendum

== S5. Smallest real proof-bearing Aleph export ==
  fm/lean/Aleph: 838 files; 603 have imports (REFUSED for standalone export: kernel-checking them needs the aggregate build, not run here); 235 import-free
  checked-JSON census: 235 import-free files, 8184 declarations (regex census; NOT kernel-checked)
  export selection: smallest proof-bearing import-free file = UnorderedPairs.lean (970 bytes, 3 declarations, theorems: ['unordered_pairs_values', 'unordered_pairs_pos'])
  kernel check: pristine file + appended ['#print axioms UnorderedPairs.unordered_pairs_values', '#print axioms UnorderedPairs.unordered_pairs_pos'] compiled from /tmp/dta_export_audit.lean: exit=0 stderr-lines=0
    'UnorderedPairs.unordered_pairs_values' does not depend on any axioms
    'UnorderedPairs.unordered_pairs_pos' depends on axioms: [propext, Quot.sound]
PASS  S5 census covers exactly the import-free Aleph files  -- 235 files, 8184 declarations, 233 of them proof-bearing
PASS  S5 kernel-checked Lean: the exported file compiles (exit 0)  -- checked JSON (the census above) is labelled separately from kernel-checked Lean (this one compile)
PASS  S5 axiom audit of the exported file recorded  -- FINDING: exported file meets the package standard (no sorryAx, no Classical.choice)
  omitted fields: proof bodies are not decomposed into the synthetic fixture's ctx/goal/proof schema (tactic proofs do not map onto it); docstrings and comments are not exported; the census records declaration kind + name + file bytes.
  refusals: every Aleph file with imports (the aggregate build was not run; heavy-build policy), counted above; import-free files other than the selected one are censused as checked JSON only, not kernel-checked.

== S6. Supplied benchmark dataset: availability ==
PASS  S6 no file in this repository matches the supplied size/SHA  -- the 512-row / 426,240-byte benchmark and the corrected review fixture were not found in the repo or the workspace locations searched; Jeremy's figures for them stay SUPPLIED (S0)

36/36 checks passed
ALL CHECKS PASSED
```

Notes on the addendum receipts: S0 audits the internal arithmetic of the SUPPLIED
benchmark figures only (A-27); the dataset itself was not found (S6, A-28). S5's
kernel check compiles a copy of the pristine `UnorderedPairs.lean` with the two
`#print axioms` lines appended, at `/tmp/dta_export_audit.lean`; the axiom lines
it prints are reproduced inside the S5 block above. An earlier mis-scoped S5
draft (kernel-compiling all 235 import-free files) was replaced before delivery
and none of its output is used.

## Addendum v0.4.0 — global obstruction (§10.2), 2026-12-26

Commands (pinned toolchain; run from the experiment directory):

```
~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --version
# Lean (version 4.35.0, x86_64-unknown-linux-gnu,
#  commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)

~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean lean4/GlobalObstruction.lean
# exit 0; only output is the #print axioms lines:

'columns_constant_on_blocks' depends on axioms: [propext, Quot.sound]
'w1_singles_feasible' does not depend on any axioms
'w1_pairs_separable' does not depend on any axioms
'w1_pair_fails' does not depend on any axioms
'w1_feasible_pairs_count' does not depend on any axioms
'w2_depth3_witness' does not depend on any axioms
'w2_minimal_batch' does not depend on any axioms
'count1_witness' does not depend on any axioms
'count1_depth4' does not depend on any axioms
'pcompat_not_transitive' depends on axioms: [propext]
'prows_pairwise_conflict' depends on axioms: [propext]
'prows_no_two_block' does not depend on any axioms

DTA3_RESULTS=<review archive>/results.txt python3 code/obstruction_checks.py
# exit 0; 35 checks, all [PASS]; full output below.
```

`obstruction_checks.py` full output:

```
[PASS] W1 all 16 single rows allowed — got 16
[PASS] W1 every chosen pair can differ (6/6)
[PASS] W1 rows 0011+0101 give 4 distinct columns
[PASS] W1 the pair batch is infeasible at K=2
[PASS] W1 residual formula N = 88 — formula 88
[PASS] W1 brute-force feasible two-row outputs = 88 — brute 88
[PASS] W1 decomposition 4 + S(4,2)*(4)_2 = 4 + 84
[PASS] W1 7 bits suffice, 6 cannot
[PASS] W1 uncapped outputs = 256
[PASS] W1 test distinguishes capped from uncapped
[PASS] W1 encode/decode round trip on all 88 outputs
[PASS] W1 codes fit in 7 bits
[PASS] W2 max joint counts r=0..4 are 1,2,4,5,5 — got [1, 2, 4, 5, 5]
[PASS] W2 earliest obstruction depth is r=3 (not 4)
[PASS] W2 no failed batch at depth 1
[PASS] W2 no failed batch at depth 2
[PASS] W2 failed batches exist at depth 3 — 6720 of 32768
[PASS] W2 earliest-depth failure: every proper sub-batch feasible
[PASS] W2 sharpness batch of 4 rows yields 5 classes
[PASS] W2 deleting any one of the 4 rows leaves 4 classes
[PASS] W2 no inclusion-minimal failed batch of 5 unit/zero rows
[PASS] W3 archive-variant rows pairwise incompatible (3/3)
[PASS] W3 all three rows: no 2-block assignment
[PASS] W3 every proper subset admits 2 blocks
[PASS] W3 agreement-where-observed is not transitive
[PASS] W3 literal rows 01*,01,10: compatibility pattern [True, False, False] — got [True, False, False]
[PASS] W3 literal triple admits 2 blocks (does not obstruct)
[PASS] C1 residual formula = brute force on 1360-case grid — 1360 cases, 0 bad
[PASS] C2 max joint class count = sum_i min(s_i, q^r), grid — 0 bad
[PASS] C3 growth r=1,2,4: N = 16, 88, 1696 — got [16, 88, 1696]
[PASS] C3 growth bits r=1,2,4,8,16 = 4,7,11,19,35 — got [4, 7, 11, 19, 35]
[PASS] D1 archive source is 5639 bytes
[PASS] D1 archive TIED 5969 / IND 6056 / HSC 2656
[PASS] D1 archive count: 88 outputs, 7 bits, 6/6 pairs
[PASS] D1 archive exhaustive partition cases 1360

ALL CHECKS PASSED
```

Notes on the addendum receipts: the general Theorems 1–5 of §10.2 are
paper proofs; the Lean file carries the necessity lemma and the finite
witnesses, and the Python grid (C1: 1,360 labeled-partition cases;
C2: max-joint grid) verifies the counting formulas against brute-force
enumeration of distinct tables. The D1 checks read the DTA-3 review
archive's `results.txt` (supplied file); without `DTA3_RESULTS` they
are skipped, not failed. Two commissioning-note discrepancies were
found and are recorded in A-36 (depth separation is 2/3, not 3/4) and
A-40 (the literal partial rows `01*`, `01`, `10` do not obstruct;
the archive variant does). The archive's own `count.py` had already
verified the same formula on the same grid (A-39); the recomputation
here is independent and agrees, including the archive's r=16 growth
figure 30,064,377,856 (formula-recomputed).


## PR #1678 review repair — 2026-12-26

Reviewed head `3c18f29bde8c7d862c5ea9ab86860083c04d48fc` against the
PR base and checked merge compatibility with current main
`8605fed24f`. All repairs are within `experiments/tensor_geometry`.
The earlier receipts above are preserved as historical run records.

Repairs: ordered batches (repetitions allowed), the inequality
`earliest failure depth ≤ largest minimal-witness size`, explicit
occurrence-history orientation for the partial words, and a Lean
`prows_no_two_block` statement that checks the actual words through
`threeCompatible` for all Boolean labels. Added the positive literal
triple theorem. Explicitly requested unreadable archive inputs now
fail instead of being silently skipped. The reproduction commands
now move from `lean4` to `../code`.

Fresh verification, from the repository root, with the official
Lean 4.35.0 Linux release (commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`):

```sh
# LEAN names the pinned 4.35.0 executable.
"$LEAN" experiments/tensor_geometry/lean4/GlobalObstruction.lean
python3 experiments/tensor_geometry/code/obstruction_checks.py
python3 -m unittest discover -s experiments/tensor_geometry/code -p test_obstruction_checks.py -v
```

- Lean: exit 0, no warnings; all 13 printed axiom reports remain within
  `{propext, Quot.sound}`. In particular the repaired
  `prows_no_two_block` and new `literal_prows_two_block` each depend
  on `[propext]`. The earlier pigeonhole-only statement had no axioms;
  its earlier receipt is not the receipt for the repaired statement.
- Python: exit 0; 31 PASS, including all 1,360 formula cases with zero
  mismatches. D1 was explicitly SKIP: the review archive was not
  available in this workspace. This review does not claim to replay
  the four archive checks in the historical 35-check receipt.
- Archive-input regression suite: four tests passed (unrequested,
  missing path, directory, and malformed contents).
- CLI negative control: with `DTA3_RESULTS` set to a nonexistent file,
  the full checker exits 1, reports the requested input as unreadable,
  and does not print `ALL CHECKS PASSED`.
- Lean semantic negative control: isolate `pcompat`, the three words,
  `threeCompatible`, and `prows_no_two_block`; replace `prow3` with
  `prow1`. Lean rejects the no-two-block theorem with `Tactic decide
  proved that the proposition ... is false`. Thus the obstruction
  statement now depends on the incompatibilities, not just on three
  items receiving two labels.
- `git diff --check`: passed. `git merge-tree --write-tree HEAD
  origin/main` on the reviewed starting head: clean. Changes in main
  since the original PR base do not change the experiment's base files.

Hosted CI limits: the existing `pr-fast` run 51972671363 fails in
lane selection before any test, because
`anomalon.omega_engine.operations.use_cases.cicd.pr_fast_gate` cannot
be imported (`No module named 'anomalon'`). The workflow is identical
on the PR head and current main, and neither contains that package.
Vercel reports failure, but deployment inspection was unavailable
(404 for the deployment, 403 when listing it under the recorded team).
These statuses are not reported as passing local verification.

Checked source SHA-256 values:

- `lean4/GlobalObstruction.lean`: `1fc6378d07cbea0af952518207af8b30b4a835eb7ea64d5b06242bee0b1bd0b8`
- `code/obstruction_checks.py`: `b5c48582a6960c2e021e311879fadc952e1473d07be755adf25848df2efde03e`
- `code/test_obstruction_checks.py`: `7cdd194750e2dd3fe2d196a5ae3b38402aaea2fbba00267745328dd1020c2913`
