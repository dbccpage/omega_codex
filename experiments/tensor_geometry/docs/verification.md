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
