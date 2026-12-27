# PROOF — marked partition characterization (MUSE-IR-004 CP3)

AuthorityEffect: None. Tags: PROVED (inspectable proof below; Lean where
noted), FINITELY CHECKED (exhaustive finite enumeration in
`regression.py`/`test_marked.py`), ASSUMED (term of the setting),
REFUTED, OPEN.

## Setting and where each ingredient enters

- `A` finite alphabet, `P ⊆ A` probed literals, `x, y ∈ A*` (empty word
  included), `z ∈ P*`. [ASSUMED as setting]
- `K(x)` = (length, position equality relation). Length is retained:
  `K(ε) ≠ K([a])`, `K([a]) ≠ K([a,a])`. [definition]
- `x ~_P y` iff `∀ z ∈ P*, K(x++z) = K(y++z)`. [definition]
- Marked report `M_P(x)`: position partition of `x`; class of probed
  literal `p` marked by `p`; other classes unlabelled, mutually distinct.
  Canonical encodings: Python rank-among-unlabelled (`marked.py`), Lean
  first-occurrence index (`MarkedPartition.lean`). Same abstract report,
  different encodings; fibre equivalence of the two encodings is
  FINITELY CHECKED, formal encoding-equivalence is OPEN (obligation O1).
- Literal identity enters exactly at: probed marks (named `p`), probe
  appends `x++[p]`, and equality tests `x_i = p`. Unlabelled classes
  carry no literal identity: permuting unprobed literals while fixing
  `P` pointwise leaves `M_P` unchanged. [PROVED by encoding definition;
  FINITELY CHECKED]
- Literal equality (decidable, on named literals) enters in `K` and in
  old-new pair tests. Known alphabet `A` enters only in decoding /
  threshold / sole-unprobed append — not in the characterization.
  Closure used: `P*` closed under prefixing one probed letter
  (`[p]++z ∈ P*`), and `A*` closed under append. No other closure.

Presentations: first-occurrence labels and last-occurrence labels are
presentations of `K`, not `K` itself. `x=(7,9,7)`: classes
`{0,2},{1}`; first labels `(0,1,0)`; last labels `(2,1,2)`. Within one
convention tuple equality ⟺ `K` equality; across conventions tuples
differ and must not be compared. [PROVED: label equality ⟺ literal
equality for occurring literals, both conventions; first-label case also
in Lean `firstLabels_eq_iff`; last-label Lean formalization OPEN O2;
both FINITELY CHECKED]

## Characterization

Conditions `C_P(x,y)`: (i) `K(x)=K(y)`; (ii) for every position `i` and
`p ∈ P`, `x_i = p ⟺ y_i = p` (with `K` equality giving equal lengths,
so positions align).

| # | Statement | Depends | Terms | Reason | Tag |
|---|---|---|---|---|---|
| 1 | `M_P(x)=M_P(y) ⟺ C_P(x,y)` | encoding def | `P` fixed; marks named | Entry equality ⟺ literal equality within a word (probed: mark names literal; unlabelled: distinct classes distinct entries; mixed: mark vs no mark). So report equality gives (i) by transferring entry equality across positions, and (ii) because a `p`-marked entry at `i` forces the other word's entry at `i` to be `p`-marked. Conversely (i)+(ii) fix every entry: probed entries by (ii), unlabelled class identity by (i) (first-occurrence/rank of a class is read off the relation). | PROVED; Lean `marked_eq_iff_conditions` |
| 2 | `C_P(x,y) ⟹ ∀z∈P*, K(x++z)=K(y++z)` | 1 | `z` over `P` only | Pair classification in `x++z` vs `y++z` (equal lengths by (i)): old-old pairs by (i); new-new pairs identical suffix `z` both sides; old-new pair `(i, n+k)`: equality ⟺ `x_i = z_k`, and `z_k ∈ P`, so by (ii) ⟺ `y_i = z_k`. | PROVED; Lean `conditions_all_futures` |
| 3 | Singleton profile ⟹ `C_P(x,y)` | defs | each `p∈P` probed once; repeats add nothing, omissions = smaller `P` | `z=ε` gives (i). For (ii), in `K(x++[p])` vs `K(y++[p])` compare old position `i` with new position `n`: equality ⟺ `x_i=p`, resp. `y_i=p`; profile equality identifies the two. | PROVED; Lean `conditions_of_singleton` |
| 4 | `M_P(x)=M_P(y) ⟺ x ~_P y ⟺` singleton profiles equal | 1,2,3 | — | 1+2: marked ⟹ all futures; all futures ⟹ singleton (ε and `[p]` are in `P*`); 3+1: singleton ⟹ marked. | PROVED; Lean `marked_eq_iff_all_futures`, `marked_eq_iff_singleton`; FINITELY CHECKED fibres, all `P⊆{7,8,9}`, lengths 0..4, suffixes ≤3, both label conventions |
| 5 | `M_P` refines `K`; `M_P(x)=M_P(y) ⟹ K(x++[p])=K(y++[p])`, `p∈P` | 4 | `p` named probed | Corollaries (`z=ε`, `z=[p]`). | PROVED; Lean `marked_refines_k`, `marked_determines_append_probe` |
| 6 | `K` alone does not determine `K(x++[p])` | — | — | Smallest counterexample: `P={7}`, `K([7])=K([8])`, `K([7,7])≠K([8,7])`. | PROVED; Lean `k_alone_not_determine` |

Append on the report: appending `p∈P` is determined by `(M_P(x),P,p)`
alone (new entry marked `p`, old entries unchanged). Appending unprobed
`a`: determined from `(M_P(x),P,a)` alone iff no unlabelled class is
present; with the extra term "known `A`, `A∖P={a}`" it is determined
even then (any unlabelled class must carry `a`); with ≥2 unprobed
literals and an unlabelled class present it is not determined
(witness `[c]` vs `[d]`, append `c`). Freshness/identification
certificates are further extra terms, not in the report.
[PROVED by 4 + witness; FINITELY CHECKED incl. held-out alphabet]

## Universal property; cost

A report `R` is adequate (for `P`) if `R` refines `K`
(`R(x)=R(y) ⟹ K(x)=K(y)`) and is append-stable for probed letters
(`R(x)=R(y) ⟹ R(x++[p])=R(y++[p])`, `p∈P`).

| # | Statement | Depends | Terms | Reason | Tag |
|---|---|---|---|---|---|
| 7 | Adequate `R`: `R(x)=R(y) ⟹ M_P(x)=M_P(y)` | 3,4 | `R` any type | Refinement gives `K` equality at `x,y` and at `x++[p],y++[p]` (via stability); that is the singleton profile; apply 3,1. | PROVED; Lean `universal_coarsest` |
| 8 | `M_P` itself is adequate | 4,5 | — | Refines `K` by 5; append-stable: `M_P(x)=M_P(y) ⟹ x~_P y ⟹ x++[p] ~_P y++[p]` (futures `z ↦ [p]++z ∈ P*`) `⟹ M_P` equal by 4. | PROVED |
| 9 | Induced append ops exist on the realized image `Im(M_P)`, uniquely there | 8 | image only | `append_p(M_P(x)) := M_P(x++[p])` is well-defined by 8 and forced on the image. | PROVED |
| 10 | Extension of `append_p` / a decoder beyond `Im(M_P)` is not canonical | 9 | priced term: choice/section | Off-image values are unconstrained by adequacy. Extending requires extra data: a section `s` of `M_P` over its image (choice of representative per fibre) plus arbitrary off-image defaults, or an explicit decoder+default rule. Different choices agree on the image, may differ off it. A decoder to the word itself (inverse) exists iff threshold below; a section is not an inverse on the full domain; a general existence argument may use choice, whereas an ordered finite known alphabet allows an explicit least representative. | PROVED (non-canonicity: two extensions differing off-image); existence of section ASSUMED if choice invoked |

Cost minimized = distinctions, precisely: by 7+8, `M_P` is the coarsest
adequate report — its fibres are exactly the `~_P` classes, it identifies
every pair any adequate report may identify, and no strictly coarser
report is adequate. That is a statement about the partition of `A*`
(distinctions retained), NOT about bits, description length, or
computation: an encoding of `M_P` (entry tuple, dictionary of classes,
rank vs first-index naming) may use more or fewer bits than another
encoding of the same partition, and a dictionary representation is an
upper-bound construction, not a storage lower bound. No bit/computation
lower bound is claimed. [PROVED as stated; bit/computation bounds OPEN /
not claimed, O3]

## Probe threshold

Domain `A*` (contains length-1 words; on length-0-only inputs every `P`
is trivially injective — threshold is about `A*`).

| # | Statement | Depends | Terms | Reason | Tag |
|---|---|---|---|---|---|
| 11 | `M_P` injective on `A*` ⟺ `|A∖P| ≤ 1` | 1 | fixed finite known `A`; all singleton probes `p∈P` allowed | ⟸: probed positions read off marks; unlabelled positions, if any, must carry the sole unprobed literal. ⟹: if `c≠d` both unprobed, `M_P([c])=M_P([d])`, `[c]≠[d]`. | PROVED; Lean `fresh_unprobed_failure` (necessity witness); finite-alphabet sufficiency is mathematical and FINITELY CHECKED, not yet formalized on restricted words |
| 12 | Min distinct fixed named probes for injectivity `= max(0, |A|-1)` | 11 | `P` fixed in advance, named literals, counted distinct | Sufficiency: `P = A` minus one literal (or `∅` if `|A|≤1`). Necessity: `|P| ≤ |A|-2` leaves ≥2 unprobed, apply 11. Edge cases: `A=∅`: `A*={ε}` only, `P=∅`, min `0=max(0,-1)` ✓. `A={a}`: `P=∅` already injective (`K` = length determines `a^n`), min `0=|A|-1` ✓. `|A|≥2`: min `|A|-1≥1`. | PROVED |
| 13 | Fresh unprobed failure, smallest counterexample | 11 | — | Any `c≠d ∉ P`: `[c]` vs `[d]`, length 1, minimal since length 0 has only `ε`. Also append form: same report, appending `c` separates. | PROVED; Lean `fresh_unprobed_failure` |

Distinctions not covered by 11–12:
- Adaptive probing: choosing the next probe from previous observations
  is a strategy (decision tree), not a fixed `P`; per-path distinct
  probes, worst-case probes, and strategy size are different counts.
  E.g. `A={7,8,9}`, length-1 word: probe 7, then adaptively 8 only if
  needed — worst case still 2, sometimes 1. No adaptive minimum is
  claimed. [OPEN O4]
- Unknown/unbounded alphabet: no finite fixed `P` is injective; fresh
  `c,d∉P` always exist. Characterization 4 is unaffected (it never used
  known `A`). [PROVED by 13]
- Encoding: injectivity is of the abstract report; a non-injective
  encoding of it (e.g. dropping marks) is a different report. Bits to
  encode are separate (see cost). [PROVED by definition]

## Open obligations

- O0: formalize finite-alphabet sufficiency and the cardinality threshold on words over `A`. The existing Lean `injective_of_at_most_one_unprobed` quantifies over **all** `Nat` with a finite list `P`; its hypothesis is impossible in that ambient type. It does not establish nonvacuous sufficiency for a finite alphabet. The mathematical proof in row 11 remains valid.
- O1: formal equivalence of rank encoding (Python) and first-index
  encoding (Lean) fibres. Currently FINITELY CHECKED only.
- O2: last-occurrence label presentation in Lean. Mathematically proved
  above, FINITELY CHECKED; not formalized.
- O3: any bit-length or computation-cost lower bound. Not claimed.
- O4: adaptive-probing minimum (any cost model). Not claimed.
- O5: canonical decoder/append extension beyond `Im(M_P)`. Shown
  non-canonical (10); any extension must price its choice/section term.
