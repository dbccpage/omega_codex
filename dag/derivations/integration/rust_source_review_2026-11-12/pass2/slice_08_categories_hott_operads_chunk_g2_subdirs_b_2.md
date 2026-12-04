# Slice 08_categories_hott_operads, pass 2, part chunk_g2_subdirs_b_2

- Sources: A = anomalon/omega_engine/crates_rs/omega_category_theory/src at revision cdbd787a9f; T = theory_of_finite_quantum_mechanics/code/rust/src/category_theory at revision e45ed2e13. The anomalon checkout is at e43e942342; `git diff cdbd787a9f HEAD` on the crate is empty and it has no local changes. The TFQM checkout is at e45ed2e13 with no local changes.
- Files in the list: 64 (32 A, 32 T; 8,415 lines). Directories: `limits_colimits/` from `equalizer.rs` to `terminal_object.rs`, all of `monad/`, all of `monoidal/`.
- Skipped as already reviewed in pass 1: 2 (T `limits_colimits/pullback.rs` and T `monoidal/monoidal_category.rs`, which have their own row there). The A files of the same names are reviewed here.
- Read in full: 62 of 62, with these mechanical steps stated plainly:
  - The 10 T files in `limits_colimits/` were read line by line. For the 20 T files in `monad/` and `monoidal/`, three line shapes inside constructors were filtered from the display after the pattern was fixed: `x: impl Into<String>,`, `x: x.into(),` and `x: String::new(),`. A script checked that no line of the form `a: b.into(),` in any file of this part has a ≠ b (none does). Everything else in those files was read.
  - Every A file is the T shell with additions. Each was diffed against its T file (`diff -w`) and every differing line was read. The change of `ArithmosError::InvalidShape(..)` to `String` errors was filtered by pattern.
  - The generated `BoundaryRecord<8 hex>` block (read in full in part b_1) appears in four A files here: `limits_colimits/initial_object.rs`, `monad/algebra_for_monad.rs`, `monoidal/cartesian_closed.rs`, `monoidal/traced_monoidal.rs`. In each it was matched by script as the same lines with a different hex id (87 lines each).
- Not read: none.
- Nothing was built or run in the legacy repos.

## What repeats across the part

1. Every T file is a record of string labels (one has a `bool`, one an enum tag) with a `validate_shell` that checks the required strings are non-empty. The T headers say "shell ... Not PROVED / GlobalGreen"; the monad files add "law discharge is external". No limit, monad law, or coherence condition is constructed or checked in any T file of this part.
2. Every A file is the same shell plus an appended block. In most the block is arithmetic on numbers the caller passes in. Five hold a small real finite computation (REFERENCE below). Eight have a "law" check that cannot fail, a literal, or a doc line that is wrong (SUSPECT below).
3. 18 of the 32 A files carry an unused unit struct `BoundaryError_<8 hex>`. Four carry the dead `BoundaryRecord<hex>::try_admit` block.
4. All 32 A files carry the comment "Mutation Accounting: killed=6, survived=0, ...", with the same numbers and no run behind it.
5. No `f64` or `f32` appears in any file of this part.
6. No file matches a DAG node, a Lean module, or a module under code/python. One block is close to the theory's cochain material; see `monoidal/cohomology_in_monoidal.rs`.

Row format: | Path | What it computes | Exact or float | Omega Codex match | Verdict | Notes |

## T: category_theory/limits_colimits, equalizer.rs to terminal_object.rs (e45ed2e13)

| Path | What it computes (one plain line) | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| equalizer.rs; initial_object.rs; kernel_pair.rs; pushout.rs; terminal_object.rs (5 files) | Records of 3 to 9 string labels; `validate_shell` checks they are non-empty | n/a | none | SKIP (string-shape records) | No equation f∘e = g∘e, no uniqueness of arrows, no universal property. Tests: one accept, two rejects each. |
| kan_extension.rs; pointwise_kan_extension.rs | Label record with a Lan/Ran tag; non-empty checks | n/a | none | SKIP (string-shape records) | Tests also pin that the default tag is Lan. No extension is built. |
| limit.rs | Label, diagram label and a `Cone`; validates both | n/a | none | SKIP (string-shape record) | Mirror of colimit.rs. |
| product.rs | Label, object label, factor and projection label lists; non-empty checks and equal lengths when projections are given | n/a | none | SKIP (string-shape record) | Mirror of coproduct.rs. |
| mod.rs | Module list and re-exports | n/a | none | SKIP (plumbing) | 44 lines. |
| pullback.rs | (skipped: reviewed in pass 1) | | | | |

## A: omega_category_theory/src/limits_colimits, equalizer.rs to terminal_object.rs (cdbd787a9f)

| Path | What it computes (one plain line) | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| equalizer.rs | `EqualizerDimensionWitness::certify`: three caller numbers, all nonzero, first ≤ second; stores the literal 2 as `parallel_arrows` | exact (u64) | none | SKIP | An inequality between inputs. Refuses a zero-size equalizer, which is a valid one. Test line 142 pins the inequality and the literal 2. |
| initial_object.rs | `InitialArrowFamily::try_new(targets, arrows)`: the two caller numbers are equal | exact (u64) | none | SKIP | Line 176. Compares inputs. Also holds the dead `BoundaryRecord` block. |
| kan_extension.rs | `PointwiseKan::try_on` (line 173): sums a caller list for Lan, multiplies it for Ran, compares with a claimed value | exact (u64) | none | SKIP | Sum and product are the left and right extension values only along a map of discrete categories into sets; nothing says so. Tests pin the sum, the product and the empty product 1. |
| kernel_pair.rs | `KernelPairCount::count` (line 173): for a self-map of ≤ 16 points, counts ordered pairs with equal image two ways (sum of squared fibre sizes, and a direct double loop) and requires agreement | exact (u128) | none | REFERENCE | A real count, with a real cross-check between two independent computations (line 180). This is the size of the kernel pair in finite sets. Test line 206: fibres of sizes 2 and 1 give 5. Uses the `loop { assert!(false) }` helper in place of `unwrap`. |
| limit.rs | `FiniteProductCardinality::try_new`: checked product of two u64 | exact | none | SKIP | Line 118: after `checked_mul` succeeded, `product / right != left` cannot be true; `Identity` is unreachable. |
| mod.rs | Module list, plus `PullbackCount::try_count` (line 73): number of pairs (a, b) with f(a) = g(b), for two arrays of codomain values | exact (u32) | none | REFERENCE | A real count of the pullback of two maps of finite sets. Line 86: `pairs > bound` cannot be true (the loop adds at most one per pair). One test: 3 pairs. |
| pointwise_kan_extension.rs | `PointwiseCensus::admit`: two caller numbers are equal | exact (u32) | none | SKIP | Doc line 94 says "one (co)limit is computed per object"; nothing is computed. Error name `NotPointwise` is for an inequality of two inputs. |
| product.rs | `ProductCardinalities::try_new`: checked product; `projection_count` returns the literal 2 | exact (u64) | none | SKIP | Same content as the block in limit.rs. |
| pullback.rs | `PullbackPairWitness::try_new` (line 173): checks two lists of (domain, value) pairs are functions, then counts pairs with equal value | exact (u32) | none | REFERENCE | Same count as `PullbackCount` in mod.rs, with a real single-valuedness check first. Line 161 refuses an empty leg, though the pullback over an empty set is valid (and empty). Tests at lines 202-212 are real. |
| pushout.rs | `MonicPushoutWitness::try_cards`: requires a claimed size to equal a + b − c, with c ≤ a and c ≤ b | exact (u64) | none | SKIP | The formula is right for a pushout of finite sets along two injections. It is a formula on numbers; injectivity is assumed. No test calls it. |
| terminal_object.rs | `TerminalArrowWitness::certify(n)`: returns n as the arrow count | exact (u64) | none | SKIP | Copies its input. Test line 112 asserts the copy. |

## T: category_theory/monad (e45ed2e13)

| Path | What it computes (one plain line) | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| algebra_for_monad.rs; coalgebra_for_comonad.rs; comonad.rs; distributive_law.rs; eilenberg_moore.rs; kleisli_category.rs; monad.rs; monad_transformer.rs (8 files) | Records of 2 to 5 string labels; `validate_shell` checks the required ones are non-empty | n/a | none | SKIP (string-shape records) | Headers: "label refs only; law discharge is external". No unit, associativity or algebra law is checked. `kleisli_category.rs` line 6 points to crate-root `kleisli_category` / `legacy_monad` for finite builds (not in this part). Tests: accept and reject only. |
| mod.rs | Module list and re-exports | n/a | none | SKIP (plumbing) | 25 lines. |

## A: omega_category_theory/src/monad (cdbd787a9f)

| Path | What it computes (one plain line) | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| algebra_for_monad.rs | `AlgebraCard::try_new(carrier, free, image)`: carrier ≤ free and image ≤ carrier | exact (u64) | none | SKIP | Line 184. Two inequalities on inputs. The unit law of an algebra forces the structure map to be onto, so image = carrier; the block accepts image < carrier. Also holds the dead `BoundaryRecord` block. |
| coalgebra_for_comonad.rs | `CoalgebraLaws::try_on` (line 162): four index arrays on 0..n; checks counit[structure[i]] = i, and that two more arrays agree at structure[i] | exact (u16) | none | SUSPECT (minor) | The first check is real (the counit array undoes the structure array). The second is named coassociativity (line 113, 155-157) but only compares two caller arrays, `comultiply` and `extended`, at one index; neither is derived from the structure map. Passing the same array twice passes for any input, as the test at line 195 does. |
| comonad.rs | `ProductComonadLaw::certify(carrier, context)`: for each (element, mark), packs to an integer, packs again, unpacks by divide and remainder, compares | exact (usize) | none | SUSPECT (minor) | Doc line 109: "both counit triangles are the identity on every element". Lines 134-157 only undo `x*c + m` by `/ c` and `% c` with m < c; that always returns x and m. `ComonadLawError::Law` (lines 146, 155) is unreachable for in-range inputs. The test (line 191) passes for every carrier and context in 1..=8. |
| distributive_law.rs | `FiniteDistributiveCardinality::try_new(a, b, c)`: a·b + a·c, compared with a·(b + c) | exact (u64) | none | SUSPECT (minor) | Line 124: integer multiplication distributes, so `Identity` is unreachable. The file's topic is a distributive law between two monads; the block is the distributive law of arithmetic. The link is the word only. |
| eilenberg_moore.rs | `FiniteMonoid::try_new(order, table)` (line 150): a multiplication table of order ≤ 8 is closed, has 0 as two-sided unit, and is associative on all triples | exact (u32) | none | REFERENCE | A real, exhaustive law check on a supplied table. It has nothing to do with the Eilenberg–Moore category; it would serve as a monoid-table validator. Tests real: Z/2 passes, a table with no unit at 0 fails. |
| kleisli_category.rs | `KleisliHomWitness::admit`: two caller numbers are equal | exact (u32) | none | SKIP | Doc line 58: "Kleisli hom-sets are base hom-sets into T(B): the two counts agree". True by definition; the code compares two inputs. |
| mod.rs | Module list, plus `MonadKleisliCensus::certify`: refuses when the monad's unit label equals its multiplication label; requires an object count ≤ a caller Hom count | exact (u32) | none | SUSPECT (minor) | Line 58 says identities "inject into the Kleisli homs when η and μ differ". Line 69 tests that by comparing two label strings. Equality of two names says nothing about a monad. The rest is `KleisliHomWitness::admit` plus one inequality. The test (line 117) pins exactly these comparisons. |
| monad.rs | `CyclicWriterWitness::try_new(n)`: for n ≤ 12, checks x + 0 = x and (x + y) + z = x + (y + z) mod n on all triples | exact (u32) | none | SUSPECT (minor) | Doc line 135: "The writer monad of the cyclic monoid Z/nZ, checked on every triple". Addition mod n is associative, so lines 150 and 166 are unreachable; the function returns Ok for every n in 1..=12 and takes no table. No monad (unit, multiplication, their laws) is represented. |
| monad_transformer.rs | `StateCardinalityWitness::try_new`: checked product of two nonzero u64 | exact | none | SUSPECT (minor) | Doc line 92: "StateT cardinality \|A\| * \|S\|". That is the size of A × S, not of any StateT value space (functions S → M(A × S)). The doc is wrong; the code is a product. No test calls it. |

## T: category_theory/monoidal (e45ed2e13)

| Path | What it computes (one plain line) | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| braided_monoidal.rs; cartesian_closed.rs; closed_monoidal.rs; cohomology_in_monoidal.rs; compact_closed.rs; monoidal_functor.rs; rigid_category.rs; symmetric_monoidal.rs; symmetric_monoidal_functor.rs; traced_monoidal.rs (10 files) | Records of 2 to 7 string labels; `validate_shell` checks the required ones are non-empty | n/a | none | SKIP (string-shape records) | No hexagon, snake, trace or closure condition is checked. `symmetric_monoidal.rs` and `monoidal_functor.rs` hold a `bool` "claimed" flag, documented as "not certified". `cohomology_in_monoidal.rs` line 7: "Diagnostic inventory only". `rigid_category.rs` and `closed_monoidal.rs` leave the unit/counit and evaluation labels optional. Tests: one accept, one reject each. |
| mod.rs | Module list and re-exports | n/a | none | SKIP (plumbing) | 29 lines. |
| monoidal_category.rs | (skipped: reviewed in pass 1) | | | | |

## A: omega_category_theory/src/monoidal (cdbd787a9f)

| Path | What it computes (one plain line) | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| braided_monoidal.rs | `BraidPresentationWitness::certify(n)`: returns n − 1, the literal 3 and the literal 6 | exact (u64) | none | SUSPECT (minor) | Lines 87-88: `relation_length = 3` and `both_sides = 3 * 2` are constants. The test (line 114) asserts `both_sides == 6`, a literal checked against itself. Only n − 1 depends on the input. No braid relation is formed or checked. |
| cartesian_closed.rs | `ExponentialCard::try_new(base, exponent)`: base^exponent for exponent ≤ 16 by repeated checked multiplication | exact (u64) | none | SKIP | Line 195 refuses 0^0; as a count of functions from the empty set to itself the value is 1. The doc states the refusal. Tests: 2³ = 8, and the refusal. Also holds the dead `BoundaryRecord` block. |
| closed_monoidal.rs | `InternalHomDimension::try_on`: two caller lists are equal entry by entry; returns the sum | exact (u64) | none | SKIP | Named for the tensor-hom adjunction; it compares two input lists. After the entrywise check the two totals are equal, so `TotalMismatch` is unreachable. |
| cohomology_in_monoidal.rs | `GroupCocycle::certify(n, mu)` (line 152): for n ≤ 6 and an n × n integer table mu, checks mu(y,z) − mu(x+y,z) + mu(x,y+z) − mu(x,y) ≡ 0 mod n on all triples | exact (i32) | none exact. Nearest: DER-206 (fm/lean/Math/WitnessedDifference/Z2Associator.lean: the degree-3 analogue on Z/2), DER-178 (cocycles preserved by maps commuting with coboundaries) | REFERENCE | The one block in this part that is cochain algebra of the kind the theory uses: the 2-cocycle condition on Z/n with coefficients Z/n, trivial action, checked exhaustively. On reading, the formula at lines 131-139 (value built at line 135) is the standard coboundary. Doc line 96 says "normalized"; normalisation (mu(0,y) = mu(x,0) = 0) is not checked, and a constant table passes. It does not test whether a cocycle is a coboundary, so it gives no class. Test line 198: zero table passes; a point mass at (0,0) fails at (0,0,1) with value 1 (checked by hand: 0 − 0 + 0 − 1 ≡ 1 mod 2). No DAG node states this degree-2 condition, so it is not FILLS-GAP. |
| compact_closed.rs | `SnakeDualDimension::try_new(d, d*, c)`: d = d* and c = d² | exact (u64) | none | SKIP | Named for the snake identity; it compares three numbers. Error enum is also called `SnakeError`. |
| mod.rs | Module list, plus `TensorDim::try_associate(a, b, c)`: (a·b)·c and a·(b·c), compared | exact (u32) | none | SUSPECT (minor) | Line 65: integer multiplication is associative, so `NotAssociative` is unreachable. A side effect: when a·b overflows but the true product is 0 (c = 0), it returns `Overflow`. One test: 3·5·7 = 105. |
| monoidal_category.rs | `MonoidalCoherenceCensus::admit(n)`: n³ and 2n | exact (u32) | none | SKIP | Doc line 88 calls these the numbers of associator and unitor components on n objects. Counting only; no pentagon or triangle. Test: 2³ = 8. |
| monoidal_functor.rs | `StrictTensorDimension::try_new`: checked product of two u64 | exact | none | SKIP | Third copy of the same product block in this part. |
| rigid_category.rs | `SnakeIdentityWitness::try_new(rank, counit)` (line 157): contracts each row of a rank × rank integer matrix against a unit vector and compares with the Kronecker delta | exact (i64) | none | SKIP | Doc line 125: "Snake identity for the standard right dual". With the coevaluation fixed to the identity (line 141), the check reduces to "the supplied matrix is the identity matrix". It is a real comparison, but of an input against a constant. Tests: identity passes, one off-diagonal 1 fails. |
| symmetric_monoidal.rs | `BraidingDimensionWitness::try_new`: two claimed numbers both equal dim_x · dim_y | exact (u64) | none | SKIP | Compares inputs with a product. No test calls it. |
| symmetric_monoidal_functor.rs | `SymmetryOrderWitness::certify(k)`: k is even and nonzero; returns k / 2 | exact (u64) | none | SKIP | A parity test presented as a witness of symmetry. Line 99: `checked_div(2)` cannot fail. |
| traced_monoidal.rs | `TraceCard::try_new(a, b, u)`: a·u and b·u, u nonzero | exact (u64) | none | SKIP | Two products. No trace is taken. Also holds the dead `BoundaryRecord` block. |

## Counts for this part

62 files reviewed: SKIP 49, REFERENCE 5, SUSPECT 8 (all minor), PORT-NOW 0, FILLS-GAP 0.

## Top findings

- Nothing here is PORT-NOW or FILLS-GAP. No file matches a DAG node, a Lean module or a code/python module.
- Closest to the theory: A `monoidal/cohomology_in_monoidal.rs` `GroupCocycle::certify`, an exhaustive 2-cocycle check on Z/n (n ≤ 6). Sound on reading; "normalized" in its doc is not checked. REFERENCE, next to DER-206 and DER-178.
- Real finite-set counts, REFERENCE: A `limits_colimits/kernel_pair.rs` (pairs with equal image, counted two ways), A `limits_colimits/mod.rs` and `pullback.rs` (pullback size), A `monad/eilenberg_moore.rs` (monoid table laws, order ≤ 8).
- SUSPECT, "law" checks that cannot fail: A `monad/comonad.rs` lines 134-157 (divide and remainder undoing a pack), A `monad/monad.rs` line 150 (associativity of addition mod n, named a writer monad), A `monad/distributive_law.rs` line 124, A `monoidal/mod.rs` line 65.
- SUSPECT, a condition that is not one: A `monad/mod.rs` line 69 tests "η and μ differ" by comparing two label strings.
- SUSPECT, named for a law it does not check: A `monad/coalgebra_for_comonad.rs` line 155-157 ("coassociativity" is equality of two caller arrays).
- SUSPECT, literal asserted against itself: A `monoidal/braided_monoidal.rs` lines 87-88 and test line 114.
- SUSPECT, wrong doc: A `monad/monad_transformer.rs` line 92 ("StateT cardinality |A| * |S|").
