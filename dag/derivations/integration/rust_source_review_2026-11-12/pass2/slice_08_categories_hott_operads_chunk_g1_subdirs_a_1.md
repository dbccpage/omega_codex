# Slice 08_categories_hott_operads, part chunk_g1_subdirs_a_1 (second pass)

- Sources (read-only; nothing built or run): A = `anomalon/omega_engine/crates_rs/omega_category_theory/src` at revision cdbd787a9f; T = `theory_of_finite_quantum_mechanics/code/rust/src/category_theory` at revision e45ed2e13.
- Files in the part list: 44 (22 A, 22 T; 6,403 lines). Directories: `abelian/`, `adjunction/`, and the first six files of `category/`.
- Skipped as already reviewed in `slice_08_categories_hott_operads.md`: 4 (`abelian/chain_complex_category.rs` A and T, `adjunction/galois_connection.rs` A and T).
- Read in this pass: 40 files.
  - 20 T files read in full (blank lines and lines holding only closing brackets were not printed).
  - 20 A files read by difference against the T file of the same name, because every A file here is the T file plus an appended block. Every A line that is not in T was read, apart from attribute lines (`#[derive]`, `#[allow]`, `#[test]`), the `// Origin / Claim / AuthorityEffect / Scope Fence` comment lines, and the two-line `Display` impls that print `{:?}`. The lines shared with T were read in T.
- Rows below: 37 (one row covers four T files). Verdicts by row: PORT-NOW 0, FILLS-GAP 0, REFERENCE 7, SKIP 26, SUSPECT 4.

## Not read

None.

## What these files are

Every T file is a "shell": a struct of string labels and flags with a `validate_shell` that checks the strings are non-empty. The T headers say so ("AuthorityEffect: None. Not PROVED", "Shape validation only"). None computes anything about the concept in its name. No floats in any file of this part (checked by search for `f64` and `f32`).

Every A file is the same shell with `Result<(), String>` in place of T's `ArithmosError`, plus one appended "witness". Most witnesses take counts from the caller and compare them. A few do a small real check on finite tables. Those few are the REFERENCE rows below.

All 20 A files carry the comment "Mutation Accounting: killed=6, survived=0, ..." with no mutation run in the file. Eleven A files also declare an unused `BoundaryError_<hex>` unit struct and `BoundaryResult_<hex>` alias near the top. `adjunction/coreflective_subcategory.rs` carries the full generated `BoundaryRecord0f2bb15b` block (lines 99-183) and its test `l4_boundary_tests_0f2bb15b` (lines 252-275), which tests only that block. Ignore all of these.

Nothing in this part matches a DAG node, a Lean module or a Python module in omega_codex. The nearest by topic are named in the rows.

## abelian/

| Path | What it computes (one plain line) | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| T:abelian/abelian_category.rs | A label and three flags (additive, kernels, cokernels); `checklist_complete` is their conjunction | n/a | none | SKIP (string-shape record) | Header says it does not check that monos are kernels. Tests check the flags it was given. |
| A:abelian/abelian_category.rs | Same shell plus `RankNullity::try_on`: checks rank + kernel = source and rank + cokernel = target on five caller-supplied numbers | exact (u64, checked add) | none | SKIP (arithmetic on supplied counts) | Lines 148-169. No matrix; the rank is not computed. Tests: (5,7,3,2,4) accepted, (5,7,3,1,4) refused. |
| T:abelian/additivity.rs | A label and two flags (biproducts, zero object) | n/a | none | SKIP (string-shape record) | |
| A:abelian/additivity.rs | Same shell plus `IntegerBiproduct`: for ranks 1..=8 builds the block inclusions and projections of Z^a ⊕ Z^b as index maps and checks p_i i_j = δ_ij | exact (usize) | none | REFERENCE | Lines 114-186. `certify` (155) checks tables it has just built, so it can only succeed; `identities` (168) is the real check on supplied tables. It does not check i_1 p_1 + i_2 p_2 = id. The doc says "the four projection-inclusion identities"; the cross terms are checked only as "hits nothing". |
| T:abelian/derived_category.rs | Two labels (category, base abelian category) | n/a | none | SKIP (string-shape record) | |
| A:abelian/derived_category.rs | Same shell plus `ShiftEuler`: alternating sum of up to 32 supplied ranks, its negation, and the negation again | exact (i64, checked) | none | SUSPECT (minor) | Line 135 `if twice != euler` compares x with −(−x); it cannot fail once line 134 succeeded. The doc line 127 "chi(C[1]) = −chi(C)" is stated, not computed from a shifted complex. Nothing here is a derived category. |
| T:abelian/exact_category.rs | A label and an optional positive bound | n/a | none | SKIP (string-shape record) | |
| A:abelian/exact_category.rs | Same shell plus `ShortExactWitness::admit`: checks objects = maps + 1 and objects = 3 on two supplied counts | exact (u32) | none | SKIP (arithmetic on supplied counts) | Lines 83-114. Called "short exact"; exactness is not examined. |
| T:abelian/homological_algebra.rs | Two labels | n/a | none | SKIP (string-shape record) | Header points to `omega_homology` for real homology. |
| A:abelian/homological_algebra.rs | Same shell plus `ShortExactRanks::try_new`: checks left + right = middle on three supplied numbers | exact (u64) | none (DER-51 / TFQ-0546 state a real exact sequence; this does not compute it) | SKIP (arithmetic on supplied counts) | Lines 109-116. |
| T:abelian/mod.rs | Module list and re-exports | n/a | none | SKIP (plumbing) | |
| A:abelian/mod.rs | Module list plus `ShortExactRankWitness::try_new(a, c)`: sets b = a + c and loops over all (domain, cokernel) pairs | exact (u32) | none | SUSPECT | Lines 50-78. Both loops test `a + k == domain` with domain < a, and `a + k >= a + c` with k < c. Neither can be true, so `ExactRankError::Composition` is unreachable and the witness accepts every non-zero (a, c) that does not overflow. The first loop runs a·c times with u32 inputs, so a large input hangs. The test name says "inclusion then projection is zero"; no map is composed. |

## adjunction/

| Path | What it computes (one plain line) | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| T:adjunction/adjoint_functor_theorem.rs | Labels for a functor, a side, hypotheses, a solution-set tag, a claimed adjoint | n/a | none | SKIP (string-shape record) | Header: "Does not prove existence of adjoints". |
| A:adjunction/adjoint_functor_theorem.rs | Same shell plus `SolutionSetCoverWitness`: checks 1 ≤ solutions ≤ comma objects and covered = comma objects on three supplied counts | exact (u64) | none | SKIP (arithmetic on supplied counts) | Lines 163-193. |
| T:adjunction/adjunction.rs | Labels for L, R, unit, counit, two categories | n/a | none | SKIP (string-shape record) | Header: "not triangle-identity PROVED". |
| A:adjunction/adjunction.rs | Same shell plus `AdjunctionHomWitness::certify`: checks two supplied hom-set sizes are equal and non-zero | exact (u64) | none (DER-118 is an adjunction in Lean; unrelated to this) | SUSPECT | Line 134: `triangle_steps = 2u64.checked_mul(2)`, a constant 4 stored in the witness. The test at line 175 asserts `triangle_steps == 4`. A literal checked against itself; no triangle identity is examined. |
| T:adjunction/coreflective_subcategory.rs | Labels for ambient category, subcategory, inclusion, coreflector | n/a | none | SKIP (string-shape record) | |
| A:adjunction/coreflective_subcategory.rs | Same shell plus `CoreflectorCount::try_new(ambient, sub)`: checks sub ≤ ambient and sets counits = sub | exact (u64) | none | SKIP (arithmetic on supplied counts) | Lines 220-236. Also holds the generated `BoundaryRecord0f2bb15b` block. |
| T:adjunction/counit.rs | Labels and a map object tag → morphism tag | n/a | none | SKIP (string-shape record) | Header: "Not a naturality certificate". |
| A:adjunction/counit.rs | Same shell plus `TriangleIdentity::try_on(unit, counit)`: checks two index maps on 0..n are mutually inverse | exact (u16 indices) | none | SUSPECT (by name) | Lines 164-208. This is "two permutations are inverse", which is an isomorphism of finite sets. The triangle identities (εL ∘ Lη = id, Rε ∘ ηR = id) involve the functors L and R, which do not appear. The check itself is correct for what it does. |
| T:adjunction/hom_set_adjunction.rs | Labels and a list of four-string mate pairs | n/a | none | SKIP (string-shape record) | Header: "not a bijection certificate". |
| A:adjunction/hom_set_adjunction.rs | Same shell plus `certify_mate_bijection`: checks the left tags are distinct and the right tags are distinct | exact (string sets) | none | REFERENCE (weak) | Lines 171-194. Shows the listed pairs are a bijection between the listed tags. It does not know the hom-sets, so it cannot show the bijection is onto them, or natural. Line 190 is unreachable (both sets have one entry per pair). |
| T:adjunction/mod.rs | Module list and re-exports, including the root `legacy_adjunction` types | n/a | none | SKIP (plumbing) | |
| A:adjunction/mod.rs | Module list plus `GaloisWitness::try_new(f, g, m)` on chains of size ≤ 8: both maps monotone and f(a) ≤ b ⇔ a ≤ g(b) for all pairs | exact (u32) | none (DER-118 by topic only) | REFERENCE (duplicate) | Lines 60-111. The same check as `FiniteGalois::certify` in A `galois_connection.rs`, reviewed in the first pass. Line 80 reports an out-of-range image of g as `NotGalois`, not `Image`. Monotonicity is implied by the biconditional, so the first two checks only shape the error. |
| T:adjunction/reflective_subcategory.rs | Labels for ambient category, subcategory, inclusion, reflector | n/a | none | SKIP (string-shape record) | |
| A:adjunction/reflective_subcategory.rs | Same shell plus `ReflectiveCensus::admit`: checks sub ≤ ambient and stores the difference | exact (u32) | none | SKIP (arithmetic on supplied counts) | Lines 124-147. |
| T:adjunction/unit.rs | Labels and a map object tag → morphism tag | n/a | none | SKIP (string-shape record) | |
| A:adjunction/unit.rs | Same shell plus `UnitComponentCount::try_new`: checks objects = components and objects ≠ 0 | exact (u64) | none | SKIP (arithmetic on supplied counts) | Lines 158-167. |

## category/ (first six files)

| Path | What it computes (one plain line) | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| T:category/arrow_category.rs; coslice_category.rs; discrete_fibration.rs; fibered_category.rs | Records of labels and tag lists; `validate_shell` checks non-empty strings | n/a | none | SKIP (string-shape records; 4 files) | No commuting squares, triangles or lifts are checked. `fibered_category` stores a `cloven` flag. |
| T:category/category.rs | `MorphismTriple` (source, target, name) and `FiniteCategoryShell` (objects, morphisms, identity map); `with_objects` generates `id_<o>` | n/a | none (the real finite category in T is the root `finite_category.rs`, not in this part) | SKIP (string-shape record) | Header: composition tables are "not a law certificate". No composition is stored at all. |
| T:category/discrete_category.rs | Objects and morphism triples; `validate_shell` also checks source = target for every morphism | exact | none | SKIP (string-shape record) | The doc (lines 16-17) says the equality "does not prove an identity law". It does not check one morphism per object. |
| A:category/arrow_category.rs | Same shell plus `FunctionSquare::commutes`: on a set of size ≤ 12 checks right∘top = bottom∘left for four index maps | exact (usize) | none | REFERENCE | Lines 117-138. A real pointwise check of one commuting square of endofunctions. |
| A:category/category.rs | Same shell plus `certify_identities`: objects distinct, one identity name per object, that name is in the morphism list as an endomorphism of that object | exact (strings) | none | REFERENCE | Lines 167-229. Checks identity bookkeeping only; no composition, so no unit law. `verify_object_identity_morphism_entry` (223) only forwards to `verify_object_identity_arrow`. |
| A:category/coslice_category.rs | Same shell plus `OutgoingCount::try_new(tip, arrows)`: all arrows leave `tip` and have distinct targets; returns the count | exact (u32) | none | SKIP (count on a supplied list) | Lines 120-135. The doc calls the count "cardinality of the outgoing hom-set"; it is the number of listed arrows. |
| A:category/discrete_category.rs | Same shell plus `DiscreteIdentityWitness::admit`: objects distinct, every morphism an endomorphism of a listed object, exactly one per object | exact (u32) | none | REFERENCE (weak) | Lines 101-159. Stronger than T's shell check (it counts one per object). A test was renamed from T `rejects_non_endomorphism` to `rejects_non_identity`; the T name is the accurate one. |
| A:category/discrete_fibration.rs | Same shell plus `FiberCensus::try_new`: checks supplied fibre sizes sum to a supplied total | exact (u64) | none | SKIP (arithmetic on supplied counts) | Lines 117-130. |
| A:category/fibered_category.rs | Same shell plus `DiscreteCleavageWitness`: for each base arrow u → v and each total object over v, exactly one total arrow into it from an object over u | exact (u32 indices) | none (TFQ-0601 names presheaves and descent; no shared code) | REFERENCE (weak) | Lines 123-191. This is the unique-lift condition of a discrete fibration, on arrows named only by their endpoints, so it fits posets and graphs without parallel arrows. It does not check that total arrows map to base arrows, and it sits in the fibered-category file though it is the discrete case. Line 145 indexes `fibre[source]` after the bounds check at 123-134, so it does not panic. Base arrow endpoints are not range-checked; an unknown base object gives zero lifts and the `Empty` error. |

## Summary for this part

- Nothing to port and no gap filled. The T files are label records. The A additions are small arithmetic or table checks with no tie to the DAG.
- If a finite Galois-connection check, a commuting-square check or a discrete-fibration lift check is ever wanted, the A rows marked REFERENCE show the shape. Each is under 80 lines and would be quicker to rewrite than to port.
- Worst items: `A:abelian/mod.rs` (a check that cannot fail, with an unbounded loop), `A:adjunction/adjunction.rs` line 134 (constant 4 asserted in its own test), `A:adjunction/counit.rs` (inverse permutations named a triangle identity).
