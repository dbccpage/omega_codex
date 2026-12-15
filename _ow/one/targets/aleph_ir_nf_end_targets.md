# Three end targets below Lean

**Recommendation.** Take the finite contextual normal form as the first endpoint. Use a scoped constraint diagram as its input IR. When the demand asks what can actually be built, use a second endpoint for constructive capability. The two endpoints answer different questions about the same presentation. Neither requires a global catalogue of cases, tests, or mathematics.

Here “below Lean” has a testable meaning. Two independently written presentations, one of which may be a Lean declaration, lower to the same result when they agree under a stated mathematical contract. The result can be evaluated and compared without Lean syntax, elaborator, or proof term. For each supported Lean source, a separate adequacy argument must connect the source to the lowered semantics. A finite test suite alone cannot establish that connection.

## 1. Input IR — a finite diagram with an exposed boundary

Record the local alphabet, atom tables, argument occurrences and their wiring, the exposed ports, and which private ports are hidden. A diagram denotes a boundary profile. For a boundary assignment j, its entry is the number of private assignments extending j. Existence uses the positivity of that entry. Evaluating the diagram forgets names of private ports, syntactic nesting of conjunction, and the choice between a primitive atom and any expansion with exactly the same fibers. The diagram itself is an IR. Its ordered boundary table is an extensional normal form for exact fiber counts at that boundary.

**Worked lowering.** Write T(x,y,z) for even ternary parity. Lower four-bit even parity either as one table or as T(a,b,t) and T(c,d,t) with t hidden. Both give the same sixteen-entry profile, with eight ones. Splitting t into independent private ports gives sixteen ones. Joining those ports by disequality instead of equality gives eight ones on the odd assignments. The single input 0001 returns 0, 1, and 1 respectively for the shared, independent, and flipped constructions. The input 0000 separates the latter two.

**What makes replacement valid.** At a shared boundary, conjunction multiplies entries when the two private scopes are disjoint. Hiding a boundary port sums over its possible values. The empty boundary therefore returns the total count. If a context can reopen a private port h, equality and disequality between x and h both lower to (1,1) on x, yet pinning h=0 distinguishes them. Exposing h changes the contract. An unconnected private bit supplies the complementary falsifier for erasing multiplicity: it doubles every entry while preserving feasibility.

**A second mathematical family.** For a network of constraints xᵤ XOR xᵥ = sᵤᵥ, an inconsistent cycle gives the zero table. Otherwise, each connected component meeting the boundary imposes its relative path parities there. Each component disjoint from the boundary contributes a factor of two. The component description and direct assignment enumeration reconstruct the same profile. This permits a compact implementation without making a dense table compulsory. Explicit tabulation costs exponentially many entries in the number of Boolean ports.

## 2. First NF — what the admitted observations can distinguish

Fix a finite ordered set X of local boundary assignments and an explicitly supplied finite family A of test weights in ℕ₀ˣ. A profile f answers a numerical test w by f·w and an existence test by [f·w > 0]. A new test is recoverable precisely when it is constant on every fiber of the recorded answer map. This is Aleph's realized-fiber question with two effective answers.

| Contract | Canonical form of the test family | Canonical data for an input f |
| --- | --- | --- |
| Exact counts | Nonzero rows of rational RREF(A), with fixed column order | Dot products of f with those rows |
| Existence | Union closure of generator supports, including the empty union, encoded as ordered bitmasks | Which sets in that family meet supp(f) |

**PROVED for arbitrary nonnegative integer input profiles on finite X.** A count test r is recoverable iff r belongs to the rational span. Outside that span, clear denominators in a separating vector and split it into positive and negative parts. These are two actual nonnegative inputs with identical recorded answers and different r answers. An existence test is recoverable iff its support R is a union of generator supports. Otherwise choose x in R uncovered by generator supports contained in R. The complement of R and that complement with x adjoined give the collision. Both arguments give checkable counterexamples.

**Smallest useful pilot.** Take one visible bit a and binary OR O(a,h) on a fresh hidden bit. Distinct arguments are required within each atom. The empty diagram and O(a,h) have weights (1,1) and (1,2). If their counts are s and t, then f(0)=2s−t and f(1)=t−s. Yet every allowed unary-boundary diagram extends at both values of a by assigning every hidden bit 1. Its existence readout distinguishes only the zero profile from nonzero profiles. One syntax, two exact NFs, and no need for a singleton pin.

**Where this stops.** If legal observations include continuations, include their induced tests before taking the quotient, or prove the quotient stable under each generator. In Round 1, a and b have the same present report and different next reports. Likewise, fixing a row order is a serialization convention on a supplied boundary, not a derivation of an absolute ordering. If A is supplied implicitly by a grammar, completeness requires a basis or closure theorem for that grammar. Enumerating observed tests only certifies that finite family.

## 3. Second NF — which tests the admitted operations can construct

Fix the explicit constructor language 0, 1, addition, and coordinatewise multiplication. Let S(A) be the subsemiring of ℕ₀ˣ generated by A and the constants. This language fits Round 6. Applying it to a diagram language requires a realization of each operation, including tagged alternatives for addition if used.

| Raw tests | Count decoder for r=010 | Existence decoder | Exact construction |
| --- | --- | --- | --- |
| W = {100,110,101} | Second count minus first | Impossible | Impossible because the first entry dominates the other two |
| U = {100,010,001} | Second count | Second bit | Generator |
| V = {200,020,002} | Half the second count | Second bit | Impossible because all generated entries have common parity |

U and V have identical count and existence kernels even after closure, yet V cannot construct 010. Conversely, adjoining 100 to {110,101} leaves the generated semiring unchanged because 100 is their product. It changes both raw observational kernels: inputs 011 and 100 previously gave count answers (1,1) and existence answers (true,true). The new test distinguishes them. A constructor acts on tests **before** evaluation. Multiplying two scalar answers **after** evaluation generally gives a different result. A specification such as FactorsIn must say which kind of operation it admits.

**An exact decision procedure follows from the files' setup.** For a proposed target r, retain in coordinate i the values 0 through rᵢ and one overflow value rᵢ+1. Apply addition and multiplication with saturation at that overflow value. Coordinatewise truncation is a homomorphism for both operations on natural numbers, including multiplication by zero. Close the images of the generators and constants in this finite product. Then

> r belongs to S(A) iff the finite closure contains r.

Every finite-closure element has a generating expression. If it evaluates to r in the finite product, no coordinate is overflow, so that expression evaluates to r exactly over ℕ₀. The converse follows by evaluating a generating expression through the homomorphism. A positive receipt is an expression. A negative receipt is a finite set containing the generators' images and constants, closed under both operations, and missing r. The state bound is ∏ᵢ(rᵢ+2). This is exact decidability for the chosen operations, with potentially large cost.

**Consequence for NF equality.** For two finite generator lists on the same boundary, S(A)=S(C) iff each generator of A passes membership in S(C) and conversely. Thus capability equality is decidable without enumerating either infinite semiring. If canonical bytes are required, order valid finite generator encodings by length and then lexicographically, and take the first equivalent encoding. This terminates because the given list is a candidate. Mutual membership is the practical endpoint to try first. The canonical search proves existence. Its cost can far exceed a direct equality check.

Merely discarding out-of-bound intermediate entries would be unsound in general. For instance, (3,1,0) times (0,1,1) yields (0,1,0). An overflow marker preserves the future multiplication by zero. Reopening subtraction or division as *constructors* would require a new correctness argument.

## What each attachment contributes

| Attachment | Result retained and limit that matters |
| --- | --- |
| Grok assignment | Demands a second reconstruction beyond a report collision and charges complexity to decoder and interpreter. It supplies the research question. It does not establish an ultimate NF. |
| Round 1 | Present equality can fail under continuation. The X,Z matrices are conjugate after inverting 2 and fail integral conjugacy. A rational observation NF may be correct for counts while losing an integral obstruction entirely. |
| Round 2 | Character separation works for abelian quotients given a sufficiently expressive target such as ℚ/ℤ. In ℤ/p², every map to a prime field misses the nonzero class p. Four-term parity also survives perfect pairwise agreement. A low-arity rank profile loses labelled relations. |
| Round 3 | Four-bit parity has a unique-extension ternary presentation. Equality of projections transports fixed-boundary predicates even without uniqueness. The exponential alphabet lower bound applies to a single-auxiliary binary star. It is not a bound for all networks. |
| Round 4 | The private-fiber product proves the substitution law. A free hidden bit separates support from counts; reopening a hidden bit defeats even exact boundary counts. The I/I/I and I/I/X triangles have respectively two and zero solutions. |
| Round 5 | Equality/disequality contexts recover complement-pair sums. Homogeneous ternary parity contexts recover every numerical coordinate while all supports containing zero agree existentially. Adding disequality recovers full support. A distinct-argument, exact unary zero pin uses three private bits and four clauses; three clauses can suffice for support alone. |
| Round 6 | The W/U/V separation forces distinct contracts for decoding and construction. The relevant kernel is equality of whole answer tuples on pairs of inputs. Looking only at inputs with zero answers gives a wrong Boolean verdict for W. The final ANA heading is empty. |
| Gemini transcript | Supplies the missing Round 6 adjudication, the non-affine OR example, and an exact three-clause equality gadget. Its implication example projects to boundary reachability. The later audit repairs an inclusion reversal in the OR zero-set criterion. Its raw-versus-generated distinction is sound; its suggestion about decoder algebras needs the before/after-evaluation distinction above. The Symbol Game examples also distinguish changing the demand to a principal value from evaluating the original integral. |
| Python checker | Uses exact rational elimination and exhausts all 128 families of nonzero binary tests on three points. Its numerical test inputs are bounded to 27 vectors; its semiring loop tests one finite box on three specified families. |
| JSON receipt | Reproduced every field. There were 16,384 ordered family comparisons per mode, 61 Boolean partitions, 18 numerical partitions, 16 gadget clause sets, and semiring box sizes W/U/V = 55/125/35. The general results rely on the proofs. |

**Additional checks in this review.** Compared the overflow decision procedure with the three closed-form semiring descriptions at every target in {0,…,4}³, for 375 agreements. Enumerated the three parity wirings (16/8/8), and all assignments for Gemini's equality gadget T(a,b,u) ∧ T(a,u,v) ∧ T(b,u,v). Its only solutions in order (a,b,u,v) are 0000 and 1101. The attached checker was replayed with only its output destination redirected. No Lean compilation was performed.

## Fit to the current repository

Aleph IR already preserves elaborated declarations, detects candidate laws, and distinguishes candidate matches from verified claims. Use that system for source bindings. The mathematics above can give specific claims for it to check. The Obstruction module already names the realized-fiber decoder equivalence. CriterionRetention already separates recovering a value from commuting with future dynamics. The last-literal lane offers a useful held-out test beyond Boolean constraints: equality of positions can survive forgetting a dictionary; recovery of the original ordered literals cannot. For example [7,7] and [9,9] have the same one-class partition and different decoded literal columns. The existing FSP boundary-quotient repair contract provides a further scope check: a repair of one additive query carries a declared boundary and policy, and that contract is explicitly marked draft.

[Typed IR and replay](https://github.com/dbccpage/omega_codex/blob/main/fm/aleph_ir/README.md) · [Obstruction](https://github.com/dbccpage/omega_codex/blob/main/fm/lean/Aleph/0.0.0.0.3.Obstruction.lean) · [Criterion retention](https://github.com/dbccpage/omega_codex/blob/main/fm/lean/Aleph/0.0.0.0.7.CriterionRetention.lean) · [Last-literal audit](https://github.com/dbccpage/omega_codex/blob/main/fm/aleph_ir/llr/README.md) · [Boundary-quotient contract](https://github.com/dbccpage/omega_codex/blob/main/omega_engine_normal_forms/nf.change.bqnf_fsp.md)

**Stopping point.** One independent lowering, one canonical comparison, and one smallest rejected erasure for each protected demand would demonstrate a semantic level below Lean for these fragments. The open obligation is source-to-IR adequacy on a real declaration. The files establish no requirement for a universal carrier, no proof of One, and no general extraction theorem for the rest of Lean.
