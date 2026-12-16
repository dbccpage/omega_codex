# What fails, and what survives

**Question** · When is an extra operation unavoidable?

**Terms** · Fix the protection, comparison class and allowable extensions first.

**Result** · Failure in a language supplies no extension by itself.

**Evidence** · Explicit witnesses below use [the spine's notation](000_mathematical_spine.md).

**Limit** · No claim of a unique primitive vocabulary.

## Two independent losses

**R01 FALSE** that either comparison determines the other. The basis U=(100,010,001) and its double V separate all numerical profiles and all supports under B. Yet every V-term has uniform coordinate parity, excluding 010. Conversely uniform parity suffices by subtracting a common 1 externally if odd and adding doubled generators. For A={110,101} multiplication gives 100, so adjoining it changes no term closure but separates 100 and 011 on both readouts. S(A) consists exactly of (a,b,c) with a≥max(b,c), using min(b,c) copies of 111, the excess via 110 or 101 and padding via 100. A raw count is a sum of products, so multiplying two answers introduces cross terms.

**R02 FALSE** that support lattice membership alone suffices in Gemini E2 (lines 1848–1860). For A empty, J of size two, r=(1,2), full support belongs by the free unit. No nonzero test can be adjoined without separating zero from some profile. Constant terms cannot realize r. One coordinate cannot fail since all naturals are constants. A nonempty example is A={100}, r=112.

**R03 LEAN-CHECKED** ([repair](012_Construction.lean), corrected criterion). Allow any finite nonnegative integer generator extension preserving B on all profiles. Let H be the union/intersection closure of the original supports including ∅ but **without adjoining J**. Then r becomes constructible iff some integer 0≤c≤min r satisfies supp(r−c·1)∈H (empty coordinates trivial). Lean proves the equivalent offset form c≤r with {i : c<rᵢ} a nonempty finite meet of unions. Each term uses finitely many added generators.

**R04 PROVED.** Under N protection replace the generator pool by all nonnegative integer points of the rational span. Under both protections also require each added support in the original union closure. Necessity is I03 and sufficiency follows because a term uses finitely many generators. This gives a finite decision even for both. For each capped vector from I06 and eligible support, require exact small coordinates, lower bounds at overflow, prescribed zeros and the integer equations cutting out the span. Feasibility is an existential Presburger problem. T01 asks for explicit bounds. For a finite forbidden set F alone, a safe generating extension exists iff S(A∪{r}) avoids F by inclusion. Combining the protections requires the **same** extension.

**R05 FALSE** that carrier size determines available repair. For p=0001,q=0110, three answer pairs suffice on four cases, but no binary report works. Pairing can be available or forbidden on the same data. For p constant on three states and T=(0,2,2), the partition 01|2 refines the observational quotient but fails stability. A restriction to two states cannot witness this intermediate-partition failure. Requiring all binary demands makes compression impossible by D01. Distinguish proved exhaustion, refusal of permission and a search timeout.

## Coefficients matter

**R06 PROVED.** In a complex starting in degree zero, a closed r is repairable by an old primitive iff [r]=0 in H¹. Over a field, outside the image extend an image basis by r to obtain an annihilator evaluating to 1 on r. Over ℤ/p², maps to prime fields miss the nonzero multiple p, whereas sending 1 to 1/p² mod ℤ detects it. Integral involutions swapping basis vectors and diag(1,−1) differ mod 2 but are conjugate after inverting 2 using the sum and difference basis.

**R07 PROVED.** Killing a nonzero class rules out injectivity on H¹. For extension of C⁰ alone by a free generator e with de=r, new kernel modulo old kernel is the annihilator of [r] by projection to the e coefficient. For multiplication by 2 over ℤ and r=1 this adds ℤ. Over a principal ideal domain with annihilator (m) nonzero choose da=mr and impose me=a. Old C⁰ embeds since tm=0 implies t=0. Every new cycle has e coefficient divisible by m and reduces to an old cycle. Thus H⁰ survives and H¹ loses exactly the cyclic submodule. Over ℤ/4 with the same differential, preserving H⁰ in an injective extension forces 2e−1 to be old 0 or 2. Doubling gives old 2=0, impossible. This example does not classify all coefficient rings.

## Unary words and witnesses

**U01 PROVED.** See [allModels, infiniteOrbit and noPair](013_Words.lean). Supply a≠b, unary L,F and FL=id on a common carrier. Both identity and simultaneous swap on two points preserve the distinction. These exhaust the two-point cases since L is injective. Infinitude needs more, e.g. a outside im L gives distinct iterates by cancellation. FL→empty shortens and has no self-overlap, so disjoint deletions commute and induction gives unique words LᵐFⁿ. Composition cancels min(n,p) in LᵐFⁿLᵖFᑫ. With both inverse laws the normal form is integer displacement. Without equations use raw words. Evaluation gives the unique homomorphism from the indicated free syntax, with apartness generated only as required. An equation in a chosen model may identify distinct words. Structural induction gives at most one dependent variable per term, excluding injective pairing on nontrivial carriers.

**U02 FALSE** that the free pointed algebra always has a coarsest distinction-preserving quotient. Identity merges a with La, swap merges La with b, joint coarsening loses the witness. Non-apartness needs I01. In contrast D02 fixes observations. For split maps between sorts, any extra point y outside im L collides with LFy under F. A one-point base and two-point total space suffice. Injective F forces LF=id. If outputs are instead nonempty subsets of k labels, at most 2ᵏ−1 distinguishable states fit, attained by all subsets except empty. This changes observations.

**U03 PROVED.** For the constant-zero endomap on two points cover by two disjoint ℕ rays advanced by successor, projecting each head to 1 and the rest to 0. Swapping rays has no fixed point. Any map from an initial nonempty surjective cover commuting with projection and update would equal its swap, impossible. A pointed version is a different category. For internal fresh injective witnesses of unordered unequal pairs among n≥2 points, n(n−1)/2≤n and freshness leaves n=3 with the third point forced. Directed pairs need n(n−1) slots and freshness rules out n=2 too. Finite binary trees with ordered pairing supply a countable model. Dropping injectivity and requiring symmetric recovery w(x,w(x,y))=y gives triples covering each pair exactly once, and conversely.

## Where the chain arguments break

**Q09 FALSE** ([broken](011_Chains.lean)) (Max 32, induced transitivity). On U₂ take 00→1, 11,01,22→2, 12→3, 02→4. This is monotone and extends to level 4 by Q02. The first two classes compare via 00⊂01 and the next two via 22⊂12, but 00 is outside 12. On U₁ only two strict comparisons into the same top exist, so no such three-class chain occurs. Three output levels cannot witness this failure since the largest value occurs at the full interval. For a same-carrier example take U₄ and assign 4 to every interval ending above 2. Unlike Q03, arbitrary families require reachability. Even convex blocks may cycle (two disjoint chains with reversed block colors). Exact tag classes at constant level colored 0,1,0 along a three-cell chain also cycle. Tag equality differs from isomorphism.

**Q10 FALSE** that an arbitrary nontrivial kernel obstructs EK (Max 50 compression lemma). Q06's last-column example has two classes and passes EK. Conversely on 0,1,2 the table 222/011/001 gives a lawful naming bijection but fails EK at x=0,u=0,v=1 since 2>1. Actual arrows for the composable chain 0→0→1 exist. In the disconnected three-object groupoid with only phase endomorphisms name diagonal pairs at I and others at 0. Triple (I,0,v) needs 0→I, absent, though no corresponding composite exists. Actual composition, its transport through bijections and an internal operation at every triple have different types.

**Q11 FALSE** that strict unit forces additive object tags. Use unit levels and choose tag z_B on every pair, independent of A, keeping sum on arrows. This is functorial and strict on I, yet disagrees for z_A=1. Constant shifts alone miss it. Isomorphic objects need equal levels. Composing I→L(I,I) with itself without an identification is **ILL-TYPED**. Even at equal levels a literal equality of tagged objects needs a convention. At n=2, e=2,k=1, Q08 gives pointed (3,2,2,1), differing from raw (4,3,2,1). Naming the identity breaks a symmetry. The bare inequality alone allows swapping labels. A weaker equivalence such as literal equality also preserves the strict predicate.

**Q12 FALSE** that phase representability forces closed types. Any candidate terminal has two endomorphisms. A product of A,B tested from level zero would require four arrows instead of two. A thin chain loses the endomorphism witness. Finite sets with function sets give the naming bijection and products, without requiring compact duals (in a cartesian category a dual forces identity to factor through the terminal object by yanking). Conversely both triangle identities give inverse naming and evaluation by cancellation without a dagger. A one-object phase group with tensor addition is compact and has no terminal. A two-element endomorphism monoid need not be a group (idempotent zero). A countable finite syntax cannot distinctly name uncountably many complex rays. None of these arguments rules out arbitrary encodings or selects measurements.

**Q13 UNRESOLVED** for unrestricted co-Kleisli closure. The zero comonad gives singleton hom sets. Direct sums give products by pairing linear maps out of !C, but linearity of an exponential bijection is extra. Max 06 substitutes the dimension of the exponential at A=0 for the dimension at arbitrary A. Even the numerical recurrence admits exponential growth. The constant-positive-dimension subcase is impossible. Naturality makes the counit image invariant under all automorphisms, hence zero in dimension above the bound. Embeddings force it zero everywhere, violating the counit law. If !0=0, cartesian closure would make every Hom(A,B) singleton by testing at terminal zero.

**Q14 FALSE** that an invariant always supplies a symmetric representative. On a binary four-cycle, vertex switches preserve parity and propagation along three edges connects any two equal-parity labelings. A rotation-fixed labeling is constant and hence even. The odd orbit has no such representative. Over rationals with fixed sum one, uniform quarters are rotation-fixed. The binary obstruction calls for a symmetry choice, not a particular data structure.

## Which finish line?

|Property sought|Domain, comparison and observations|Verdict|
|---|---|---|
|Syntax|Unary words modulo FL, compare by allowed equations|U01 gives terminating unique representatives. Extra equations change it|
|Semantics|All split algebras, equality under every interpretation|Free-word model distinguishes different normal words. One two-point model cannot|
|Observation|All nonnegative profiles, equal raw N or B answers|I03 exact for explicit finite A. Restricted profile sets may merge more|
|Representation|Reachable U classes, exact level equality|Q02 exact in an enlarged chain. Q04 rules out base plus faithfulness|
|Construction and decision|Finite generators, exact target equality under I06|Decidable independently of recovery. R01 separates both ways|
|Normalization|Moves modulo connectedness with evaluation visible|D03 tests separation. Q14 blocks equivariant section. A self-loop defeats termination even with singleton quotient|
|Composition|Finite words with failures visible|D02 necessary and sufficient. Q04 blocks a different internal composition requirement|
|Minimality|Retain demands among arbitrary finite reports, cost realized values|D02 index. U02 blocks an unrestricted least quotient. No byte optimum follows|
|Computational universality|Simulation of arbitrary unbounded programs with halting and output visible|No such simulation follows from A03. A closed fixed finite autonomous machine has bounded distinct states|
|Faithful translation|Source versus IR under a named family of contexts|Need preservation and reflection plus operational simulation when execution is claimed. Five paths establish only their fixture|

For the present experiments the required goals are explicit semantics, faithful relative observation and stability for promised uses. Add construction when promising synthesis, and decidability for an algorithm. A canonical section, universal machine and shortest code are separate demands. One's reading has no internal domain for these tests. Aleph needs a source-specific bridge for each claimed use.
