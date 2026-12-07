# What can two marks on a page determine?

*Finite to Continuum in Omega Codex · Repository edition, 21 November 2026*

Put two marks on the page and call them $A$ and $B$. Both parties can tell them apart. Can they compare $A$ with itself, keep that result alongside a comparison of $A$ with $B$, and hand both records to each other after exchanging the names? These questions already differ on a page with two marks. The same distinction reappears at infinite depth. Every finite reading can have a witness while an entire compatible sequence of readings has none.

The finite result is exact. In one ordered-pair presentation, the records $AA$ and $AB$ meet the two orbits of simultaneous endpoint exchange. If that exchange preserves the records available on the same terms, the parties have all four pair values. The reconstruction contains concrete presentations and operations with these properties. Whether the parties can invoke them and keep their results depends on the interface they share. At the infinite end, there is an equally precise test for realization. [Claim ledger](paper_claim_ledger.md) · [OWE-10 obligation](../../../dag/derivations/08_finite_to_continuum/owe_10_n23_n26_profile_preorder_and_continuum_admission.md)

The Witnessed Difference Programme (WDP) asks what the parties can distinguish, retain and hand over. The Calculus of Obstruction to Sentence Authority (CODA) asks which answers their shared presentation supports. At each refinement there are therefore three objects in play. There is a finite reading, a family of readings agreeing under restriction, and the state, if one exists, that supplies them all. For example, an integer can produce any specified finite prefix of the residues of $1/3$ at powers of two. Which integer could produce *every* prefix? Part III proves that there is none.

| Follow the argument | Question to try before reading the proof |
|---|---|
| [I. Witness and presentation](#witness) | Can the same parties keep an equal and an unequal pair, and exchange both endpoints? |
| [II. Refinement and finite probes](#refinement) | Why must the next sheet double? How many answers can a coarse probe still give at a fine mark? |
| [III. Threads and actual states](#threads) | Does meeting every finite demand give one state meeting them all? |
| [IV. Pontryagin and topology](#pontryagin) | Which probes remain continuous when the same point group changes topology? |
| [V. CODA and the real continuum](#answer-gap) | Which question earns a shrinking error, and where is completeness used? |
| [VI. Calculus and applications](#applications) | What can be calculated on a supplied continuum, and what would justify using it? |

For an individual result, the claim ledger gives its terms, proof or countermodel, and evidence. The condensed edition README records the material reviewed and the revision summary. The OWE-10 section states the remaining test on the parties' own state space. [Claim ledger](paper_claim_ledger.md) · [Edition & inventory summary](README.md) · [OWE-10 test](#owe-10)

<a id="witness"></a>

## I. Witness and presentation

### 1. Read the two endpoints on the original terms

Write $AA=(A,A)$, with $A$ and $B$ temporary names for the two positions. In N04 an irreflexive relation and a witness $R(A,B)$ imply $A\ne B$, since substituting $B=A$ would give $R(A,A)$. In N05 the two-position specialization is $S_2(x,y)\iff x\ne y$. Each $x$ has a unique counterpart $\sigma x$. Applying $\sigma$ to both arguments preserves the relation. Thus $AB$ and $BA$ are witnessed edges. $AA$ is a perfectly good **comparison input** whose difference test is false. Calling $AA$ another witness of difference would contradict the original term. [PrimitiveDifference](../../../lean4/PrimitiveDifference.lean) · [Research map, N03–N08](../../../dag/derivations/01_pregenesis/foundation_notes/research_map.md)

<a id="comparison-history"></a>

**What gives one common presentation?** N08 actually supplies a concrete answer at the level of evaluator inputs. For a candidate map $c:\{A,B\}\to\{A,B\}$, write its table as $e(c)=(c(A),c(B))$. The original refusal test compares these very two entries. Its named constant-$A$ and identity candidates have tables $AA$ and $AB$. Both are inputs of the *same* evaluator. More generally every ordered pair $(u,v)$ is the table of the function sending $A$ to $u$ and $B$ to $v$. Postcomposing $c$ with the counterpart exchanges both endpoint **values**. Precomposing $c$ with it exchanges the two **slots**. The source proves the refusal bit invariant under each operation. [N08 evaluator, invariance and register](../../../lean4/PrimitiveDifference.lean#L147)

<a id="unnamed-endpoints"></a>

The same structural point has a formulation without names. On an unnamed carrier $H$ with a free involution $\sigma$ and one orbit, the maps $x\mapsto(x,x)$ and $x\mapsto(x,\sigma x)$ both commute with every renaming that commutes with $\sigma$. For any $x,y$, the one-orbit law and $\sigma^2=1$ give $y=x$ or $y=\sigma x$. Thus the images of these two maps cover $H^2$. An interface that lets the parties use both maps on any endpoint and read the resulting pair supplies every ordered pair. The unnamed structure has fields for the involution and its laws. It has no field invoking or storing the output of either map. [Definition of Ends and U0](../../../lean4/Research/UnnamedStructure/C2/UnnamedStructure.lean#L13)

**What survives an actual write?** N08's `recordRefusal` overwrites one flag. Run constant-$A$ then identity. The flags are true then false. Run identity twice. The final flag is again false. A reader of this register cannot tell whether the $AA$ comparison occurred. Even one true flag cannot distinguish $AA$ from $BB$. A common domain, distinguishable outputs for the two chosen tests, and an accessible history are three different accomplishments here. A record of two successive comparisons would follow, for example, from an invoked append rule with a shared decoder for both entries. [Original update](../../../lean4/PrimitiveDifference.lean#L163)

<a id="pair-readouts"></a>

DER-29 supplies a second common domain by forming the product $P=\{A,B\}^2$ itself. Its two ternary readouts give the following complete table. $E$ applies $\sigma$ to each value. $T$ transposes the slots. [DER-29 definitions and proofs](../../../lean4/TorsorAndOperations.lean#L466)

| Input | `pairToFin3` | `pairToFin3Dual` | $E$ | $T$ |
|---|---:|---:|---|---|
| $AA$ | 0 | 1 | $BB$ | $AA$ |
| $AB$ | 1 | 0 | $BA$ | $BA$ |
| $BA$ | 2 | 0 | $AB$ | $AB$ |
| $BB$ | 0 | 2 | $AA$ | $BB$ |

The two columns together distinguish all four inputs. More strongly, if both readouts factor through **one** actual readout $r:X\to P$, its image is all four pairs exactly when each column takes both nonzero values on $X$. Each nonzero entry picks out a unique row. The common readout matters. Take $X=\{0,1,2\}$ with two separate readouts both equal to the identity. Each takes all three values. At $1$ their requested output is $(1,1)$, which occurs in no row. This is a finite obstruction to gluing independently available results. [DER-29 scope](../../../dag/derivations/01_pregenesis/der_29_slice_xiv_pair_quotient_multiplicity_and_symmetry_floor_bridge.md)

<a id="two-orbits"></a>

### 2. Test retention and exchange separately

Fix the presentation and frame agreed by both parties. Let $S\subseteq P$ be the image of what they can actually present on those terms. Here “retain $AA$ and $AB$” means either record is recoverable in this one presentation. Retaining the history of two writes is the stronger N08 question above. A performed exchange on an actual state $x$ would require an allowed transition to $x'$ with $r(x')=E(r(x))$.

**Finite theorem.** Suppose $S$ contains one equal pair and one unequal pair, and $p\in S$ implies $E(p)\in S$. Then $S=P$. Indeed the equal pairs form the orbit $\{AA,BB\}$ and the unequal pairs form $\{AB,BA\}$. Applying $E$ once to a representative gives its partner. Conversely, $P$ meets both orbits and is closed under $E$. If an unpointed policy on the two-position structure is required to be invariant under every renaming, the exchange condition already follows by using the renaming $\sigma$. An allowed state operation $\tau$ with $r(\tau x)=E(r(x))$ also implies closure by taking $x'=\tau x$. Neither proof creates a history.

| Test | One shared presentation and its allowed operation | Outcome |
|---|---|---|
| Exchange without both sorts of record | The parties store a witnessed edge $(x,\sigma x)$. Their actuator sends $x$ to $\sigma x$. | The records $AB,BA$ exchange on demand. No state reads $AA$. |
| Both sorts of record without fixed-frame exchange | The first position is the agreed frame mark $f$. The other can take either value. The records are $(f,y)$. In frame $A$ they are $AA,AB$. | Even allowing every transition within this frame, neither $BB$ nor $BA$ has a representative there. |
| Full availability without a performed exchange | The readout is the identity on $P$. The only allowed transition for the pair record is to keep its current value. | All four values are possible starting states. Starting at $AA$, every allowed history stays at $AA$. |

In all three models keep the original two-position relation, evaluator, one-bit register, full host product, quotient table and product functions exactly as defined. Supply identical readout rules to both parties. The controls vary only which pair records are accessible and which transitions on those records are available. Thus they refute an implication from the cited terms to a property of the parties' record. They do not contradict a theorem quantified over the whole product. The second model introduces no universally preferred endpoint. The family $S_f$ obeys $E(S_f)=S_{\sigma f}$. If the agreement requires invariance **within** the same frame under every renaming, that stronger term rules out this model. [DER-29](../../../lean4/TorsorAndOperations.lean#L486) · [N16 and N18 scopes](../../../dag/derivations/01_pregenesis/foundation_notes/research_map.md)

<a id="endpoint-handoff"></a>

**Which original handoff actually exchanges both?** There is a positive answer on C4 *settings*. Its specified successor is $J(x,y)=(y,\sigma x)$. So $J^2(x,y)=(\sigma x,\sigma y)=E(x,y)$. Starting at $AA$ gives $AA,AB,BB,BA,AA$. If these settings are the parties' retained pair coordinates and both successive edges are available, following two edges implements exchange. In C4 the coordinates are the settings of two parties. The equation identifying that pair with some other retained record is an additional, testable requirement. [Original C4 cover](../../../lean4/Research/UnnamedStructure/C4/ContextualModels.lean#L8)

G014 tests that identification with an original handoff. Its two sheets read $(u,v)$ and $(v,w)$. In the original frame exchange $(u,v,w)\mapsto(w,v,u)$, the second sheet now reads $(v,u)$, the transported first record. Starting with $(0,0,1)$ gives first record $00$ and handed-over record $00$. Complementing both endpoint values would have given $11$. On the whole Boolean encoding $(b,s,1-b)$ the first sheet can present every pair $(b,s)$, and reading that **same** sheet after exchange gives $(1-b,s)$. Hence even a reversible handoff with access to all four pairs can keep the middle value fixed. Moreover if the parties require the *identical ordered pair* $(a,b)$ on both sheets of one state, their common middle locus forces $a=b$. In particular $AB$ can occur on either sheet and cannot occur identically on both at once. [Source-bound G014 handoff and overlap proof](../../../dag/derivations/06_wdp/owe_08_original_terms.md)

<a id="owe-08-controls"></a>

### Two independent tests of the OWE-08 handoff

OWE-08 motivates OWE-10. Its split two-sheet dynamics preserves the visible alternation, and overlapping probes can each display `100` while conflicting at one shared slot. The finite modular and vertex statements in OWE-10 have their own terms. For example, a supplied carrier with four distinct records meets the vertex count for a tetrahedron. Its faces, incidence and a physical use of its vertices require further specification. Even the **full** four-row table leaves the choice of further stages open. [OWE-08 dependency audit](../../../dag/derivations/08_finite_to_continuum/owe_10_finite_terms.md)

Hold the windows disjoint and replace only the lift by $F(b,s)=(1-b,s)$. Its visible bit at step $j$ is $b+j\bmod 2$ at every horizon. Two steps restore the entire state. A readout advancing by one modulo four would then have to equal itself plus two. The failure concerns the designated outgoing handoff. The two residues over each parity and the separately writable windows still exist.

Now keep the four-step lift and place the three windows at `012 / 123 / 234` with the anchor at 9. Each window can read `100`. On a single board the first requires slot 1 to be 0 and the second requires that same slot to be 1. Their local demands have no common extension. Replacing the windows by `012 / 345 / 678` permits the joint display by marking 0, 3 and 6, with either anchor value. This test keeps the dynamics fixed. The two experiments isolate exactly what projection, overlap, and independent writes buy. [Original handoff and address proof](../../../dag/derivations/06_wdp/owe_08_original_terms.md) · [P08](paper_claim_ledger.md#p08)

<a id="refinement"></a>

## II. Refinement and finite probes

On the named cyclic tower, start at order 1 and send the coarse generator to twice the fine generator at every strictly growing step. If adjacent orders are $N<M$, then $M$ divides $2N$ by the coarse period, so $M=2N$. This forces the orders $2^n$. Mere compatibility and strict growth also permit orders $1,2,4,12,36,\ldots$, using multiplication by three at later inclusions. That tower preserves restriction and the finite character pairing and fails the generator rule at the first tripling. [Tower-selection proof](../../../dag/derivations/08_finite_to_continuum/owe_10_tower_selection.md)

<a id="cyclic-pairing"></a>

**What can a probe see?** On $\mathbb Z/N$, use the pairing $kx\bmod N$. An additive probe into $\mathbb Z/N$ is determined by its value $k$ at 1. Adding 1 repeatedly proves its value at $x$ is $kx\bmod N$. The probe $k=1$ separates any two distinct positions. The modular fraction $[kx/N]$ records the same value in rational turns. All these finite computations use residues. Placing those fractions inside the complete real circle supplies a further host. At order four, $k=2$ reads $0,1/2,0,1/2$. This one probe loses the distinction between 0 and 2. The family containing $k=1$ recovers it. [P25 and finite cyclic duality](paper_claim_ledger.md#p25)

<a id="probe-lifts"></a>

From order $N$ to $LN$, a fixed coarse probe $a$ has fine lifts $a+tN$, $0\le t<L$. At fine mark $u$ the differences are $[ut/L]$ turns. Multiplication by $u$ modulo $L$ has a kernel of size $\gcd(u,L)$, so there are exactly $L/\gcd(u,L)$ distinct answers. In going from order 2 to 8 take $a=1$. At $u=2$ the four lifts $1,3,5,7$ give $1/4,3/4,1/4,3/4$. At $u=4$ all give $1/2$. Thus a coarse reading fixes the fine answer exactly on transported marks, where $L$ divides $u$. The independent Lean check covers the divisibility equivalence. The count follows from the kernel calculation. [P11](paper_claim_ledger.md#p11) · [Fugu audit and independent check](../../../dag/derivations/08_finite_to_continuum/evidence/owe_10_fugu_ultra_v2/README.md)

<a id="finite-sums"></a>

**What survives averaging?** Let $S=\sum_{x\in\mathbb Z/N}\chi(x)$. Translation permutes the summands, giving $\chi(y)S=S$. In a commutative scalar ring without zero divisors, any $\chi(y)\ne1$ forces $S=0$. The trivial character sums to $N$ copies of 1. The cancellation term has content. In $\mathbb Z[C_2]$, $g^2=1$ and the nontrivial character has sum $1+g\ne0$ although $(1-g)(1+g)=0$. In that same no-zero-divisor setting, with a primitive root of each order $N=2^n$ and an inverse for the scalar $N$, the normalized frequency-$k$ sum is 1 when $N\mid k$ and 0 otherwise. For a fixed integer $k$ and $N>|k|$ this is exactly the indicator of $k=0$. No limiting integral enters the proof. [P26](paper_claim_ledger.md#p26) · [P27](paper_claim_ledger.md#p27)

To test cancellation after normalization, take componentwise scalars $\mathbb C\times\mathbb C$ and roots $(1,\exp(2\pi i/N))$ for $N=2^n$. These roots have exact order $N$ and square compatibly at adjacent levels. For frequency 1 and every $N>1$, averaging the powers gives $(1,0)$. The first coordinates are all 1 and the second sum to zero by the finite geometric sum. The stage size is invertible. The missing term is precisely the cancellation used by DER-176. [Normalized stabilization theorem](../../../fm/lean/Math/FiniteToContinuum/DyadicCharacterStabilization.lean#L174)

<a id="root-tower"></a>

DER-16216 supplies a scalar domain for the primitive-root term of DER-176. It starts over the field of five elements, embeds successive quadratic extensions, and proves the chosen roots square to their predecessors and have the required orders in the direct limit. Its exact algebra discharges OWE-49. Identification of complex phases and a normalized circle measure has its own terms in OWE-48. [P28](paper_claim_ledger.md#p28) · [Exact tower](../../../fm/lean/Math/FiniteToContinuum/DyadicTower.lean)

<a id="threads"></a>
<a id="3-which-infinite-object-would-close-the-page"></a>

## III. Threads and actual states

A thread chooses $t_n\bmod 2^n$ at every depth with $t_{n+1}\equiv t_n\bmod 2^n$. For a supplied compatible family of readings $r_n:X\to\mathbb Z/2^n$, the map $x\mapsto(r_n(x))_n$ is the unique map into the set of all threads with those coordinates. Its uniqueness follows coordinate by coordinate. Surjectivity is a further statement **about $X$**. Take $X=\mathbb Z$. Each finite prefix occurs by choosing its last residue as an integer. The compatible residues solving $3t_n\equiv1\bmod 2^n$ begin $1,3,3,11,11,43$. If an integer $m$ gave them all, every $2^n$ would divide $3m-1$, forcing $3m=1$. For this one thread, every finite witness exists and no single integer witnesses them all. [Thread construction](../../../fm/lean/Math/FiniteToContinuum/Owe10FiniteTerms.lean) · [Integer control](../../../fm/lean/Math/FiniteToContinuum/Owe10TowerSelection.lean)

This gives a precise target for closing the realization part of OWE-10. In the prefix topology, agreeing through a specified depth defines a neighborhood. If the actual readout image meets every prefix, it is dense. It fills the thread space exactly when it contains its prefix limits. Equivalently, for each thread $t$, the nested sets $\{x:r_n(x)=t_n\}$ must have a common element. For example, compactness of the **actual** state space and continuity of its finite discrete readings suffice by the finite intersection property. The original terms examined here allow the integer countermodel. A proof that the parties' state space itself has this intersection property would discharge this particular obligation. [Formal closure criterion](../../../fm/lean/Math/FiniteToContinuum/Owe10TowerSelection.lean#L129)

<a id="nested-fibres"></a>

### 3.1 Must the nested reading fibres meet in one actual state?

Fix the parties' state carrier $X$, their joint readout $r:X\to T$ into the full dyadic thread space, and a compatible thread $t$. Write $F_n(t)=\{x\in X:r_n(x)=t_n\}$. Reduction recovers the coarser readings, so matching at depth $n$ is equivalent to matching the whole prefix through $n$. In particular $F_{n+1}(t)\subseteq F_n(t)$. The exact identity is
$$
\bigcap_{n\ge0} F_n(t)=r^{-1}(\{t\}).
$$
Indeed a state in the intersection has the prescribed reading at every coordinate. Equality of threads is coordinatewise. This proves existence precisely for $t$ in the actual image. Injectivity of $r$ gives uniqueness *if* a state exists. A bijective comparison with the inverse limit requires both properties. [Original thread type](../../../fm/lean/Math/FiniteToContinuum/DyadicDualThreads.lean#L43) · [Singleton-cone test](../../../fm/lean/Math/FiniteToContinuum/Owe10TowerSelection.lean#L105)

There is a sharper statement even when the parties can present only some prefixes. The sets $F_n(t)$ are all nonempty exactly when $t\in\overline{r(X)}$, since the prefix cylinders form a neighborhood base. Consequently **every finitely realizable thread has a common actual state if and only if $r(X)$ is closed in $T$**. Density enters only if one wants *every thread in $T$* to be finitely realizable. Compactness of $X$ with continuous readings is one sufficient term: the fibres are closed, and every finite intersection contains the deepest of its members. Compactness puts a state in the whole intersection. Even one finite fibre $F_N(t)$ suffices for that particular thread when each depth is realizable. If every member of $F_N(t)$ were eventually excluded, the largest of those finitely many exclusion depths would already have empty fibre.

**Which original term could supply the state?** DER-177 supplies the full type $T$ of compatible sequences. On that carrier $t$ itself witnesses every prefix. Q-T1 gives a dense isometric embedding of a metric space in its completion. Q-T3 and PC-1 take limits in the protected question's complete *answer space*. LE-4 defines $H$ to be the closure of its presentation image $S$ in a complete group, and applies duality under its stated hypotheses on $H$. Each construction specifies where the limit lives. The OWE-10 record lists `infinite_completion_terms` as owed. None of these terms asserts that an independently supplied $X$ contains a preimage of every limit. [DER-177](../../../fm/lean/Math/FiniteToContinuum/DyadicDualThreads.lean#L43) · [Q-T1 and Q-T3](../../../atlas/archive/001_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/q/coda_q.md) · [LE-4](../../../atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/lane_e_character_duality_completion.md#L285) · [OWE-10 terms](../../../dag/derivations/08_finite_to_continuum/owe_10_n23_n26_profile_preorder_and_continuum_admission.md)

<a id="recover-state"></a>

**A positive use of PC-1.** Suppose $X$ itself carries a complete metric, its readings $r_n$ are continuous into the discrete stages, and the protected query is $q(x)=x$. PC for this question means that for each $\varepsilon>0$ there is a common depth $N$ such that agreement through $N$ forces $d_X(x,y)<\varepsilon$ for *all* actual $x,y$. In particular, the readings distinguish states. PC-1 extends the inverse on the image, $r(x)\mapsto x$, to a continuous map $g:\overline{r(X)}\to X$. Here the prefix thread space is complete because every Cauchy sequence stabilizes at each coordinate and the stabilized coordinates obey reduction. For each $n$, the maps $r_n\circ g$ and $t\mapsto t_n$ are continuous and agree on the dense image. Their target is Hausdorff, so they agree on its closure. Thus $g(t)$ is an actual state in **every** $F_n(t)$ whenever every finite prefix is realized. This derives a witness from the original extension theorem *under explicit state-recovery terms*. OWE-10 supplies neither completeness of the actual state metric nor the displayed bound for the identity query. State recovery is a sufficient route. A carrier with observationally duplicate states can realize every thread while failing that identity-query bound. [PC-1, including its exact domain and target](../../../atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md#L17)

<a id="integer-thread"></a>

**Test on the integers.** Keep $r_n(m)=m\bmod 2^n$ fixed. For the inverse-of-three thread the fibres are $1+2\mathbb Z,\ 3+4\mathbb Z,\ 3+8\mathbb Z,\ 11+16\mathbb Z,\ldots$. Each finite family has an integer in its deepest fibre. A common integer $m$ would give $2^n\mid 3m-1$ for every $n$. Choosing $2^n>|3m-1|$ forces $3m-1=0$. This would give $3m=1$ for an integer $m$, which is impossible. Every fibre here is infinite. All integer readings taken together distinguish integers by the same divisibility argument applied to their difference. [All-level integer proof](../../../fm/lean/Math/FiniteToContinuum/Owe10FiniteTerms.lean#L116)

| Choice on these same states and readings | What the inverse-of-three test shows |
|---|---|
| Ask for the residue thread in the complete answer space $T$. | PC holds with the identity modulus in the prefix metric. Its extension sends the missing thread to itself as an answer. The integer fibre intersection is empty. |
| Ask for the integer itself and use the discrete metric on $\mathbb Z$. | The state metric is complete and all finite readings are continuous. At every depth $N$, the states $0$ and $2^N$ agree through $N$ and have discrete distance $1$. PC for state recovery fails at tolerance $1/2$. |
| Ask for the integer itself and use the inherited prefix metric on $\mathbb Z$. | PC holds isometrically. The integer sequence $m_n=t_n$ eventually matches each prescribed coordinate, so it is Cauchy. Any integer limit would lie in all the fibres just shown to have empty intersection. State completeness fails. |

The distinction the parties can use is the order of the quantifiers. At every requested depth they can hand over an integer that passes the test. Requiring one handoff that passes every depth asks whether the actual readout image contains that thread. The original terms establish the former for integers and refute the latter. [Integer control and prefix limit](../../../fm/lean/Math/FiniteToContinuum/Owe10TowerSelection.lean#L142)

### 3.2 Which original terms control the actual state metric?

Keep the parties' states $X$ and their compatible finite readings $r_n$ fixed. Choosing a state distance determines which sequences are Cauchy and which converge in $X$. OWE-10's finite reduction laws give congruences. They supply neither a state distance nor a bound comparing it with reading precision. [DER-67 finite laws](../../../lean4/WitnessedDifference/DyadicPresentation.lean) · [OWE-10's stated terms](../../../dag/derivations/08_finite_to_continuum/owe_10_n23_n26_profile_preorder_and_continuum_admission.md#L54)

<a id="state-completeness"></a>

**Completeness of the actual metric.** Q-T1 gives a dense isometry $i:X\to\widehat X$ and proves that $\widehat X$ is complete. Consequently $X$ is complete **if and only if $i$ is onto**. If $X$ is complete and $i(x_j)\to z$, the $x_j$ are Cauchy and converge in $X$ to some $x$. Then $i(x)=z$ by uniqueness. Density gives this argument for every $z$. Conversely an onto isometry transfers completeness back to $X$. More generally, an isometric copy of $X$ in a complete metric space is complete exactly when its image is closed, by the same sequence argument. LE-4 explicitly takes that closure to form $H$. Q-T3 and PC-1 require completeness of their answer space $Y$. Choosing $Y=X$ makes actual-state completeness an input to those theorems. [Q-T1](../../../atlas/archive/001_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/q/coda_q.md#L109) · [Q-T3](../../../atlas/archive/001_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/q/coda_q.md#L206) · [LE-4](../../../atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/lane_e_character_duality_completion.md#L322)

<a id="state-recovery"></a>

**When close readings force close states.** In the prefix metric, agreement through depth $n$ means distance at most $2^{-n}$ (distinct threads at last common depth $k$ have distance $2^{-k}$). With the identity as the protected query, PC says exactly
$$
\forall\varepsilon>0\ \exists n\ \forall x,y\in X,\qquad
r_n(x)=r_n(y)\ \Longrightarrow\ d_X(x,y)<\varepsilon .
\tag{R}
$$
One depth must work for *every* occupied fibre. This is equivalent to injectivity together with uniform continuity of the inverse on the readout image. Indeed (R) makes states with identical readings at all depths have distance zero, and prefix cylinders give exactly the indicated uniformity. CS-T2 and CSQ-T1 concern exact equality and factorization. CSQ-T3 starts from states already close in $d_X$. None of those three statements supplies (R). The archived metric Lean result obtains the uniformly continuous image factor from `RelativeControl` before it introduces `CompleteSpace Y` for extension. Thus (R) itself can hold on an incomplete state space. [CS-T2](../../../atlas/archive/001_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/cs/coda_cs.md#L191) · [CSQ-T1](../../../atlas/archive/001_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/cs_q/coda_cs_q_bridge.md#L119) · [CSQ-T3](../../../atlas/archive/001_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/cs_q/coda_cs_q_bridge.md#L202) · [Metric image factor](../../../atlas/archive/001_witnessed_difference_programme/lean4/WitnessedDifference/PresentationCompletion.lean#L48)

There are two ways to obtain (R) from more specific original terms.

- **Use the presentation distance as the state distance.** LE-4 uses the pullback $d_p(x,y)=d_M(p(x),p(y))$. The formula applies to any map and gives a metric on the actual states when the map separates them. For $p=r$ into the prefix space it gives (R) with bound $2^{-n}$ directly. With equal readings for distinct states, it instead gives the metric on the separated quotient. [LE-4 pullback and quotient](../../../atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/lane_e_character_duality_completion.md#L322)
- **Keep an independently specified state distance.** A decoder for the *state itself* with uniform error at most $e_n$ gives same-fibre diameter at most $2e_n$ by CSQ-T2. Hence errors tending to zero imply (R). Conversely, at a depth witnessing (R), choose one actual representative for each occupied finite reading. Decoding to that representative gives state error below the requested tolerance. This is an existence result at each tolerance. Performing the decoding requires a way for the parties to select and return those representatives. [CSQ-T2](../../../atlas/archive/001_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/cs_q/coda_cs_q_bridge.md#L156)

<a id="two-integer-metrics"></a>

**Two tests on the very same integers.** Fix the integer characters on the same circle-subspace group $D$ and let $r_n(m)=m\bmod 2^n$. In both models every residue occurs, the full readout separates integers, and the forward map to the thread space is uniformly continuous. It is an isometry in the first row and its source is uniformly discrete in the second. With any translation-invariant state metric, the largest possible same-fibre gap, interpreted as a supremum, is
$$
\Delta_n=\sup_{a\in\mathbb Z}d_X(0,2^n a).
$$
Indeed two readings agree precisely when the states differ by $2^n a$, and every such difference occurs in the fibre of zero. Thus (R) is equivalent to $\Delta_n\to0$. For necessity apply (R) with half the requested tolerance and use nesting. The converse follows by bounding every pair by the supremum. This reduces an assertion about all readings to a test on one subgroup.

| Metric on the actual integers | Exact gap $\Delta_n$ | Completeness |
|---|---|---|
| Pull back the prefix metric. For $m\ne l$, $d_2(m,l)=2^{-v_2(m-l)}$, where $v_2$ counts factors of two. | $2^{-n}$, attained by $0,2^n$. Decoding to the ordinary least nonnegative residue has error at most $2^{-n}$ at every integer. | Fails. The representatives $m_j=t_j$ of the inverse of three satisfy $d_2(m_i,m_j)\le2^{-n}$ for all $i,j\ge n$. An integer limit would give $3m=1$. |
| Use the compact character test $K$ of LE-2, with distance $d_K$ defined below. | $1/2$ at **every** depth, attained by the same pair $0,2^n$. Recovery fails even at tolerance $1/4$. | Holds. Distinct integers are separated by $1/2$, so every Cauchy sequence is eventually constant. |

Here the second metric comes from an actual term in the duality argument. In circle-topologized $D$, the set $K=\{0\}\cup\{[2^{-j}]:j\ge1\}$ is compact. For integer characters $\chi_m(x)=mx$ define $d_K(m,l)=\sup_{x\in K}d_{\mathbb T}(\chi_m(x),\chi_l(x))$ in circle turns. Write $m-l=2^v u$ with $u$ odd. Evaluating at $[2^{-(v+1)}]\in K$ gives a half-turn, the maximum circle distance. This proves the table's second row and supplies a concrete metric for LE-2's discrete dual topology. For $0,2^n$, the detecting mark first occurs at depth $n+1$. Indeed $r(2^n)\to r(0)$ while $d_K(2^n,0)=1/2$, so the inverse already fails continuity at zero. The single compact set tests *all* those depths. Calling its test one finite prefix would lose precisely this distinction. [LE-2 compact test](../../../atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/lane_e_character_duality_completion.md#L196) · [Integer prefix arithmetic](../../../fm/lean/Math/FiniteToContinuum/DyadicDualThreads.lean#L167) · [Metric completeness and valuations](https://math.mit.edu/classes/18.785/2018fa/LectureNotes8.pdf)

The topology qualification matters on both sides. Every compatible **translation-invariant** metric on LE-2's discrete dual is complete. Translate a ball isolating zero to get the same separation radius at every integer. Discrete topology alone also allows incomplete metrics, for example the ordinary distance pulled back by a bijection from $\mathbb Z$ to $\{1/j:j\ge1\}$. On the inherited prefix topology every singleton is closed with empty interior, since $m+2^n$ lies with $m$ in its depth-$n$ cylinder. Here the Baire theorem excludes **any** compatible complete metric on the countable set of integers. [Original use of the Baire obstruction](../../../atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/lane_e_character_duality_completion.md#L372)

<a id="compact-states"></a>

**What the two requirements would force together.** On a metric $X$ with nested, continuous, jointly separating readings into finite discrete stages, *completeness plus (R) is equivalent to compactness of the actual $X$*. To see the forward direction, for each tolerance choose the depth from (R). One representative per occupied reading gives a finite net at that tolerance. Thus $X$ is totally bounded, and completeness makes it compact. Conversely, compact metric spaces are complete. For $\varepsilon>0$ the pairs with $d_X(x,y)\ge\varepsilon$ form a compact subset of $X^2$. The open sets of pairs distinguished by $r_n$ increase with $n$ and cover this subset by separation. A finite subcover gives one depth distinguishing every such pair, which is (R). In particular a finite metric carrier with separating readings satisfies both, as does the full compact dyadic thread carrier with its prefix metric. The original compactness result is for that full limit. [Compact dyadic limit on the specified carrier](../../../atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/dyadic_refinement_and_duality.md#L84)

For the integer readout there is an obstruction for **every** state metric that makes the finite readings continuous. If (R) held, the sequence $m_j=t_j$ would be Cauchy in that metric. If the metric were also complete it would converge to some integer $m$. Continuity of each discrete-valued reading would give $r_n(m)=t_n$ at every $n$, contradicting $3m=1$. So changing the state metric on these integers can satisfy either requirement separately, and cannot satisfy both while preserving continuity of the readings. When every finite prefix occurs, a compact actual carrier with these readings would settle realization by §3.1. Deriving that carrier, or another way of producing a common state, remains open in OWE-10. [All-level replay and claims P20–P24](paper_claim_ledger.md#state-metrics-and-reading-precision)

<a id="owe-10"></a>

### What would settle OWE-10 on the parties' terms?

The DAG gives OWE-10 the term `infinite_completion_terms`. Its seven incoming arrows, from OWE-08, DER-30, DER-55, DER-56, DER-58, DER-67 and OWE-47, all have kind `motivates_bridge`. The positive results along those routes have precise domains. To test a proposed closure, take its original rule, apply it to one arbitrary compatible thread, and identify the step that produces $x$ in the parties' $X$. [DAG record](../../../dag/derivation_dag.json) · [Incoming edges and finite conclusions](../../../dag/derivations/08_finite_to_continuum/owe_10_finite_terms.md)

| Original rule or proposed shared term | What it supplies | Test on the integers |
|---|---|---|
| DER-67 supplies stage projections. DER-177 constructs the type of compatible threads. | Each state gives one thread. In the full thread carrier the requested thread represents itself. | The integer readout has all these projections and omits the inverse of three. |
| Q-T1 embeds a metric space densely and isometrically in its completion. | Every Cauchy name has a limit **in the completion**. | The prefix metric on integers has the Cauchy name displayed above. Its limit is in $\mathbb Z_2$. |
| PC-1 controls a specified query uniformly in the presentation metric into a complete target. | Answers extend to the completion of the presentation image. With $q=\mathrm{id}_X$, a complete actual $X$, and continuous finite readings, the extended state has the specified coordinates. | A complete discrete state metric fails uniform recovery. The inherited prefix metric gives exact recovery at each precision and lacks completeness. |
| Every nested family of occupied reading fibres has a common state. | The image contains every point in its prefix closure. Add prefix density to obtain surjectivity onto all threads. | The nested congruence classes for $3t=1$ individually contain integers and have empty intersection. |

The last row characterizes the desired realization. A derivation of it from an earlier shared rule, with its state carrier and all quantifiers exhibited, would settle the realization question. Selection of an ordered real geometry would still require its own argument. [P15–P24](paper_claim_ledger.md#p15)

<a id="pontryagin"></a>
<a id="4-pontryagins-place-between-the-points-and-the-probes"></a>

## IV. Pontryagin and topology

At order 4 send point 1 to point 2 at order 8. Fine probe 5 reads $5\cdot2/8=1/4$ turns modulo 1. Its coarse restriction is probe 1, which reads $1\cdot1/4=1/4$. In general the two arrows preserve one pairing:

$$
\underbrace{x\longmapsto 2x}_{\text{points from }N\text{ to }2N},
\qquad
\underbrace{k\bmod N\longleftarrow k}_{\text{probes restrict}},
\qquad [k(2x)/(2N)]=[(k\bmod N)x/N].
$$

Points assemble by inclusion, while probes assemble by compatible restriction. This explains why the same finite tables lead to two different constructions before a topology has even been chosen. [Original pairing and restrictions](../../../atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/dyadic_refinement_and_duality.md)

The union of the embedded cyclic point groups is $D=\mathbb Z[1/2]/\mathbb Z$. A compatible thread defines one algebraic character on $D$ by its finite restrictions. Which characters are **continuous** depends on the topology shared for the point group.

| Topology on $D$ | Continuous probes and the reason |
|---|---|
| Discrete | Every character is continuous. With the compact-open topology its dual is the full thread group $\mathbb Z_2$. A compact subset of discrete $D$ is finite and is contained in a finite stage, so the dual topology is exactly the prefix topology. |
| Inherited from the circle | A continuous character is uniformly continuous as a homomorphism. It extends uniquely from dense $D$ to the complete circle. Circle characters are $x\mapsto mx$ for $m\in\mathbb Z$, so exactly the integer threads occur. The points $[2^{-n}]$ tend to zero here, although each individual finite stage has discrete topology. |

Pontryagin duality identifies a locally compact Hausdorff abelian group with its continuous double dual by evaluation, $x\mapsto(\chi\mapsto\chi(x))$. It explains how a point is recovered from all its continuous probes **once the group and topology are specified**. The circle-subspace $D$ is a proper dense subgroup and lacks local compactness. The second row uses extension to the circle. In CODA, a character is a possible question and restriction says when its answers agree across sheets of the tower. In WDP, claiming that a party possesses a state realizing a given thread requires a state-to-readout map with the requisite image. Pontryagin supplies the dual calculation. The integer model still passes every finite-prefix check. The prefix group $\mathbb Z_2$ is totally disconnected because distinct threads are separated by clopen prefix sets. A real interval, by contrast, arises by completing dyadic marks in the usual distance on an interval. [Reconstruction's duality calculation](../../../atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/lane_e_character_duality_completion.md) · [Elkies, Pontryagin duality](https://abel.math.harvard.edu/~elkies/M55b.02/pontrjagin.html)

<a id="integer-dual"></a>

There is a second topology decision *after* selecting integer threads in $\mathbb Z_2$. With the inherited topology on those integers, continuity of $\chi:\mathbb Z\to\mathbb T$ forces $\chi(2^n\mathbb Z)$ into a small arc about zero for some $n$. An entire subgroup inside the open quarter-turn arc is trivial: an arc representative of any nonzero point can be doubled until it leaves the arc. Thus $\chi$ factors through a finite dyadic quotient. Conversely every such character is continuous, so the character group here is $D$. With discrete topology on the selected integers every assignment $1\mapsto z\in\mathbb T$ extends continuously by $m\mapsto mz$. Evaluation at 1 identifies this dual with the circle in its usual topology, since compact subsets of discrete $\mathbb Z$ are finite. The character $m\mapsto[m/3]$ tests the change: $2^n\to0$ in the inherited topology while its images alternate between $1/3$ and $2/3$. OWE-47 records the subgroup selection and its discrete topology separately. [P29](paper_claim_ledger.md#p29) · [Circle route and compact-open terms](../../../lean4/WitnessedDifference/DyadicCircleCharacters.lean)

<a id="answer-gap"></a>
<a id="5-where-coda-gets-an-error-bound"></a>

## V. CODA and the real continuum

Fix a question $q$, a distance $d_Y$ on its answers, and a shared reading $p_n$ at each zoom depth. The uncertainty left by one reading is the diameter of the answers in its fibre. Refining a reading shrinks the set of compatible marks by inclusion. The diameter can stay constant. If a decoder has worst error $e_n$ on the whole sheet, the triangle inequality bounds every same-fibre answer gap by $2e_n$. A rate $e_n\to0$ must come from the query and the presentation. [Original CS, CS-Q and Q source crosswalk](../../../dag/derivations/08_finite_to_continuum/owe_10_paper_zoom_conversation.md)

For instance, use dyadic marks in $[0,1]$ and cells of width $2^{-n}$. For $q(x)=x^2$, two marks in a cell have answer gap $|x-y|(x+y)\le2^{1-n}$. On **the same paper**, ask $q(x)=\mathbf1_{x>1/3}$ with answer distance $|0-1|=1$. At every depth $1/3$ is strictly inside a cell. There are dyadic marks on both sides inside that cell, so its answer gap stays 1. CODA's completion theorem requires uniform control in the chosen presentation metric, including pairs on opposite sides of cell boundaries. Under this control a Cauchy sequence of marks gives Cauchy answers. Choosing a complete answer space supplies their limit and a unique uniformly continuous extension. Taking *all* Cauchy names adds completed points. Starting with rational marks on the whole line and ordinary distance gives the real line. Whether any added point is an actual state is again the nested-fibre question. [Presentation-completion theorem](../../../atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md)

<a id="pc-1"></a>

Write the presentation as $p:X\to P$ and the question as $q:X\to Y$. The exact term in PC-1 is
$$
\forall\varepsilon>0\ \exists\delta>0\ \forall x,x'\in X,\qquad
d_P(p(x),p(x'))<\delta\ \Longrightarrow\ d_Y(q(x),q(x'))<\varepsilon .
$$
Equal presentations have equal answers by this inequality for every $\varepsilon$. Hence $g(p(x))=q(x)$ is well-defined and uniformly continuous on the image. For a Cauchy name in that image, its $g$-values are Cauchy. Completeness of $Y$ gives an answer, equivalent names give the same answer, and density gives uniqueness of the continuous extension. Conversely a uniformly continuous extension recovering $q$ supplies the displayed rule by restriction. This proves exactly where the answer space and its metric enter. [Original PC-1](../../../atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md#L17) · [P13](paper_claim_ledger.md#p13)

On the whole rational line, $q(x)=x^2$ has a unique continuous extension to the real line by the same formula and density. Yet the rational inputs $n$ and $n+1/n$ have distance $1/n$ and their answers differ by $2+1/n^2$. PC-1 characterizes the stronger, uniformly continuous extension. Restricting to the unit interval supplies the uniform bound used above.

<a id="square-budget"></a>

### A bound the programme earns for a named readout

Ask for the integral on $[0,1]$ of the axis square readout. In the programme's calibration $E(i,0)=i^2$ at integer marks. On the unit grid with $N\ge1$ intervals the scaled trapezoid numerator is $B_N=N^2+2\sum_{i=1}^{N-1}i^2$. Substituting the sum of squares gives $3B_N=2N^3+N$. Dividing by $2N^3$ gives the trapezoid estimate $T_N=1/3+1/(6N^2)$. For $N=2$ it is $3/8$, exactly $1/24$ above the integral. The budget $M_2/(12N^2)$ therefore attains the error with $M_2=2$ and misses it with $M_2=1$ at every positive grid size. DER-16203 proves the cleared integer identity and the failed smaller budget for this named observable. The identification with the integral uses the ordinary real unit interval and $\int_0^1x^2\,dx=1/3$. This is a quadrature error. The earlier $2^{1-n}$ is the diameter bound for answering the *pointwise* square question on a cell. [P30 and receipt](paper_claim_ledger.md#p30) · [Exact theorem](../../../lean4/WitnessedDifference/ContractCorrespondence.lean#L26)

<a id="four-completions"></a>

### What has been completed?

| Starting presentation and closeness | Completed object | What supplies the identification |
|---|---|---|
| Dyadic marks in $[0,1]$ with ordinary distance | The closed real interval | At mesh $2^{-n}$ every real point lies within that distance of a mark. The real interval is complete. |
| Rational marks on the line with ordinary distance | $\mathbb R$ | Rational Cauchy names modulo vanishing difference construct the usual metric completion. Identifying it with a supplied real line uses density and completeness. |
| Dyadic roots in the circle with arc distance | $\mathbb T$ | Uniform dyadic grids are dense in the complete circle. Endpoints one turn apart represent one point. |
| Integer residues with the prefix metric | $\mathbb Z_2$ | A Cauchy name stabilizes at each finite coordinate. Coherence survives stabilization. Integer representatives approximate each resulting thread. |

For a quick test, take the integers $2^n$. They converge to zero in the last row and grow without bound in ordinary distance. On a dyadic real grid, neighboring marks instead approach each other in ordinary distance. The parties must specify which comparison their question respects. [P38](paper_claim_ledger.md#p38) · [Original metric and topology discussion](../../../dag/derivations/08_finite_to_continuum/owe_10_paper_zoom_conversation.md)

<a id="applications"></a>
<a id="6-your-local-linear-part-in-every-direction-at-once"></a>

## VI. Calculus and applications

<a id="linear-remainder"></a>

### Your local linear part, in every direction at once

Take the round unit sphere $S^n\subset\mathbb R^{n+1}$ for any $n\ge1$. Stand at its north pole $p=e_{n+1}$ and read $f(x)=x_1+x_{n+1}$. The tangent space consists of vectors $v=(v_1,\ldots,v_n,0)$. Write $r=\|v\|$. A geodesic step with initial velocity $v$ ends at
$$
\exp_p(v)=\cos r\,p+\frac{\sin r}{r}v .
$$
Indeed the geodesic traces the unit circle in the plane of $p$ and $v$ with initial velocity $v$ and acceleration normal to the sphere. At $v=0$ its endpoint is $p$. For $0<r<1$ the formula gives
$$
f(\exp_p v)=f(p)+v_1+R(v),\qquad
R(v)=(\cos r-1)+\left(\frac{\sin r}{r}-1\right)v_1 .
$$

Here is the error term doing the work. Since $|v_1|\le r$, $|1-\cos r|\le r^2/2$ and $|r-\sin r|\le r^3/6$ (integrate $1-\cos t\le t^2/2$), we have
$$
\frac{|R(v)|}{\|v\|}\le \frac r2+\frac{r^2}{6}\le\frac{2r}{3}.
$$
For any $\varepsilon>0$, the punctured tangent ball of radius $\min(1,3\varepsilon/2)$ therefore maps under $|R|/\|v\|$ into $[0,\varepsilon)$. That is the neighborhood definition of the limit, with one zoom depth working in **all $n$ directions**. The differential is the linear functional $df_p(v)=v_1$. The exponential chart carries these tangent neighborhoods to neighborhoods on the curved sphere. [Sun, Qu and Wright, §II.A, sphere exponential map](https://www.columbia.edu/~jw2966/papers/SQW17b-IT.pdf#page=4)

There are two error estimates one might want on this sheet. The formula above controls the error of a **linear prediction at $p$**. For two still-compatible marks $x,y$ in a cell of geodesic diameter $h$, Cauchy–Schwarz gives $|f(x)-f(y)|\le\sqrt2\,\|x-y\|\le\sqrt2\,h$. This controls CODA's **answer gap within a reading**. Both estimates use distances, a chosen smooth question and an already real, round manifold. One can certify a requested tolerance with either inequality as appropriate. Deriving that manifold or making every limiting state available to the parties would require separate terms.

### Eight finite results a downstream argument can use

The first four results are the point/probe pairing (F1), translation and cancellation in a finite sum (F2), stabilization at a fixed frequency (F3), and the inverse-of-three thread (F4). Parts II–III gave their proofs and controls. Four more results explain how much of an analytic calculation can be carried by a finite sheet. [F1–F8 source map](../../../dag/derivations/08_finite_to_continuum/integration_2026-11-11/ids.json)

<a id="cochain-symmetry"></a>

**F5. Transport a cochain.** Suppose $d_1d_0x=0$ and the maps $p_i$ commute with both $d_i$. Evaluate at a supplied bottom point $z$ to get $p_2(0)=p_2d_1d_0z=d_1d_0p_0z=0$. If $d_1c=0$, then $d_1p_1c=p_2d_1c=0$. If $c=d_0x$, then $p_1c=d_0p_0x$. This proves preservation of cocycles and coboundaries. On the oriented triangle one may use edge values $(1,1,2)$ with defect $1+1-2=0$. Erasing only the third edge gives defect 2. It breaks the commutation used in the proof. [P31](paper_claim_ledger.md#p31)

<a id="enclosures"></a>

**F6. Enclose arithmetic.** From $l\le x\le h$ and $a\le y\le b$, adding endpoints gives $l+a\le x+y\le h+b$. If the lower bounds are nonnegative, multiplication gives $la\le xy\le hb$. A general signed product takes the least and greatest of the four endpoint products. For $[-2,1]$ and $[1,3]$ these are $-6$ and 3. The nonnegative shortcut would miss $-6$. Rounding a lower endpoint down and an upper endpoint up preserves enclosure. Rust uses rational bounds for named functions such as $\exp$ and $\log$ together with series and remainder estimates. The Lean source proves the enclosure algebra with integer denominators cleared. Each function still needs its own analytic remainder argument. [P32](paper_claim_ledger.md#p32)

<a id="defect"></a>

**F7. Enclose a discretization defect.** A reading $v_h$ and a proved budget $|x-v_h|\le Ch^p$ give the interval $[v_h-Ch^p,v_h+Ch^p]$. Intersecting two such intervals preserves $x$ when both enclose that *same* observable. For example, $[-1,1]$ encloses 0 and $[1,3]$ encloses 2. Their intersection $\{1\}$ encloses neither target. The square-readout calculation in Part V supplies one exact budget for one common observable. For any other observable the size of its remainder is a fresh mathematical question. [P33](paper_claim_ledger.md#p33) · [Square-readout budget](#square-budget)

<a id="extrapolation"></a>

**F8. Extrapolate a finite table.** Use the coordinate $z=L^{-p}$ at distinct positive lengths and ask for the interpolating polynomial at $z=0$. With $m$ exact samples, interpolation recovers a polynomial of degree less than $m$ by uniqueness. Its value at zero is a linear combination of the data, so every choice from interval-valued samples lies between the least and greatest corner extrapolants. Try lengths 1 and 2 for $g(L)=L^{-2}$ and fit in the coordinate $1/L$. The line through $(1,1)$ and $(1/2,1/4)$ meets zero at height $-1/2$. The actual limit is 0. The fit is exact at both observed lengths. A bound on the unobserved remainder or an established degree and power is what connects the fit to a limit. [P34](paper_claim_ledger.md#p34)

<a id="downstream"></a>

### Which downstream steps still need terms?

| Application | What can already be calculated | Where the continuum enters |
|---|---|---|
| Circle average and Haar integral | On the declared unit circle, translation invariance gives $I_k=e^{2\pi i k y} I_k$ for any shift $y$. At $k\ne0$ take $y=1/(2k)$ to get $I_k=0$. At $k=0$ normalization gives 1. Part II gives the same number at every finite stage above the frequency. Finite linearity gives the comparison for Laurent polynomials. | `circle_haar.lean` takes the unit circle, complex characters and normalized Haar measure from Mathlib. This is a proof on a declared analysis host. The DAG records OWE-48 as open for the reconstruction. [P35](paper_claim_ledger.md#p35) |
| Hilbert space | Truncate the vector $(1,1/2,1/3,\ldots)$ at $n$. Its squared tail is bounded by a telescoping sum of $1/(j(j-1))$ for $j>n$. Its $\ell^1$ tail from $n+1$ to $2n$ is at least $1/2$. The same finite vectors are Cauchy for one norm. | A Hilbert construction requires the scalar field, inner product, resulting uniformity, and the completion of that space. Assigning these to the parties' states requires a realization map. [P36](paper_claim_ledger.md#p36) |
| TFQM and continuum physics | Finite path sums, rational interval calculations, and finite spin-label counts have specified carriers. Compatible finite probability laws can support a measure on a supplied infinite configuration space under the terms of the measure construction. | Name the target histories or fields, the maps into that target, the topology or measure, and a convergence or error theorem for the observable. The finite recoupling and extrapolation examples leave physical scale and continuum dynamics open. [P37](paper_claim_ledger.md#p37) |

Return to the two marks. To recover a value at infinite resolution, specify what the question measures and show that compatible answers converge in its answer space. To recover a state for the parties, exhibit that state in the intersection of its reading fibres. The inverse of three gives the reader a fixed test for any proposed passage from the first conclusion to the second. [OWE-10 test](#owe-10) · [Claim ledger](paper_claim_ledger.md) · [Edition & revision summary](README.md)
