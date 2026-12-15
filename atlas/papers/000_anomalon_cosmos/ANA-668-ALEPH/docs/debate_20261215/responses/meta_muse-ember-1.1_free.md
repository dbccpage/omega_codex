1. Strongest proposed compression, and the derivation that got there.

Conditional construction $C^*$. Assume, in the supplied metatheory only: presented cases, readouts with equality/disequality, composition, pairing, a repertoire $L$ of admitted reports, a demand family $F$. A state is an identification/report $p$ relative to $F$. One move only: replace $p$ by a comparable $p'$. $p'$ preserves $p$ iff $p(a)\ne p(b)\Rightarrow p'(a)\ne p'(b)$, i.e. $K_{p'}\subseteq K_p$. Lift: refine to meet $F$ while preserving $p$. Forget: coarsen by dropping distinctions not required by $F$, or drop a demand. Admission is $p'\in L$; demand is $F$. They are gates on the move, not two operations. Lift/forget are opposite directions on one refinement order, relative to which side is held fixed.

Derivation. Ship stripped: presented are clock readings (year/hour as distinct readings, not a quantitative physical clock), sandwich states (moldy/fresh, qualitative), comparisons between readings, and comparison of comparisons: clock mismatch aligns with sandwich mismatch. No container, metric, gravitation, global clock, or ambient space is needed to state a witnessed mismatch. Justified: at least two readings, equality/disequality, a pair identified by one reading and separated by another, alignment of mismatches. Optional descriptions: four-dimensional spacetime, gravitation. Smuggled if installed: a persisting subject-bearer ("the ship ages"), re-identification of departure/arrival stages as the same ship, and an external witness who already has both comparisons presented together. Subject-predicate grammar is too rich for compression: it installs bearer $+$ predicate and hides the identification work $p_{\text{ship}}$ and readout work $q_{\text{clock}}$ inside the subject.

Collision gives the same shape. For supplied $p,q$, $O(p,q)(a,b)$ iff $p(a)=p(b)$ and $q(a)\ne q(b)$. If witnessed, no decoder $d$ satisfies $q=d\circ p$: $p(a)=p(b)$ would force $q(a)=d(p(a))=d(p(b))=q(b)$. Repair in the metatheory is refinement $s=(p,q)$, preserving $p$ and recovering $q$. Path-parent is isomorphic (Section 4). The lift-ledger blurb—projection after a step recovers the coarse state on a supported subspace—is the same preservation condition, as a contract blurb only, not a theorem. Stable partition generalizes $F$ to $\{O\circ w:w\in G^*\}$. Hence $C^*$: one identification-change, two predicates (admitted? demanded?), direction read as lift or forget.

2. Strongest rival construction or impossibility.

Rival $R^*$: admission is primitive and independent; transformation-first stable construction is primitive. Pairing is not free. $C^*$ conflates metatheoretic existence of $(p,q)$ with admitted existence in $L$.

Smallest separating counterexample to $C^*$ without admission: cases $\{a,b\}$, $p(a)=p(b)=0$, $q(a)=0,q(b)=1$, $L=\{p\}$. Demand $q$ is present, $(a,b)$ obstructs the sole member of $L$, so $L$ is certified empty of repairs. Metatheoretic $s=(p,q)$ exists as a pair of supplied functions but $s\notin L$ by stipulation. $C^*$ predicts repair by re-reading; $R^*$ correctly requires an extension $B$ admitted into $L$. $A\lor(\neg A\land B)$ does not supply $B$.

Second separation: single current demand vs stable demand. Cases $\{x,y,u,v\}$, total $w$ with $w(x)=u,w(y)=v$, $O(u)\ne O(v)$, $O(x)=O(y)$. Let $p=q=O$ currently. Then $O(p,q)$ is empty, yet stable demand separates $x,y$ because $O(w(x))\ne O(w(y))$. $(p,q)$ does not repair stable obstruction; $\sim$ defined by $\forall w\in G^*\,O(w(x))=O(w(y))$ does, conditionally. So $C^*$ with one $q$ is insufficient when $F=\{O\circ w\}$.

Impossibility for primitive-free unity: remove equality/witness and $O$ is undefined; with $O$ constant and total operations, $\sim$ is total and no lift is compelled. Remove composition and decoder impossibility is unstatable. Remove refinement order and lift vs forget are indistinguishable. Remove $L$ and certified emptiness collapses into search failure. $C^*$ therefore cannot be had without presupposing domains/cases, maps/readouts, identity/equality, order, and witness. That is a conditional construction, not a foundation.

Ultimate compression: strongest constructive form is demand-indexed: for fixed $(M,L,F)$ closed under pairing in $L$, $K_F=\bigcap_{q\in F}K_q$ is coarsest preserving $F$; for stable $F$, $\sim$ is canonical given $(X,O,G)$. Strongest against: vary $F$ and optima become incomparable; $F=\varnothing$ gives total identification, $F=$ all readouts gives discrete identity. No absolute length: four cases below give image sizes $2$ for $p$, $3$ for $s$, carrier $4$; shorter/longer depends on what is counted. Without a fixed $F$, universal collection, and privileged comparison, "ultimate" is either trivial or indexed. Naming a limit, quotient, or normal form does not settle this.

3. Primitive commitments that survive, and why.

Surviving, each by removal counterexample:

- Presented multiplicity with at least two cases: without a pair, $O$ is vacuous.
- Readout equality/disequality: without it $O$, $K_p$, $\sim$ are undefined. Bare witnessed irreflexive distinction does not suffice (Section 5).
- Demand family $F$: without it no refinement is compelled; idle pairing is not lift.
- Admission/repertoire $L$: without it metatheoretic repair is confused with admitted repair; certified emptiness has no meaning.
- Preservation/refinement order: without it a "repair" may collapse $p$-distinctions and trivially meet $q$ by replacement.
- Composition/decoder notion: without it obstruction is a pair, not an impossibility theorem.
- Pairing/closure operation to form $(p,q)$ or $\sim$: without it repair existence in the metatheory fails; if unadmitted, cost is externalized—a hidden decoder is not compression.

Artifacts/optional: subject-bearers, ambient container/spacetime, carrier size as length, chosen representatives, absolute length measure, scale-step-by-one from the lift-ledger blurb, derivation of equivalence from distinction. Equivalence is installed/checked: kernels are equivalences by equality in the metatheory; the supplied checker rejects non-reflexive/symmetric/transitive comparisons by host code, status at most `FINITELY CHECKED` for finite checks. That rejection is not a derivation.

Representation vs transformation cannot be identified without loss. Counterexample pair: (i) $O$ constant, $G=\{\text{swap }a,b\}$: transformations nontrivial, all $O$-representations constant. (ii) $G=\{\mathrm{id}\}$, $O$ separates $a,b$: representations separate, transformations trivial. Neither determines the other. Admission vs demand likewise: Section 2 gives demand without admission; admission without demand is idle pairing when $q$ is constant and $p$ already separates. Cost ledger: 7 retained assumptions above; reconstruction must still supply decoder composition, parent/flatten functions, and quantification over $G^*$; interpretation must stipulate which side is held fixed to call a move lift or forget.

4. Connection to the collision and to one different existing example (path-parent or a named normal form).

Collision: $p$ identifies $a,b$, $q$ separates them; any $d$ with $q=d\circ p$ forces $q(a)=q(b)$, contradiction.

Path-parent: $p=\text{flatten}$, $q=\text{parent}$. $p([A,\text{"B.C"}])=p([A,B,C])=\text{"A.B.C"}$, but $q$ gives $A$ vs $A.B$. Any function of the flat string alone returns one parent answer; decoder impossibility proof is identical. Repair: boundary-retaining report $s_{\text{list}}$ (the list itself). Flattening $s_{\text{list}}$ recovers $p$ (preservation, same shape as the lift-ledger blurb's projection-recovers-coarse on support, conditional on that blurb's presupposed support), and parent is recoverable from $s_{\text{list}}$. Shared expressive requirements, without Lean constructors as primitive: presented items, two readings, equality/disequality, witnessed pair, decoder/composition to state impossibility, refinement preserving the first reading while meeting the second.

New distinction forcing growth: stable demand over words, e.g. parent/observation after arbitrary appends or $O\circ w$ for all $w\in G^*$. Section 2's $x,y,u,v$ case shows one current $q$ insufficient; language must grow from $(p,q)$ to $(p,G^*,O)$. Earlier distinction erased by that growth: $p$ vs $q$ as heterogeneous kinds—both become members of one demand family $\{O\circ w\}$ (empty word included); likewise lift vs closure-under-transformations collapses into stable refinement. The draft `nf.derivation.pdnf` seat (routes defects, at rest) and `nf.ddc.lift_ledger` seat (in motion, scale index by one) are contract blurbs on record, not theorems; they corroborate shape only.

5. Smallest unresolved obstruction.

Admission of the first separating readout/pairing. Smallest case: $\{a,b\}$, $p$ constant, $q$ separates, $L=\{p\}$. Internal data $(p,q,O)$ are identical whether pairing is admitted or not; no derivation from $O$ decides R1 (repair inside $L$) vs R2 (admit extension). Certified emptiness quantifies over $L$ already given; incomplete search does not. $A\lor(\neg A\land B)$ is a reformulation, not proof two rules are necessary and not a supply of $B$.

Companion failure: bare irreflexive distinction does not yield equivalence. On $\{1,2,3\}$ let $D$ hold only for $(1,2),(2,1)$. Complement $\sim=\neg D$ (with reflexivity) has $1\sim3$ and $3\sim2$ but not $1\sim2$; transitivity fails. Kernels, $K^*$, $\sim$, and the checker need equivalence; it must be installed via readout equality or checked, not derived from distinction alone. Origin of first contrast remains open: $O$ constant, $G$ total $\Rightarrow$ every pair agrees under $\sim$.

6. One worked reconstruction: assumed, recovered, erased.

Assumed (conditional): cases $a,b,c,d$; $p,q$ as tabled ($a:0,0$; $b:0,1$; $c:0,1$; $d:1,0$); equality; pairing; $s=(p,q)\in L$; decoder composition.

Recovered: $O(p,q)(a,b)$ witnessed, so no $d$ with $q=d\circ p$ (proof above). $s(a)=(0,0),s(b)=(0,1),s(c)=(0,1),s(d)=(1,0)$. $s$ preserves $p$: first component separates $d$ from others exactly as $p$ does. $s$ recovers $q$: second projection. $s$ identifies $b$ with $c$. Image size $3$, carrier size $4$: repair need not expand carrier and may identify cases; the historical cardinality claim is false by exhibition. $K^*=K_p\cap K_q$ is coarsest preserving both, in a metatheory already having kernels/intersection—conditional, not forced.

Erased: distinction between adding cases and refining identification; distinction between lift (build $s$) and forget (identify $b,c$) as separate operations—same move refines $a/b$ and coarsens $b/c$ relative to carrier identity. Not erased: admission of pairing, equality, preservation.

7. One adversarial counterexample.

Against $C^*$ as unconditional unity: Section 2 repertoire case. $X=\{a,b\}$, $p\equiv0$, $q(a)=0,q(b)=1$, $L=\{p\}$. Certified impossibility inside $L$: the sole member obstructs via $(a,b)$; hence $\forall r\in L$, $r$ obstructs. No decoder for $p$ (proof), no admitted repair (singleton quantification). $C^*$'s metatheoretic $s=(p,q)$ is exactly the hidden cost: pairing admitted in the metatheory, absent in $L$. Single-move language therefore fails as stated; admission and demand are separable gates, and extension $B$ must be exhibited, not written into a disjunction.

8. Self-attack.

$C^*$ presupposes cases, functions, equality, pairing, repertoire, and order—the very items compression was to audit. Calling lift/forget "one move" is verbal unless the held-fixed side is privileged; refining while preserving $p$ is not symmetric to coarsening while preserving $q$ for multi-demand $F$. Ship stripping still smuggles presentation-together of comparisons and ship re-identification. Path-parent imports list/boundary structure from the supplied example; it is a reconstruction test, not a derivation of lists. Lift-ledger/pdnf blurbs are draft contracts; using projection-recovery as evidence risks circularity. Finite checks are `FINITELY CHECKED`, not $\forall w\in G^*$ proofs for infinite $G^*$. Equivalence is checker/metatheory-installed. Demand-indexed optimality is not ultimate compression. A second investigator can reject the metatheory wholesale and keep only: witnessed obstruction, decoder impossibility given composition, and the two counterexamples. That residue survives this attack; $C^*$ as foundation does not. On the host-boundary record: the recorded sentence is given no denotation there, no constructor is entered, and a later `MODEL_REPLY` marking residue `EMPTY` is not a host check; nothing here derives a mark from that sentence.

9. Status of each claim: proof, conditional construction, counterexample, conjecture, or failed investigation.

- Proof (conditional on supplied equality/composition): decoder impossibility from a witnessed $O(p,q)$ pair; same for flatten/parent.
- Proof by exhibition (conditional on table): $s=(p,q)$ preserves $p$, recovers $q$, identifies $b,c$; image $3<$ carrier $4$.
- Proof in supplied metatheory: $K^*=K_p\cap K_q$ coarsest preserving both, given kernels/intersection; $\sim$ is an equivalence and coarsest stable partition, given $(X,O,G)$ total.
- Conditional construction: $C^*$ single refinement move with admission/demand gates, given pairing, $L$, $F$, preservation order; demand-indexed coarsest refinement; stable repair $\sim$.
- Counterexample: cardinality-shrink claim false (four cases); $C^*$ without admission fails ($L=\{p\}$, two cases); single current $q$ insufficient for stable demand ($x,y,u,v$); bare irreflexive distinction $\not\Rightarrow$ equivalence (three cases); representation $=$ transformation false (constant $O$ + swap; identity $G$ + separating $O$); admission $=$ demand false (demand without admission above; idle admission with constant $q$).
- Conjecture: demand-indexed relative compression is the maximal coherent form; absolute ultimate compression without fixed $F$, universal collection, absolute length, or privileged comparison is incoherent. Argument given, not proof.
- Failed investigation: deriving equivalence or first contrast from bare distinction/constant $O$; deriving lift/forget unity without cases, maps, equality, order, witness; proving R1/R2 necessity (reformulation only); deriving any mark from the recorded sentence on the host-boundary record.