<!-- markdownlint-disable MD013 -->

# Fiber Descent and Observational Obstruction: Dynamics, Indefinite Geometry, and Computational Disposition

AuthorityEffect: None. GenesisEffect: None.

This note consolidates the set-theoretic fiber law, the indefinite-plane section, and the stop-bit fixtures. A report, a demand, a transformation, a section, a bilinear form, and a transition table are supplied. None of them is derived from primitive difference alone. The note does not add a calculus, and it does not close PO-023.

Canonical statements below are the declarations read in `fm/lean`. A matching name was not treated as a proof. `Aleph.QuotientDescent` is the zero-class report of a difference observer (`class_witness_iff`, `factors_iff_class_constant`); it is not the owner of the fiber law for an arbitrary supplied report. `JointReportStopping` forces a repeat of a joint report on a finite carrier. `StoppingDisclosure` prices a disclosure regret. Neither is the stop-bit obstruction.

## 1. Supplied distinctions, reports, and demands

Let \(X\), \(M\), and \(A\) be supplied, with a report \(p:X\to M\) and a demand \(N:X\to A\).

Report equivalence is
\[
x\sim_p y \iff p(x)=p(y).
\]
It is an equivalence because equality is. The report itself is extra data.

The obstruction, `Aleph.Obstruction.O`, is
\[
O_p^N(x,y) \iff p(x)=p(y)\land N(x)\ne N(y).
\]
`Factors p N` means some \(d:M\to A\) satisfies \(d(p(x))=N(x)\) for every \(x\in X\). `O_blocks_factors` says one such pair rules out every decoder.

Four readings stay separate.

1. A witnessed irreflexive relation is a relation plus a pair where it holds and a proof that it never holds at a point with itself. `directed_not_obstruction_relation` shows that the directed pair on `Bool` is witnessed and irreflexive and is not \(O\) for any report and demand.
2. A report identifies cases. Identification is \(p(x)=p(y)\), not a demand.
3. A demand is a requested answer \(N(x)\). Declaring it does not declare that \(p\) retains it.
4. An obstruction is a pair the report identifies and the demand separates. It is the failure of recovery, not the demand and not the report.

No spacetime, geometry, probability, norm, or external observer enters this section.

Realized reports are the quotient `RealizedReportFiber`. `realized_fiber_decode_iff` says a demand decodes on that quotient if and only if it is constant on report fibers. That decoder is not a total map on unrealized marks.

## 2. Fiber descent

Supply \(T:X\to X\). The transition demand is \(N_T=p\circ T\). A descended total map is a \(\bar T:M\to M\) with
\[
\bar T\circ p = p\circ T.
\]
The fiber law is
\[
p(x)=p(y)\implies p(T(x))=p(T(y)).
\]
Failure of the law at a pair is exactly \(O_p^{p\circ T}(x,y)\).

`Aleph.Discovery.TransformationDescent.Descends` is `Factors p (p∘T)`. `Adequate` is fiber constancy of that demand, which is `InstitutionalReasoning.FiberConstant`. `descends_implies_adequate` is one direction and does not use a section. `adequate_iff_quotient` is the realized-image form: an endomorphism of the quotient `Image p` exists if and only if the fiber law holds. The quotient map is `Quot.lift`. It does not choose a preimage and does not define \(\bar T\) off the image.

`exists_descent_iff_fiber_law` is the total-map form, with no inhabitedness hypothesis. The codomain of \(\bar T\) is \(M\), so the proof sends an unrealized mark to itself. On a realized mark it uses `Classical.choose` to pick a preimage. The axiom footprint of that declaration, as replayed by `hiddenToggle_descent_iff`, is `propext`, `Classical.choice`, and `Quot.sound`. A section, or the quotient form, avoids that choice. `WitnessedDifference.Descent.function_descends_iff_fiber_constant` is the section form: a supplied split \(s\) with \(p(s(m))=m\) for every \(m\) gives `FactorsThrough` if and only if the fiber law holds, by evaluating on \(s\).

Uniqueness has two layers.

On the image, `induced_unique_on_image` says any two total descended maps agree at every realized mark. `quotientStep_unique` says the quotient endomorphism is unique. Neither claim needs surjectivity.

On all of \(M\), write `UniqueDescent p T` for the statement that any two total maps satisfying the descent equation are equal. `descent_unique_iff` assumes the fiber law and states
\[
\mathrm{UniqueDescent}(p,T)
\iff
\text{\(p\) is surjective or \(M\) is a subsingleton}.
\]
The old manuscript said that uniqueness on all of \(M\) holds exactly when \(p\) is surjective. That biconditional is false.

`descent_unique_empty_unit`: if \(X=\varnothing\) and \(M\) is a singleton, there is one total self-map of \(M\), so descent is unique, but \(p\) is not surjective. `descent_not_unique_unrealized`: \(X\) a singleton, \(M=\mathrm{Bool}\), \(p\) constant `true`, and \(T=\mathrm{id}\) admit two descended maps, because the unrealized mark may be sent anywhere.

The direction "surjective implies unique" is the surjective branch of `descent_unique_iff`, and it is also `factor_unique_of_surjective`, which does not assume a section. The converse, "unique implies surjective", needs the fiber law and the further hypothesis that \(M\) is not a subsingleton. Those are the missing hypotheses. Without them the empty-source singleton is a counterexample.

A constructive quotient descent, a supplied section, and a classical extension are three constructions. The quotient descent defines the map on realized classes only. A supplied section defines a total map by evaluation and requires the section to hit every mark. The classical extension defines a total map on a possibly unrealized codomain by choice. Agreement of two extensions off the image is the subsingleton-or-surjective alternative above, not a consequence of the fiber law alone.

## 3. A selected representative is not descent

Supply a section \(i:M\to X\) with \(p\circ i=\mathrm{id}_M\). Set \(P=i\circ p\) and
\[
S_T=p\circ T\circ i.
\]
\(S_T\) exists because \(p\), \(T\), and \(i\) are supplied. Existence of \(S_T\) is not descent.

`section_factorization_iff` in `WitnessedDifference.Descent`, under `DecidableEq` of the output, says \(T\)'s demand equals that demand after \(P\) if and only if no obstruction pair exists. For the transition demand this is \(S_T\circ p=p\circ T\). `projected_commutes` is the same identity from `Adequate`. `section_factorization_all_sections` and `selected_independent_of_adequate` say that one section's factorization transfers to every section. The selected map is not a preferred descent.

For composable transformations,
\[
S_{UV}(m)=p(U(V(i(m)))),
\qquad
(S_U\circ S_V)(m)=p(U(P(V(i(m))))).
\]
`projected_comp` assumes only that \(U\) obeys the fiber law, and concludes \(S_U\circ S_V=S_{UV}\) for every \(V\) and every section. The inner map need not descend.

The converse needs a quantifier. If \(S_U\circ S_V=S_{UV}\) for every inner map \(V\), then \(U\) obeys the fiber law. Proof: the constant map \(V_x\) sends every point to a chosen \(x\), so the equality gives \(p(U(x))=p(U(i(p(x))))\). If \(p(x)=p(y)\), the right-hand sides agree, hence \(p(U(x))=p(U(y))\). This is `composition_all_inner_implies_adequate`. It was not found among the owners read; `projected_comp` states only the fiber-law direction.

Equality for one inner map does not force the fiber law. Section 4 records the counterexample.

A quotient can exist when no section exists. A section can exist when the descended map does not. Selecting one section does not make the selected map independent of that selection. Independence is the fiber law.

### 3.1 An inverse on attained codes need not extend to an allowed decoder

Section 2 separates a decoder on realized marks from a total map on \(M\). A second question appears when only some maps count as decoders. Nero [A0 v3, Section 5.2](https://doi.org/10.5281/zenodo.25503611) (Definitions 1.4 to 1.6 and Proposition 5.6) is a source for this distinction in the setting of reduced descriptions.

**Statement.** There are an injective encoding and a class of allowed maps such that the inverse on the attained codes is allowed and no allowed map on the full code space extends it.

**Holds on (terms).** Two states `left` and `right`; codes \(\{0,1,2\}\) with \(0\) next to \(1\) and \(1\) next to \(2\); encoding `left` \(\mapsto0\), `right` \(\mapsto2\); allowed maps send neighbouring codes to equal states.

**Discharges / extends.** Adds an allowed class to the unrealized-mark discussion of section 2.

**Counterexamples / excluded scope.**

- countermodel: the attained codes \(0\) and \(2\) are not neighbours, so the inverse is allowed on them. A total allowed map is constant on the path \(0,1,2\) and cannot send \(0\) and \(2\) to different states.
- obstructs: inferring an allowed decoder on the code space from injectivity of the encoding and an allowed inverse on its image.
- Without the neighbour condition two total decoders exist. The failure therefore comes from the allowed class, not from a fiber collision.

**Lean / Rust / receipt pointers.** Not in Lean. `code/reduced_description_boundaries.py` enumerates all eight total maps.

### 3.2 A one-step kernel does not give Markov closure

A stochastic reduction needs one more supplied term, the preparation of the upper states. Nero's [microdynamics v5](https://doi.org/10.5281/zenodo.25500375) is the pointer for the stochastic setting; only its public record was consulted. Let \(\mu\) be a probability on \(X\) with every reported value occurring. The one-step kernel is
\[
K_\mu(m,m')=\mu\bigl(p(T(x))=m'\mid p(x)=m\bigr).
\]
Markov closure is a separate statement about the whole reported process \(p(x),p(T(x)),p(T^2(x)),\dots\) started from \(\mu\).

**Statement.** Take the maps of section 4 with \(p(a,b)=a\), a fair reported bit, and an independent hidden bit equal to \(1\) with probability \(\theta\).

1. For \(T_2(a,b)=(a\oplus b,b)\) the kernel flips the report with probability \(\theta\), at the first step and at the second. Two steps return the report to its start with probability one. For \(0<\theta<1\) the kernel composed with itself is different, so the reported process is not Markov.
2. At \(\theta\in\{0,1\}\) the kernel is deterministic and the process is Markov, while the fiber law still fails for \(T_2\).
3. If \(T\) obeys the fiber law, then \(K_\mu\) is deterministic, does not depend on \(\mu\), and composes.

**Holds on (terms).** The carriers, report and maps of section 4, and the preparation \(\mu\) as a supplied term.

**Discharges / extends.** Extends the fiber law of section 2 to prepared reports. Item 3 follows because \(p\circ T=\bar T\circ p\) on realized marks, hence \(p\circ T^n=\bar T^n\circ p\).

**Counterexamples / excluded scope.**

- countermodel: \(T_2\) with \(\theta=1/2\). Its one-step kernel is the same at both steps, and its two-step law is the identity.
- obstructs: inferring a Markov process from a well-defined one-step kernel, even one that does not change with time.
- countermodel: \(T_2\) with \(\theta=0\).
- obstructs: inferring the fiber law on \(X\) from a deterministic kernel. The preparation may put no weight on the state that separates.
- Different \(\theta\) give different kernels for the same \(T\) and \(p\), so "the reduced kernel" needs its preparation stated.

**Lean / Rust / receipt pointers.** The obstruction pair for \(T_2\) is `hiddenLeak_obstruction`. The kernel statements are not in Lean. `code/reduced_description_boundaries.py` computes them in exact fractions at sampled values of \(\theta\), and the general case is the calculation above.

## 4. Four finite dynamical countermodels

Throughout,
\[
X=\mathbb B^2,\qquad M=\mathbb B,\qquad p(a,b)=a,\qquad i(a)=(a,0).
\]
The four sections of \(p\) are the maps \(i_s(a)=(a,s(a))\) for \(s:\mathbb B\to\mathbb B\). There are four, because \(s\) is arbitrary.

The transformations are
\[
\begin{align*}
T_1(a,b)&=(a,\neg b),\\
T_2(a,b)&=(a\oplus b,b),\\
T_3(a,b)&=(\neg a,b),\\
T_4(a,b)&=(b,\neg a).
\end{align*}
\]

Truth tables, in order \((0,0),\ (0,1),\ (1,0),\ (1,1)\):

| | \((0,0)\) | \((0,1)\) | \((1,0)\) | \((1,1)\) |
| --- | --- | --- | --- | --- |
| \(T_1\) | \((0,1)\) | \((0,0)\) | \((1,1)\) | \((1,0)\) |
| \(T_2\) | \((0,0)\) | \((1,1)\) | \((1,0)\) | \((0,1)\) |
| \(T_3\) | \((1,0)\) | \((1,1)\) | \((0,0)\) | \((0,1)\) |
| \(T_4\) | \((0,1)\) | \((1,1)\) | \((0,0)\) | \((1,0)\) |

\(T_1\) preserves the reported bit, so the fiber law holds and \(S_{T_1}=\mathrm{id}\). The selected point leaves the section: \(T_1(i(a))=(a,1)\ne(a,0)=P(T_1(i(a)))\). `hiddenLeak_obstruction` is the pair \((0,0),\ (0,1)\) for \(T_2\), and `O_blocks_factors` refuses a descended map. The standard section is fixed by \(T_2\), and \(S_{T_2}=\mathrm{id}\). \(T_3\) flips the reported bit, fixes the section image, and has \(S_{T_3}(a)=\neg a\).

For \(T_4\), \(T_4(i(a))=T_4(a,0)=(0,\neg a)\), so
\[
S_{T_4}(a)=0.
\]
Then \(T_4^2(a,b)=(\neg a,\neg b)\), and
\[
S_{T_4^2}(a)=\neg a.
\]
Hence \(S_{T_4}\circ S_{T_4}\) is the constant \(0\), which is not \(S_{T_4^2}\). They differ at \(0\). Also \(T_4(0,0)=(0,1)\) and \(T_4(0,1)=(1,1)\) are the same fiber with two reported images, so \(T_4\) does not descend. `quarterTurn_selected_constant`, `quarterTurn_square_selected`, and `quarterTurn_selected_not_compose` are these three identities.

\(T_2^2=\mathrm{id}\) and \(S_{T_2}=\mathrm{id}\), so \(S_{T_2^2}=S_{T_2}\circ S_{T_2}\) on this section, while \(T_2\) still fails the fiber law. One composite is not the converse of `projected_comp`.

The six readings on this section are:

| | escape somewhere | descent fails | \(S\ne\mathrm{id}\) | \(S_{T^2}\ne S\circ S\) | section image invariant | report residual zero |
| --- | --- | --- | --- | --- | --- | --- |
| \(T_1\) | yes | no | no | no | no | yes |
| \(T_2\) | no | yes | no | no | yes | yes |
| \(T_3\) | no | no | yes | no | yes | yes |
| \(T_4\) | yes, at \(0\) only | yes | yes | yes | no | yes |

Escape somewhere is the negation of invariance of the whole section image, for this quantifier. They are still different sentences: \(T_4\) escapes at one mark and not the other. Observational zero is not literal equality. For any \(T\) and any section of \(p\),
\[
p(T(i(m)))=p(P(T(i(m)))),
\]
because \(p\circ P=p\). The reported residual of a section escape is identically zero even when \(T(i(m))\ne P(T(i(m)))\), as \(T_1\) shows. The four maps do not separate all \(64\) boolean combinations of the six readings. That independence is not claimed.

There are \(4^4=256\) self-maps of \(X\) and \(2^2=4\) maps \(\mathbb B\to\mathbb B\). Exhaustive comparison gives: the fiber law holds if and only if a descended Boolean map exists; when it holds, exactly one such map exists, and all four sections select it; and \(S_U\circ S_V=S_{UV}\) for every \(V\), relative to \(i\), if and only if \(U\) obeys the fiber law. The descent count on this carrier is \(64\).

## 5. Indefinite geometry and horizontal representatives

Only here add a vector space and a symmetric bilinear form. On \(V=\mathbb Q^2\),
\[
B((x,y),(u,v))=xu-yv.
\]
Let \(L_0=\mathrm{span}(1,1)\) and \(L_1=\mathrm{span}(1,0)\).

Expansion, for every rational pair, gives
\[
B((x,y),(1,1))=x-y.
\]
Thus \(L_0^\perp=L_0\), so
\[
L_0\cap L_0^\perp=L_0,\qquad L_0+L_0^\perp=L_0\ne V,
\]
and \(V\ne L_0\oplus L_0^\perp\). The witness that the sum is proper is \((1,0)\). The witness that the intersection is not \(\{0\}\) is \((1,1)\).

The same expansion against \((1,0)\) gives \(B((x,y),(1,0))=x\), so \(L_1^\perp=\mathrm{span}(0,1)\). Then \(L_1\cap L_1^\perp=\{0\}\) and \(L_1+L_1^\perp=V\), hence \(V=L_1\oplus L_1^\perp\).

The null-line quotient report is \(p_0(x,y)=x-y\), with kernel \(L_0\). The linear section \(i_0(t)=(t,0)\) satisfies \(p_0(i_0(t))=t\). It is not horizontal for \(t\ne 0\), because \(B(i_0(t),(1,1))=t\). If \(z\in L_0^\perp\), then \(p_0(z)=0\). No section with values in \(L_0^\perp\) recovers a nonzero quotient coordinate. The quotient exists, an ordinary linear section exists, and an orthogonal horizontal section does not.

The non-null comparison is \(p_1(x,y)=y\) and \(i_1(t)=(0,t)\). Then \(p_1(i_1(t))=t\) and \(B(i_1(t),(1,0))=0\), so this section is horizontal.

`FiberDescentExamples` proves the same coordinate identities on \(\mathbb Z^2\): `null_form_eq_report`, `nullSection_recovers`, `no_orthogonal_null_section`, `null_sum_misses_axis`, `nonnullSection_horizontal`, and `axis_splits`. That file is the integer specialization of this rational calculation. It is not a second form. No owner of \(B((x,y),(u,v))=xu-yv\) was found in the Aleph modules or in `fm/lean/Math/ProjectionObstruction`.

The Python box \(-8\le x,y\le 8\) replays these identities on \(17^2\) points and on the \(17\) section samples. A finite box is not a proof for every rational vector. The proof is the expansion above.

Boundary. This plane is not DeWitt superspace, not a space of \(3\)-geometries, and not a gravitational gauge fixing. Source `021` at `50633c1e5bf1e8f16f48290dcf4a71a13d49c581` treats an indefinite supermetric as a reason a quotient of \(3\)-geometries need not supply a horizontal section. That reading needs the geometric setting and the functional analysis that the source's missing Regge script was supposed to witness. `code/regge_gauge_quotient.py` is not on origin/main in that source folder. The script was not reconstructed. Paper 090's Regge section is a different calculation, and its cosine-law row remains marked as requiring correction. The superspace claim is not a theorem of paper 090 and not a theorem of this note.

## 6. Computational dispositions and the stop bit

The carrier is four deterministic write-only machines. Control states are finite. The tape at step \(n\) is a finite string of length at most \(n\). `HALT-ACCEPT` and `HALT-REJECT` are absorbing. No completed infinite tape is an object of the model.

| Machine | Transition | Disposition | Stop bit at every tested horizon |
| --- | --- | --- | --- |
| \(b_c\) | \(q_0\mapsto\) write `7`, `HALT-ACCEPT` | Completed | \(1\) |
| \(b_r\) | \(q_0\mapsto\) `HALT-REJECT` | Refused | \(1\) |
| \(b_z\) | \(q_0\mapsto q_1\mapsto q_0\), no write | Cyclic | \(0\) |
| \(b_p\) | \(q\mapsto\) write `1`, \(q\) | Productive | \(0\) |

Let \(D\) be the disposition map into \(\{\mathrm{Completed},\mathrm{Refused},\mathrm{Cyclic},\mathrm{Productive}\}\), and let \(h\) be the stop bit of section 8 at a horizon large enough for the two halting traces. Then
\[
h(b_c)=h(b_r)=1,\qquad D(b_c)\ne D(b_r),
\]
\[
h(b_z)=h(b_p)=0,\qquad D(b_z)\ne D(b_p).
\]
Each pair is an instance of `Aleph.Obstruction.O`. `O_blocks_factors` gives
\[
\nexists\, d:\mathbb B\to A,\qquad D=d\circ h.
\]
There is no separate computation-obstruction theorem. `stop_bit_obstruction` is the pigeonhole form: every report \(\mathrm{Fin}(n+1)\to\mathrm{Fin}\, n\) obstructs every injective demand. `one_bit_side_insufficient` is the three-element refusal of one extra bit. The machine collision is the concrete pair, not a new principle.

The Lean type `Disposition` with `stopBit` and `id` is only that abstract pair of collisions. `stopBit_blocked` applies `O_blocks_factors`. Defining the four labels does not mechanize the transition tables. The tables are the Python simulator.

On this carrier, `Refused` is the absorbing state `HALT-REJECT`. The PO-022 calculus keeps a non-absorbing refusal distinct from absorption. That distinction is not collapsed here, and it is not decided here.

## 7. Minimal sufficient reports

A report \(r\) is sufficient for \(D\) when
\[
r(x)=r(y)\implies D(x)=D(y).
\]
`sufficient_iff_refines` says this is `FiberConstant r D`, which is `Refines r D`: \(r\) is at least as fine as \(D\). The old sentence, that a sufficient report must be constant on each answer class, is the opposite inclusion. It is false.

`sufficient_not_constant_within_answer_classes`: the identity report on \(\mathrm{Fin}\, 3\) is sufficient for the demand \((0,0,1)\) and separates two points in the same answer class. The same shape is `sufficient_need_not_match_answer_kernel`. On the five runs \(\{b_c,b_r,b_z,b_p,b_{\mathrm{silent}}\}\), the identity report is sufficient and is strictly finer than \(D\), because \(b_z\) and the silent cycle are both Cyclic.

A minimally sufficient report has the same kernel as the demand:
\[
r(x)=r(y)\iff D(x)=D(y).
\]
That is `minimally_sufficient_iff_kernel_eq`. The disposition tag is minimally sufficient on the four-machine fixture because the four answers are distinct and the tag separates them. Minimality is kernel equality, not constancy inside an answer class.

Every sufficient report of the four-machine fixture has at least four realized values. The comparison class is all maps from that four-element set into a set of size at most \(3\). There are \(1+16+81=98\) such maps, and none is sufficient. `four_values_need_more_than_three` is the same lower bound by `stop_bit_obstruction` for reports into \(\mathrm{Fin}\, 3\). An unrestricted sufficient encoding of this fixture therefore needs at least two fixed-width binary bits. One tag is
\[
\mathrm{Completed}=00,\ 
\mathrm{Refused}=01,\ 
\mathrm{Cyclic}=10,\ 
\mathrm{Productive}=11.
\]
The identity report is also sufficient. On the four primary machines it is minimally sufficient as well, because four distinct answers leave no room to split a class. The overrefined example needs either a repeated answer, as in \(\mathrm{Fin}\, 3\), or a larger carrier, as with the silent cycle.

This is an encoding result. It does not produce an algorithm that discovers \(D\).

The following are different:

- Encoding capacity: how many values a sufficient report on this fixture must realize.
- Existence of a sufficient report: the disposition tag exists because \(D\) was supplied.
- Discoverability: no search procedure is constructed.
- Acquisition cost: the witness that justifies a label, priced in section 8.
- Verification cost: replaying a supplied trace, which is not the cost of finding the trace.

## 8. Stage-relative observation is not eventual halting

For a machine \(b\) and a stage \(n\ge 0\),
\[
h_n(b)=
\begin{cases}
1 & \text{if \(b\) has entered a halting state by step \(n\)},\\
0 & \text{otherwise}.
\end{cases}
\]
`stopping_observation` and `horizon_stop_bit` compute \(h_n\). They do not compute an eventual-halting predicate. The depth-\(64\) replays instantiate \(h_{64}\) and the stage-relative tape bound. They do not, by themselves, quantify over every \(n\).

Witnesses that keep the four labels past the tested horizon:

- Completed: the step-\(1\) trace \(q_0\mapsto\) write `7`, `HALT-ACCEPT`, after which the halting state is absorbing.
- Refused: the step-\(1\) trace \(q_0\mapsto\) `HALT-REJECT`, then absorption.
- Cyclic: at steps \(0,2,4,\ldots\) the configuration is \(q_0\) with an empty tape; at the odd steps it is \(q_1\) with an empty tape. The transition is deterministic, so the period-\(2\) repeat persists, and no halting state is entered. The cycle witness costs \(2\) steps and sees \(2\) configurations.
- Productive: induction on the declared transition. At step \(0\) the state is \(q\) and the tape is empty. If step \(n\) is state \(q\) with tape length \(n\), the transition writes one mark and stays at \(q\), so step \(n+1\) is state \(q\) with tape length \(n+1\). Therefore
  \[
  \mathrm{state}(n)=q,\qquad \mathrm{length}(\mathrm{output}(n))=n
  \]
  for every \(n\ge 0\). The run never halts, and the output grows by one mark per step. `productive_invariant` is this induction on the stage record `(state, tapeLength)`. A depth-\(64\) replay illustrates it and does not replace it.

Negative control. Let \(b_{\mathrm{delayed}}\) be \(q_0\mapsto q_1\mapsto q_2\mapsto q_3\mapsto\mathrm{HALT\text{-}ACCEPT}\), with no writes. Then \(h_2(b_{\mathrm{delayed}})=0\) and \(h_4(b_{\mathrm{delayed}})=1\). A zero at a finite horizon does not prove that the machine never halts. `delayed_not_halted_at_two` and `delayed_halted_at_four` are the same two stages on the separate stage record. The machine is not one of the four primary fixtures.

The one-state silent cycle \(q\mapsto q\), with no write, has state trace constant \(q\), the same trace as \(b_p\), and tape length \(0\) at every stage. `silent_invariant` and `silent_tape_differs` separate the tape lengths for every \(n\ne 0\). A report that reads only the control-state trace does not separate this pair, so state-trace reporting is not a repair for the disposition demand. The load-bearing distinction in the productive witness is the tape growth.

Nothing here extends that pair to every definition of productivity, and nothing here proves that non-halting fails to be recursively enumerable. PO-023 remains open: embedding into the finite-presentation calculus, preservation of transitions and predicates, effectivity of the encoding, and representation of the horizon are not discharged. A typed refusal is not a halting oracle. The historical J011 receipt is not re-run.

## 9. Synthesis

| Layer | Supplied terms | Question |
| --- | --- | --- |
| Report | Carrier and report | Which cases are identified? |
| Demand | Requested distinction | What must be recoverable? |
| Dynamics | Transformation | Does the report support a descended step? |
| Section | Representative selection | Does the selected representative preserve the step? |
| Geometry | Linear and bilinear structure | Does an orthogonal horizontal section exist? |
| Computation | Transition rules and stage-relative records | Which operational dispositions remain distinguishable? |
| Capacity | Finite report values | How many distinctions must a sufficient report retain? |

The shared pattern is an obstruction: the supplied report identifies a pair that the supplied demand separates, so the demand does not factor through the report. Orthogonal splitting, productivity, transformation descent, and encoding capacity are not the same theorem. Each one has its own terms. A selected representative has no physical or computational authority beyond the equations it satisfies.

The historical J011 candidate (`pdProj_surjective`, `pdProj_eq_iff_zeroRel`, `mini_section_not_unique`, `mini_split_not_from_fiberPD`, `mini_factor_iff`, `mini_unique_tbar_iff`, `mini_four`, footprint `{propext, Quot.sound}`) remains a local receipt at the pinned pre-retirement revision. It is not an origin/main close. Its uniqueness wording is not adopted; section 2 is.
