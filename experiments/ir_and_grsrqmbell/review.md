# Two ships and the Aleph IR ledger

With exact deterministic reunion and every partner history possible, each
ship in the $Q_8$ example needs eight messages. A coordinator who already
has both histories needs 3, 5, or 8 messages, according to the controls.
The independent lower bound follows from row and column equivalence. The
spinorial model gives an exact application of that argument and of
standard interferometry. The sprint supports a repository research
report. The novelty audit does not support a standalone discovery submission.

The [historical discussion](ir_discussion_v001.md) retains the
[primitive relay](ir_discussion_v001.md#part-1--sprint-1-three-model-research-relay-rounds-15),
[arithmetic relay](ir_discussion_v001.md#part-2--sprint-2-arithmetic-as-an-obstruction-to-forgetting-rounds-610),
[polynomial-context argument](ir_discussion_v001.md#general-theorem-the-least-compositional-semantic-memory-of-an-arbitrary-finite-algebra),
[Lift-Receipt proof](ir_discussion_v001.md#theorem-the-lift-receipt-theorem)
and [physics continuation](ir_discussion_v001.md#part-4--novelty-audit--relativistic-quantum--dirac-compatibility-investigation).
The [previous review](https://github.com/dbccpage/omega_codex/blob/62ffb7738c6aba56a12df6ef33000fb9eb080625/experiments/ir_and_grsrqmbell/review.md)
retains the extended synthesis at the base revision.

## Two-ship theorem

**TS-01 — LEAN_VERIFIED / ESTABLISHED.** Let $F:A\times B\times K\to Y$.
Each party independently encodes its input before the decoder learns
the control $k\in K$. All input pairs are possible. The cost is the
number of realized messages, separately for each party or for a
coordinator who already has the pair. The optima are

$$
\begin{aligned}
M_A &= \bigl|\{(b,k)\mapsto F(a,b,k):a\in A\}\bigr|,\\
M_B &= \bigl|\{(a,k)\mapsto F(a,b,k):b\in B\}\bigr|,\\
J &= \bigl|\{k\mapsto F(a,b,k):(a,b)\in A\times B\}\bigr|.
\end{aligned}
$$

If two A messages coincide, keeping B and $k$ fixed forces the A rows
to agree. The same argument holds for B columns. To attain both bounds
simultaneously, send the row and column as canonical messages. Choose
any representative $b$ of the received column and evaluate the received
row at $(b,k)$. Column equality makes the result independent of the
representative for every row. A joint encoder sends the joint profile
and evaluates it at $k$. Equality of joint messages in any exact scheme
forces agreement at every $k$. The Lean statements express necessity
and attainment by profile equality and decoding. For finite tables the
profiles can be enumerated. Fixed-length binary costs are the ceilings of
the base-two logarithms for nonempty message sets.
[Aleph.TwoShipMemory, `left_profile_preserved`, `right_profile_preserved`,
`separate_profiles_exact`, `joint_message_eq_iff`,
`joint_profile_preserved` and `joint_message_exact`.](lean/Aleph/TwoShipMemory.lean)

**TS-02 — PAPER_PROOF / SPECIALIZATION.** Let finite $G$ be the complete
history space for both parties and let
$F(a,b,L,R)=\chi(a^{-1}L^{-1}Rb)$ for a supplied real-valued function
$\chi$. Put $T=H_A^{-1}H_B$ for independent controls from the two
subgroups. Define the left and right translation stabilizers by

$$
S_L=\{s:\chi(sx)=\chi(x)\ \forall x\in G\},\qquad
S_R=\{s:\chi(xs)=\chi(x)\ \forall x\in G\}.
$$

These are subgroups by composition and inversion of translations.
Write $a'=as$. At any fixed $t\in T$, the argument $a^{-1}tb$ ranges
over $G$ as $b$ varies. Equality for $a,a'$ is exactly invariance under
left multiplication by $s^{-1}$, hence $a'\in aS_L$. Likewise $b'=bs$
gives right multiplication by $s$ as $a$ varies, hence $b'\in bS_R$.
Membership suffices at every control. Thus $M_A=[G:S_L]$ and
$M_B=[G:S_R]$. The dihedral fixture has different stabilizers with equal
indices. The joint optimum for arbitrary $\chi$ is the size of the
image of $(a,b)\mapsto(\chi(a^{-1}tb))_{t\in T}$.

For a class function put $d=ba^{-1}$. Cyclic interchange gives
$\chi(a^{-1}tb)=\chi(td)$, and every $d$ occurs with $a=1$. Full
$T=G$ gives precisely the joint classes $dS_R$. For a class function
the two stabilizers coincide and are normal. The effective set $T$ can
fail to be a subgroup. The joint equivalence on pairs is stable under
preapplying allowed controls $(L_0,R_0)$, since a subsequent test
$(L,R)$ is then the test $(LL_0,RR_0)$. On relative states this
preapplication acts as $d\mapsto R_0dL_0^{-1}$. In $Q_8$, for
example, $(1,i)$ and $(j,-k)$ have the same $a^{-1}b=i$ and give
opposite contrasts at $(L,R)=(1,i)$. Lean checks the collision in
[`Aleph.TwoShipMemory.Q8.opposite_contrast_same_right_relative`.](lean/Aleph/TwoShipMemory.lean)

A comparison function can be arbitrary. A character is the trace of a
representation. For the normalized real trace
$\chi(g)=\operatorname{Re}\operatorname{tr}(\rho(g))/\dim\rho$ of a unitary
representation, the Frobenius identity gives

$$
\lVert\rho(g)-I\rVert_F^2=2\dim\rho\big(1-\chi(g)\big).
$$

Thus $\chi(g)=1$ holds exactly on the kernel. Setting the test point
$x=1$ shows that each stabilizer lies in the kernel. Every kernel
element leaves the trace unchanged on either side. Faithfulness
therefore forces full independent memory. An operational comparison
requires an instrument with coherent access to the relative phase.

**TS-03 — LEAN_VERIFIED and FINITE_CHECKED / SPECIALIZATION.** Take the
quaternion real part as $\chi$, hold independent scalar phases equal,
and assume a maximally mixed spin input and ideal coherent reunion.
The two output probabilities are $(1\pm C)/2$, where
$C=\operatorname{Re}(a^{-1}L^{-1}Rb)$. A test $t$ on the relative state
reads $+1$ at $t^{-1}$, $-1$ at $-t^{-1}$, and zero elsewhere. Put
$U=\bigcup_{t\in T}\{t^{-1},-t^{-1}\}$. Every element of $U$ has a
distinct profile, because one digit takes a value unique to that element.
Every element outside $U$ has the zero profile. Hence
$J=|U|+\mathbf{1}_{U\ne Q_8}$. The four control menus give $J=3,5,8,8$.
At identity controls, choosing the partner equal to the history makes
the contrast $1$, a unique value in that row and column. This forces
eight messages per ship and sending the histories attains eight.
The formula for arbitrary $T$ is a paper proof. Lean checks the four
finite counts, relative factorization and both injections in
[`Aleph.TwoShipMemory.Q8.joint_counts`, `relative_factor` and
`local_encoders_injective`.](lean/Aleph/TwoShipMemory.lean)
It gives the finite-alphabet bound in
[`Aleph.IndependentComparison.q8_minimum_messages`.](../../fm/lean/Aleph/0.2.3.1.9.IndependentComparison.lean)

**TS-04 — LEAN_VERIFIED and FINITE_CHECKED / SPECIALIZATION.** Separate
spin observations of $a$ and $-a$ see the same channel
$\rho\mapsto a\rho a^\dagger$. Against partner $1$ at identity
controls, histories $1,-1$ share a rotation report and give probabilities
$1,0$. For a restricted task the pair of rotation reports suffices
exactly when each demanded comparison is constant on its fibers. A
single sign flip with the other history fixed changes the readout
exactly when the tested contrast is nonzero. With all histories possible,
one additional binary distinction per rotation report is necessary and
sufficient on each ship.

Choose a section $\sigma:V_4\to Q_8$ and write
$\sigma(x)\sigma(y)=(-1)^{c(x,y)}\sigma(xy)$. The product sign is
$s+t+c(x,y)\pmod 2$. Comparing the two associations of three lifts
gives the cocycle identity. Either lift of a nontrivial axis squares
to $-1$, ruling out a homomorphic section. The extra distinction is
sufficient in the chosen section and its composition requires the
correction. Lean checks the collision, correction and section
obstruction in
[`Aleph.TwoShipMemory.Q8.sign_loss`, `sign_composition` and
`no_homomorphic_section`.](lean/Aleph/TwoShipMemory.lean)
The native Aleph certificate is
[`Aleph.IndependentComparison.rotationToContrastCollision`.](../../fm/lean/Aleph/0.2.3.1.9.IndependentComparison.lean)
The Python replay checks all correction triples.

**TS-05 — PAPER_PROOF / SPECIALIZATION.** The separation can grow
without bound for a faithful normalized real trace with exactly three
values. Take the image of $Q_8^n$ under the tensor product of the
standard two-dimensional unitary representation on each factor. Every
tensor with a noncentral factor has normalized trace zero by
multiplicativity of trace. Thus the kernel consists of tuples of central
signs with product $+1$ and has size $2^{n-1}$. The image has
$2^{2n+1}$ elements, and the trace on it takes the values $1,-1,0$.
On the image the representation is faithful, so each ship needs
$2^{2n+1}$ messages and a coordinator needs three at identity
controls. This is a central-product instance of signed equality.
Ordinary equality itself already gives full independent memory and
two joint outputs for $|G|>1$. It is the normalized trace of the
regular representation and yields the same unbounded separation
without the signed distinction.

### Adversarial controls

| Control | Conclusion | Validity / novelty |
| --- | --- | --- |
| Trivial group or constant readout | One realized message per side and jointly on a nonempty domain. | FINITE_CHECKED / ESTABLISHED |
| $C_4$ sign character | A nonfaithful readout needs two local and two joint messages. | FINITE_CHECKED / SPECIALIZATION |
| $C_2^3$ equality | Eight local messages and two joint outputs at identity. An extra equality test gives three joint profiles. | PAPER_PROOF and FINITE_CHECKED / ESTABLISHED |
| $D_8$ reflection-coset indicator | Left and right stabilizers differ. Both indices are four. | FINITE_CHECKED / SPECIALIZATION |
| Restricted partner histories | With B fixed to $1$, the identity test needs $3,1$ local messages. If A is restricted to $\{i,-i\}$, that test sees one class. At left control $i$ it sees two. Correlated feasible pairs require separate treatment of decoder side information. | FINITE_CHECKED / SPECIALIZATION |
| Shared rotation records | If the decoder knows both rotations, two sign messages per side suffice. The all-pairs bound charges rotation information to the separate encoders. | FINITE_CHECKED / SPECIALIZATION |
| Unknown relative scalar phase | An untracked phase flip gives the same set of possible probabilities for either sign. An exact phase-resolved probability requires a phase reference. Averaging over a phase and its opposite gives $1/2$. | FINITE_CHECKED and PAPER_PROOF / ESTABLISHED |
| Incoherent reunion | The interference term vanishes and the two outputs are equiprobable in the specified readout. | PAPER_PROOF / ESTABLISHED |
| Physical realization | The model supplies coherent control, endpoint alignment, phase locking and spin preparation as terms. A spaceship implementation and measurable noise thresholds remain open here. | ASSUMED and OPEN / UNKNOWN |

## Prior art and novelty

| Candidate | Closest published source and correspondence | Judgment |
| --- | --- | --- |
| A01, polynomial contexts | Clark, Davey, Freese and Jackson, *Standard topological algebras: syntactic and principal congruences and profiniteness* (2004), pp. 343–376. The observation kernels give an equivalence and translations select its greatest contained congruence. Several observations pair into one. [Source](https://doi.org/10.1007/s00012-004-1917-6) | REDISCOVERED |
| A01, words | Nerode, *Linear automaton transformations* (1958), pp. 541–544. Equality under every continuation gives the same residual-profile construction. The sprint also considers arbitrary report values in place of acceptance. [Source](https://doi.org/10.1090/S0002-9939-1958-0135681-9) | ESTABLISHED |
| TS-01, simultaneous messages | Yao, *Some complexity questions related to distributive computing* (1979), pp. 209–213. Babai and Kimmel, *Randomized simultaneous messages* (1997), pp. 239–246. Kremer, Nisan and Ron, *On Randomized One-round Communication Complexity* (1999), pp. 21–49. A finite comparison matrix has entries equal to the complete control profiles. Its distinct rows and columns give the exact independent deterministic costs. [Yao](https://doi.org/10.1145/800135.804414) · [Babai–Kimmel](https://doi.org/10.1109/CCC.1997.612319) · [Kremer–Nisan–Ron](https://doi.org/10.1007/s000370050018) | ESTABLISHED |
| Zero-error computation and distributed compression | Witsenhausen, *The zero-error side information problem and chromatic numbers* (1976), pp. 592–593. Orlitsky and Roche, *Coding for computing* (2001), pp. 903–917. Basu, Seo and Varshney, *Functional Epsilon Entropy* (2020), pp. 332–341. The all-pairs exact case makes the characteristic graph complete multipartite on distinct rows. Restricted support introduces genuine coloring constraints. Hypergraphs extend conflict classes to sets jointly representable under a functional tolerance. The sprint addresses the exact all-pairs case. [Witsenhausen](https://doi.org/10.1109/TIT.1976.1055607) · [Orlitsky–Roche](https://doi.org/10.1109/18.915643) · [Basu–Seo–Varshney](https://doi.org/10.1109/DCC47342.2020.00041) | ESTABLISHED |
| TS-02, trace and stabilizers | Serre, *Linear Representations of Finite Groups*, ch. 2 on characters and tensor products. Group translations permute the rows, so their orbit size is a stabilizer index. The Frobenius identity gives the kernel test. [Source](https://doi.org/10.1007/978-1-4684-9458-7) | SPECIALIZATION |
| TS-04 and TS-05, projective composition | Schur, *Über die Darstellung der endlichen Gruppen durch gebrochen lineare Substitutionen* (1904), pp. 20–50. Representatives of a projective representation introduce a multiplier. The finite section gives a particular multiplier table, and the tensor family gives an instance of signed equality. [Source](https://doi.org/10.1515/crll.1904.127.20) | SPECIALIZATION |
| TS-03 and TS-04, coherent sign | Rauch, Zeilinger, Badurek, Wilfing, Bauspiess and Bonse, *Verification of coherent spinor rotation of fermions* (1975), pp. 425–427. Oi, *Interference of Quantum Channels* (2003), 067902. Araújo, Feix, Costa and Brukner, *Quantum circuits cannot control unknown operations* (2014), §2. Coherent implementations can expose phase missing from the isolated channel. The calculation uses this effect as a comparison demand. [Rauch et al.](https://doi.org/10.1016/0375-9601(75)90798-7) · [Oi](https://doi.org/10.1103/PhysRevLett.91.067902) · [Araújo et al.](https://arxiv.org/abs/1309.7976) | SPECIALIZATION |
| Sufficiency and semantics | Fisher, *On the Mathematical Foundations of Theoretical Statistics* (1922), pp. 309–368, on sufficiency. The table profiles are sufficient for deterministic demand reconstruction. The statistical experiment and its parameter family are a separate setting. The compositional part comes from the algebra and automata results above. [Fisher](https://doi.org/10.1098/rsta.1922.0009) | ESTABLISHED |

## Stable claim ledger

Each row gives the evidence level of the stated claim. For mixed rows, the linked declaration covers the part identified as Lean-verified. The other parts trace to the original arguments. ANA-666 shares the matching
[`One.IrLedger` definitions and theorems](../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4/One/3.3.IrLedgerCore.lean)
and [`One.IrLedgerCounterexamples` witnesses](../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4/One/3.4.IrLedgerCounterexamples.lean). The ANA-666 counterexamples are the source used by the native Aleph bridge.

| ID | Validity | Novelty | Result and boundary | Standalone Lean |
| --- | --- | --- | --- | --- |
| M01 | LEAN_VERIFIED | SPECIALIZATION | Identical local records can have different trace incidence. | [`Aleph.Foundation.local_records_do_not_determine_incidence`](lean/Aleph/PortGluing.lean) |
| M02 | LEAN_VERIFIED | SPECIALIZATION | Binary port gluing represents the specified finite record chain. | [`Aleph.Foundation.gluing_represents_finite_chain`](lean/Aleph/PortGluing.lean) |
| M03 | LEAN_VERIFIED | SPECIALIZATION | Forgetting orientation identifies the two port-loop observations, while role-preserving isomorphism distinguishes them. | [`Aleph.Foundation.orientation_forget_obstruction`](lean/Aleph/PortGluing.lean), [`Aleph.Foundation.forget_orientation_equal`](lean/Aleph/PortGluing.lean) |
| M04 | PAPER_PROOF | SPECIALIZATION | Independent polarity can be dropped in the declared two-record witness. |  |
| M05 | LEAN_VERIFIED / PAPER_PROOF | ESTABLISHED | Lean proves termination from a decreasing natural measure. For the concrete port-gluing rules, the source argues that contraction lowers the record count. | [`Aleph.Foundation.contraction_terminates_of_measure`](lean/Aleph/Contraction.lean) |
| M06 | LEAN_VERIFIED / PAPER_PROOF | ESTABLISHED | Lean proves Newman's lemma and uniqueness for a confluent relation. For the concrete exclusive rule, the source argues local confluence by disjointness and overlap under its locked rules. | [`Aleph.Foundation.newman_confluent`](lean/Aleph/Contraction.lean), [`Aleph.Foundation.unique_normal_form_of_confluent`](lean/Aleph/Contraction.lean) |
| M07 | PAPER_PROOF | SPECIALIZATION | For independently subdividable homogeneous chains, subdivision invariance prevents recovering arbitrary raw record-count ratios. Ratios of preserved invariants are outside the obstruction. |  |
| M08 / E01 | LEAN_VERIFIED | ESTABLISHED | Boolean blocking can saturate and fails to force unbounded counting. | [`Aleph.Counterexamples.c04_boolean_blocking_quotient`](lean/Aleph/Counterexamples.lean) |
| M09 | PAPER_PROOF | ESTABLISHED | Cycle rank survives subdivision. Joining two connected disjoint traces by k distinct cross-edges gives k−1 independent cycles for k≥1, including parallel cross-edges. |  |
| M10 | PAPER_PROOF | SPECIALIZATION | The same-role gluing count survives the specified subdivision and distinguishes the two loop patterns. |  |
| M11 | PAPER_PROOF | SPECIALIZATION | The source's raw relative-ratio demand requires coupled refinement and comparison closure in its grammar. |  |
| E01b | PAPER_PROOF / LEAN_VERIFIED | SPECIALIZATION | The coherent blocking minimum of two is grammar-relative. A single role-reversing gluing refutes a universal two-edge bound for ordinary blocking. | [`Aleph.Counterexamples.c05_single_role_reversing_gluing_irreducible`](lean/Aleph/Counterexamples.lean) |
| E02 | PAPER_PROOF | ESTABLISHED | Idempotent saturation merges repeated parallel contributions. |  |
| E03 / E03b | PAPER_PROOF | REDISCOVERED | Repeated supplied decrement and the exhaustion flag distinguish arbitrary finite depths. The repetition operation is part of the task. |  |
| E04 | PAPER_PROOF | SPECIALIZATION | Paired deterministic exhaustion tests equality of the two depths when synchronized. |  |
| E05 | PAPER_PROOF / LEAN_VERIFIED | ESTABLISHED | The disjoint-trace theorem requires projecting each complete trace to complete component traces and interleaving any such component traces. Lean proves the resulting set addition identities, with trace projection and interleaving supplied in prose. | [`Aleph.Exhaustion.minkowski_assoc`](lean/Aleph/Spectrum.lean) |
| E05b | PAPER_PROOF | SPECIALIZATION | The Round 8 corrected path spectrum is all integers from floor(n/2) through n−1 under its path contraction rule. |  |
| E06 | LEAN_VERIFIED | ESTABLISHED | Minima and maxima add for supplied spectra and extrema. Applying this to discharge traces uses E05. | [`Aleph.Exhaustion.isMin_minkowski`](lean/Aleph/Spectrum.lean), [`Aleph.Exhaustion.isMax_minkowski`](lean/Aleph/Spectrum.lean) |
| E07 | PAPER_PROOF | SPECIALIZATION | Minimum and maximum exhaustion values define different scalar quotients in the source fixtures. |  |
| E08 | PAPER_PROOF / LEAN_VERIFIED | SPECIALIZATION | The identification with the joint extremal quotient uses the source realizability argument. Lean checks closure, indecomposability and a forbidden pair in the explicit arithmetic monoid. | [`Aleph.Exhaustion.Istar_add_closed`](lean/Aleph/ExtremalQuotient.lean), [`Aleph.Exhaustion.Istar_indecomposable`](lean/Aleph/ExtremalQuotient.lean), [`Aleph.Counterexamples.c08_zero_one_not_in_Istar`](lean/Aleph/Counterexamples.lean) |
| E09 | LEAN_VERIFIED | SPECIALIZATION | The explicit extremal monoid is not finitely generated. Its proof does not use interval saturation. | [`Aleph.Exhaustion.extremal_monoid_not_finitely_generated`](lean/Aleph/ExtremalQuotient.lean) |
| E10 | CONJECTURE | UNKNOWN | All discharge spectra are intervals. The historical 4,800-case study is bounded evidence and was not rerun. |  |
| E11 | OPEN | UNKNOWN | Multiplication forced by the primitive remains unresolved. |  |
| W01 | LEAN_VERIFIED | ESTABLISHED | A supplied global section yields closed-walk survival. | [`Aleph.Comparison.global_section_implies_closed_walk_survival`](lean/Aleph/Transport.lean) |
| W02 | LEAN_VERIFIED / PAPER_PROOF | ESTABLISHED | Bijective transport yields the fixed-point characterization in Lean. Counting its complement is the finite cardinality consequence. | [`Aleph.Comparison.bijective_holonomy_fixed_point_equiv`](lean/Aleph/Transport.lean) |
| W03 | LEAN_VERIFIED | ESTABLISHED | Unique descent from any root state, plus the stated consistency terms, suffices for a section. | [`Aleph.Comparison.spanning_tree_unique_descent`](lean/Aleph/Transport.lean) |
| W04 | LEAN_VERIFIED | SPECIALIZATION | Closed-walk survival alone cannot glue general relations, even on the four-vertex star. | [`Aleph.Counterexamples.c09_four_vertex_tree_no_global_section`](lean/Aleph/Counterexamples.lean), [`Aleph.Counterexamples.c10_k4_three_color_closed_walk_no_global`](lean/Aleph/Counterexamples.lean) |
| W05 | PAPER_PROOF | SPECIALIZATION | Path dependence and nonrealizability are independent. See C09 and C11. |  |
| W06 | LEAN_VERIFIED | ESTABLISHED | Ordinary binary composition can lose the identity of a repeated variable. | [`Aleph.Comparison.naive_does_not_enforce_binding_equality`](lean/Aleph/WitnessRelation.lean) |
| W07 / W08 | LEAN_VERIFIED | ESTABLISHED | Support-indexed witnesses compose by natural join, which is associative. | [`Aleph.Comparison.W_concat`](lean/Aleph/WitnessRelation.lean), [`Aleph.Comparison.natural_join_assoc`](lean/Aleph/WitnessRelation.lean) |
| W09 | LEAN_VERIFIED | ESTABLISHED | Endpoint projection is exact precisely when compatible overlap witnesses exist. | [`Aleph.Comparison.endpoint_projection_exact_iff`](lean/Aleph/WitnessRelation.lean), [`Aleph.Comparison.endpoint_projection_shared_overlap_exact_iff`](lean/Aleph/WitnessRelation.lean) |
| W10 | PAPER_PROOF | UNKNOWN | The source's unbounded witness-memory claim concerns its specified hierarchy. Its relation to consistency-width bounds remains to be resolved. |  |
| W11 | REFUTED (universal form) | SPECIALIZATION | An unweighted finite witness network composes coherently without amplitudes. See C14. |  |
| A01 | LEAN_VERIFIED / PAPER_PROOF | REDISCOVERED | Lean proves the largest observation-preserving equivalence stable under unary generators. For arbitrary arities use the parameterized sections argument below. | [`Aleph.IR.equivD_equivalence`](lean/Aleph/ContextualCongruence.lean), [`Aleph.IR.equivD_congr`](lean/Aleph/ContextualCongruence.lean), [`Aleph.IR.equivD_maximal`](lean/Aleph/ContextualCongruence.lean), [`Aleph.IR.quotient_sound`](lean/Aleph/SemanticQuotient.lean), [`Aleph.IR.sound_surjective_factorization`](lean/Aleph/SemanticQuotient.lean) |
| A02 | LEAN_VERIFIED | ESTABLISHED | Unsoundness is equivalent to an equal-encoding, unequal-demand witness in a supplied context. | [`Aleph.IR.unsound_iff_obstruction`](lean/Aleph/SemanticQuotient.lean) |
| A03 | LEAN_VERIFIED | ESTABLISHED | Combining demands intersects the contextual equivalences. | [`Aleph.IR.equivD_union`](lean/Aleph/ContextualCongruence.lean) |
| A04 / A05 | LEAN_VERIFIED | SPECIALIZATION | Restricted predicates are classified by their tested hitting profiles. | [`Aleph.IR.profile_complete_invariant`](lean/Aleph/NormalForm.lean) |
| A06 | LEAN_VERIFIED | SPECIALIZATION | Saturation preserves each profile and is its largest representative under inclusion. | [`Aleph.IR.subset_sat`](lean/Aleph/NormalForm.lean), [`Aleph.IR.profile_sat`](lean/Aleph/NormalForm.lean), [`Aleph.IR.sat_idem`](lean/Aleph/NormalForm.lean), [`Aleph.IR.sat_unique_maximal`](lean/Aleph/NormalForm.lean) |
| A07 | LEAN_VERIFIED | SPECIALIZATION | Unrestricted tests recover exactly the part in the observable region. A proper region can hide distinctions. | [`Aleph.IR.equivL_unrestricted`](lean/Aleph/NormalForm.lean), [`Aleph.IR.full_recovery_iff`](lean/Aleph/NormalForm.lean) |
| A08 | LEAN_VERIFIED | ESTABLISHED | A decoder for the target exists exactly when the target is constant on the joint report-and-receipt fibers, with a nonempty codomain for extension off the image. | [`Aleph.IR.lift_exists_iff_receipt_sufficient`](lean/Aleph/LiftReceipt.lean) |
| A09 | LEAN_VERIFIED | SPECIALIZATION | An obstruction witness can block the base decoder and still provide no lift decoder. | [`Aleph.IR.obstruction_does_not_imply_repair`](lean/Aleph/LiftReceipt.lean) |
| A10 | LEAN_VERIFIED | ESTABLISHED | Coarsening a sufficient receipt can destroy decodability. | [`Aleph.IR.receipt_coarsening_can_destroy_lift`](lean/Aleph/LiftReceipt.lean) |
| A11 | LEAN_VERIFIED | ESTABLISHED | A lift that restores an erased distinction can require a larger carrier. | [`Aleph.IR.lift_requires_larger_carrier`](lean/Aleph/LiftReceipt.lean) |
| A12 | LEAN_VERIFIED | ESTABLISHED | No fixed finite receipt alphabet recovers arbitrary demands on unbounded carriers with a constant report. | [`Aleph.IR.pigeonhole`](lean/Aleph/LiftReceipt.lean), [`Aleph.IR.no_fixed_finite_receipt_budget`](lean/Aleph/LiftReceipt.lean) |
| A13 | LEAN_VERIFIED | SPECIALIZATION | Being reduced for one demand does not establish adequacy for an enlarged demand. | [`Aleph.IR.internal_reducedness_not_external_adequacy`](lean/Aleph/LiftReceipt.lean) |
| A14 | LEAN_VERIFIED | ESTABLISHED | Receipt equivalence is relative to the supplied demand family. | [`Aleph.IR.receipt_equiv_characterizes_sufficiency`](lean/Aleph/LiftReceipt.lean) |

### Countermodels

| ID | Validity | Novelty | Result and boundary | Standalone Lean |
| --- | --- | --- | --- | --- |
| C01 | LEAN_VERIFIED | SPECIALIZATION | Equal local records with different gluing defeat incidence recovery. | [`Aleph.Counterexamples.c01_local_records_not_composition`](lean/Aleph/Counterexamples.lean) |
| C02 | PAPER_PROOF | ESTABLISHED | An ordinary shared variable defeats universal necessity of ternary incidence. |  |
| C03 | LEAN_VERIFIED | SPECIALIZATION | The coherent and comparison port loops defeat forgetting all orientation. | [`Aleph.Counterexamples.c03_orientation_obstruction`](lean/Aleph/Counterexamples.lean) |
| C04 | LEAN_VERIFIED | ESTABLISHED | The Boolean quotient defeats the claim that blocking forces arithmetic. | [`Aleph.Counterexamples.c04_boolean_blocking_quotient`](lean/Aleph/Counterexamples.lean) |
| C05 | LEAN_VERIFIED | SPECIALIZATION | One same-role gluing defeats a universal two-gluing minimum. | [`Aleph.Counterexamples.c05_single_role_reversing_gluing_irreducible`](lean/Aleph/Counterexamples.lean) |
| C06 | PAPER_PROOF | ESTABLISHED | Parallel multiplicity saturation defeats unrestricted monotone counting. |  |
| C07 | LEAN_VERIFIED / PAPER_PROOF | SPECIALIZATION | The spectrum {1,2} defeats unique depth. Lean checks the abstract spectrum. Its trace realization is in the source. | [`Aleph.Counterexamples.c07_non_unique_exhaustion_depth`](lean/Aleph/Counterexamples.lean) |
| C08 | LEAN_VERIFIED | SPECIALIZATION | The absent pair (0,1) defeats the claim that every ordered extremal pair occurs. | [`Aleph.Counterexamples.c08_zero_one_not_in_Istar`](lean/Aleph/Counterexamples.lean) |
| C09 | LEAN_VERIFIED | SPECIALIZATION | A four-vertex star has pairwise-compatible restrictions without a global section, defeating a cycle-only obstruction criterion. | [`Aleph.Counterexamples.c09_four_vertex_tree_no_global_section`](lean/Aleph/Counterexamples.lean) |
| C10 | LEAN_VERIFIED | SPECIALIZATION | Three-color inequality on K₄ allows closed-walk survival and defeats global patching. | [`Aleph.Counterexamples.c10_k4_three_color_closed_walk_no_global`](lean/Aleph/Counterexamples.lean) |
| C11 | LEAN_VERIFIED | SPECIALIZATION | A complete two-vertex relation has ambiguous transport and a global section. | [`Aleph.Counterexamples.c11_ambiguous_transport_globally_realizable`](lean/Aleph/Counterexamples.lean) |
| C12 | PAPER_PROOF | ESTABLISHED | Galilean comparison defeats forcing Lorentz symmetry from comparison alone. |  |
| C13 | PAPER_PROOF | ESTABLISHED | Euclidean comparison defeats forcing Minkowski signature from comparison alone. |  |
| C14 | PAPER_PROOF | ESTABLISHED | The finite unweighted relation model defeats forcing amplitudes from coherent witness joins. |  |
| C15 | LEAN_VERIFIED | SPECIALIZATION | A proper observable region defeats unrestricted recovery. | [`Aleph.Counterexamples.c15_incomplete_observable_region`](lean/Aleph/Counterexamples.lean) |
| C16 | LEAN_VERIFIED | SPECIALIZATION | Distinct minimal generators defeat uniqueness of smallest representatives. | [`Aleph.Counterexamples.c16_non_unique_minimal_generators`](lean/Aleph/Counterexamples.lean) |
| C17 | LEAN_VERIFIED | SPECIALIZATION | The same receipt with incompatible refinements defeats reconstruction from obstruction alone. | [`Aleph.Counterexamples.c17_same_receipt_noniso_refinements`](lean/Aleph/Counterexamples.lean) |

### What the ledger proofs cover

**Unary generators and general operations.** In A01, closure of contexts
under precomposition proves unary stability. For an operation of arity
$n$, include every unary section obtained by fixing its other $n-1$
inputs as parameters. Replace the inputs one at a time. Each replacement
is covered by a unary section, yielding full finite-arity congruence by
transitivity. A parameter-free unary grammar can miss those
distinctions. For a surjective encoder $q$ with $\ker(q)\subseteq\Theta$,
the canonical map $\pi:S\to S/\Theta$ satisfies $\pi=h\circ q$ for a
unique $h$ on the realized alphabet. This argument orders equivalences
by inclusion and assumes no encoding cost.

**Trace theorem and monoid.** E05 requires the disjoint-step
interleaving argument, and E08 requires the realizability argument.
The Lean Minkowski identities apply once those specifications have been
supplied. C07 proves properties of an explicit spectrum. It does not
identify every legal discharge trace that realizes it.

**Sufficiency and executable lifts.** A08 checks mathematical existence
of a decoder. Its proof can select a representative by choice. An
effective lift additionally needs a search procedure or supplied section,
an off-image policy if the decoder's domain extends beyond realized
reports, and a computation model for the reconstruction budget.

**Clock and spin.** The checked three-label table has clock values
$(2,2,3)$ and spin values $(0,1,1)$. The first pair collides for clock
and the last pair collides for spin. Two labels cannot witness both
failures. These are statements about the table. Constructing physical
histories would require the clock model, endpoint and frame convention,
and spin measurement. The previous review's conditional CHSH and
semiclassical phase calculations retain their original scope. Neither
the table nor the new $Q_8$ model establishes a spacetime geometry or
the curved-spacetime propagator. The compatibility of phase, spin and
clock records outside those supplied models remains open.
[`Aleph.Counterexamples.p4_three_history_clock_spin_underdetermination`.](lean/Aleph/Counterexamples.lean)

### One and Aleph ownership

The [ANA-666 paper](../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/paper.md#independent-memory-for-a-future-comparison)
records the sprint beside the existing One and Aleph account. All 40
One modules remain in the paper's Lean package. The integration uses
the ANA-666 IR ledger files in place as the source of contextual
equivalence and the clock/spin table. Aleph's native
`IndependentComparison` target uses its existing obstruction
`Cert` and realized-fiber descent API. The integration checks
`Aleph.IndependentComparison.joint_kernel_eq_one_context`,
`joint_report_decodes_iff`, `clockToSpinCollision`,
`spinToClockCollision`, `rotationToContrastCollision` and
`rotation_report_cannot_decode`. It uses the same standalone
comparison source through Lake. Aleph's existing quaternion group and
matrix-embedding owner remains the Mathlib-backed
`QuaternionQ8GaugeShadow`. The core-only comparison witness uses
signed axis labels for the finite readout and makes no second
matrix-embedding claim.
[Integration module](../../fm/lean/Aleph/0.2.3.1.9.IndependentComparison.lean) ·
[Aleph obstruction owner](../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean) ·
[Quaternion matrix owner](../../fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/QuaternionQ8GaugeShadow.lean)

## Verification

Base revision `62ffb7738c6aba56a12df6ef33000fb9eb080625`.
Lean `4.33.0` (`d8b18978322de05a8f3dba51ef03cf5461676c17`).
The standalone root uses flat module files and fully qualified audit
names. The standalone proof library imports Lean core. Its audit
module also imports Lean metaprogramming support to enumerate and
check transitive dependencies.

| From repository root | Exit | Result |
| --- | ---: | --- |
| `lake -d experiments/ir_and_grsrqmbell/lean build` at the unmodified base | 1 | Stale nested imports prevented a full build. |
| `lake -d experiments/ir_and_grsrqmbell/lean clean && lake -d experiments/ir_and_grsrqmbell/lean build` | 0 | Clean 17-job build, 75 named audit lines, and all 669 package declarations checked, including 280 theorem constants. |
| `lake -d atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4 clean && lake -d atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4 build` | 0 | Clean 43-job build with the package's 764 named audit lines. |
| `lake -d atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4 env lean /workspace/work/OneAudit.lean` | 0 | Supplemental sweep of all 40 One files and their root: 16,882 declarations, including 6,534 theorem constants. |
| `lake -d fm/lean build IndependentComparison` | 0 | Target and dependencies checked by the scoped 11-job replay. |
| `lake -d fm/lean env lean /workspace/work/FmAudit.lean` | 0 | Supplemental sweep of the integrated module, the shared comparison module and the two ANA-666 ledger modules: 687 declarations, including 294 theorem constants. |
| `python experiments/ir_and_grsrqmbell/check_two_ship_memory.py` | 0 | Independent Hamilton-coordinate replay of all 64 history pairs under each control menu. |

The three sweeps include generated declarations present in the imported
environments. Their only transitive dependencies classified as axioms
were drawn from `propext`, `Classical.choice` and `Quot.sound`.
The source walk found no proof placeholders or custom axioms in the 56
scoped Lean files. The older `admit` occurrences are the unchanged
`Action.admit` constructor and its uses in `1.9.ErasureLedger.lean`.
The two supplemental sweeps were local scripts using the same
dependency check as the standalone audit. The `fm/lean` replay covers the named target and its dependencies. The full aggregate was outside this replay.
[Standalone audit.](lean/Aleph/AxiomAudit.lean)

The local research packet used committed DAG statements and their links
at the base revision because the local PostgreSQL cache was unavailable.
The worktree changes do not create a new committed DAG edition.
The exact Python output follows.

```text
Q8: 8 histories per ship, 64 joint history pairs
H_A / H_B | effective controls | joint | A | B
{1} / {1} | 1 | 3 | 8 | 8
<i> / {1} | 4 | 5 | 8 | 8
<i> / <j> | 8 | 8 | 8 | 8
Q8 / Q8 | 8 | 8 | 8 | 8
sign collision: rotation(+1) = rotation(-1), P0(+1,+1) = 1, P0(-1,+1) = 0
sign composition: 64 products, 64 cocycle triples, 0/16 homomorphic sections
noncommuting control: (1,i) and (j,-k) have A^-1 B = i, contrasts -1 and +1 at (1,i)
restricted partners: (J,A,B) = (3,3,1); hidden sign 1 -> 2 profiles when i is tested
shared rotations: 2 sign messages each; untracked ± phase merges sign sets; phase averaging gives P0=1/2
controls passed: trivial; C4 nonfaithful sign character; C2^3 equality; D8 unequal stabilizers
```
