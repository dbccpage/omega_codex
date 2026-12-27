# Two ships and the Aleph IR ledger

With exact deterministic reunion and every partner history possible, each
ship in the $Q_8$ example needs eight messages. A coordinator who already
has both histories needs 3, 5, or 8 messages, according to the controls.
The independent lower bound follows from row and column equivalence. The
spinorial model gives an exact application of that argument and of
standard interferometry. The sprint supports a repository research
report. The novelty audit does not support a standalone discovery submission.

The [condensed research record](#condensed-research-record) preserves the
available relay and its truncation notice. The [full prompts and responses](prompts_and_responses.md)
are a separate record. See the [current build and replay instructions](../../ALEPH_PHYSICS.md).
The commands in the verification table below describe the historical checkout.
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
`joint_profile_preserved` and `joint_message_exact`.](../../../../../../fm/lean/Aleph/TwoShipMemory.lean)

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
[`Aleph.TwoShipMemory.Q8.opposite_contrast_same_right_relative`.](../../../../../../fm/lean/Aleph/TwoShipMemory.lean)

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
`local_encoders_injective`.](../../../../../../fm/lean/Aleph/TwoShipMemory.lean)
It gives the finite-alphabet bound in
[`Aleph.IndependentComparison.q8_minimum_messages`.](../../../../../../fm/lean/Aleph/0.2.3.1.9.IndependentComparison.lean)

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
`no_homomorphic_section`.](../../../../../../fm/lean/Aleph/TwoShipMemory.lean)
The native Aleph certificate is
[`Aleph.IndependentComparison.rotationToContrastCollision`.](../../../../../../fm/lean/Aleph/0.2.3.1.9.IndependentComparison.lean)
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
[`One.IrLedger` definitions and theorems](../../../../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4/One/3.3.IrLedgerCore.lean)
and [`One.IrLedgerCounterexamples` witnesses](../../../../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4/One/3.4.IrLedgerCounterexamples.lean). The ANA-666 counterexamples are the source used by the native Aleph bridge.

| ID | Validity | Novelty | Result and boundary | Standalone Lean |
| --- | --- | --- | --- | --- |
| M01 | LEAN_VERIFIED | SPECIALIZATION | Identical local records can have different trace incidence. | [`Aleph.Foundation.local_records_do_not_determine_incidence`](../../../../../../fm/lean/Aleph/PortGluing.lean) |
| M02 | LEAN_VERIFIED | SPECIALIZATION | Binary port gluing represents the specified finite record chain. | [`Aleph.Foundation.gluing_represents_finite_chain`](../../../../../../fm/lean/Aleph/PortGluing.lean) |
| M03 | LEAN_VERIFIED | SPECIALIZATION | Forgetting orientation identifies the two port-loop observations, while role-preserving isomorphism distinguishes them. | [`Aleph.Foundation.orientation_forget_obstruction`](../../../../../../fm/lean/Aleph/PortGluing.lean), [`Aleph.Foundation.forget_orientation_equal`](../../../../../../fm/lean/Aleph/PortGluing.lean) |
| M04 | PAPER_PROOF | SPECIALIZATION | Independent polarity can be dropped in the declared two-record witness. | |
| M05 | LEAN_VERIFIED / PAPER_PROOF | ESTABLISHED | Lean proves termination from a decreasing natural measure. For the concrete port-gluing rules, the source argues that contraction lowers the record count. | [`Aleph.Foundation.contraction_terminates_of_measure`](../../../../../../fm/lean/Aleph/Contraction.lean) |
| M06 | LEAN_VERIFIED / PAPER_PROOF | ESTABLISHED | Lean proves Newman's lemma and uniqueness for a confluent relation. For the concrete exclusive rule, the source argues local confluence by disjointness and overlap under its locked rules. | [`Aleph.Foundation.newman_confluent`](../../../../../../fm/lean/Aleph/Contraction.lean), [`Aleph.Foundation.unique_normal_form_of_confluent`](../../../../../../fm/lean/Aleph/Contraction.lean) |
| M07 | PAPER_PROOF | SPECIALIZATION | For independently subdividable homogeneous chains, subdivision invariance prevents recovering arbitrary raw record-count ratios. Ratios of preserved invariants are outside the obstruction. | |
| M08 / E01 | LEAN_VERIFIED | ESTABLISHED | Boolean blocking can saturate and fails to force unbounded counting. | [`Aleph.Counterexamples.c04_boolean_blocking_quotient`](../../../../../../fm/lean/Aleph/Counterexamples.lean) |
| M09 | PAPER_PROOF | ESTABLISHED | Cycle rank survives subdivision. Joining two connected disjoint traces by k distinct cross-edges gives k−1 independent cycles for k≥1, including parallel cross-edges. | |
| M10 | PAPER_PROOF | SPECIALIZATION | The same-role gluing count survives the specified subdivision and distinguishes the two loop patterns. | |
| M11 | PAPER_PROOF | SPECIALIZATION | The source's raw relative-ratio demand requires coupled refinement and comparison closure in its grammar. | |
| E01b | PAPER_PROOF / LEAN_VERIFIED | SPECIALIZATION | The coherent blocking minimum of two is grammar-relative. A single role-reversing gluing refutes a universal two-edge bound for ordinary blocking. | [`Aleph.Counterexamples.c05_single_role_reversing_gluing_irreducible`](../../../../../../fm/lean/Aleph/Counterexamples.lean) |
| E02 | PAPER_PROOF | ESTABLISHED | Idempotent saturation merges repeated parallel contributions. | |
| E03 / E03b | PAPER_PROOF | REDISCOVERED | Repeated supplied decrement and the exhaustion flag distinguish arbitrary finite depths. The repetition operation is part of the task. | |
| E04 | PAPER_PROOF | SPECIALIZATION | Paired deterministic exhaustion tests equality of the two depths when synchronized. | |
| E05 | PAPER_PROOF / LEAN_VERIFIED | ESTABLISHED | The disjoint-trace theorem requires projecting each complete trace to complete component traces and interleaving any such component traces. Lean proves the resulting set addition identities, with trace projection and interleaving supplied in prose. | [`Aleph.Exhaustion.minkowski_assoc`](../../../../../../fm/lean/Aleph/Spectrum.lean) |
| E05b | PAPER_PROOF | SPECIALIZATION | The Round 8 corrected path spectrum is all integers from floor(n/2) through n−1 under its path contraction rule. | |
| E06 | LEAN_VERIFIED | ESTABLISHED | Minima and maxima add for supplied spectra and extrema. Applying this to discharge traces uses E05. | [`Aleph.Exhaustion.isMin_minkowski`](../../../../../../fm/lean/Aleph/Spectrum.lean), [`Aleph.Exhaustion.isMax_minkowski`](../../../../../../fm/lean/Aleph/Spectrum.lean) |
| E07 | PAPER_PROOF | SPECIALIZATION | Minimum and maximum exhaustion values define different scalar quotients in the source fixtures. | |
| E08 | PAPER_PROOF / LEAN_VERIFIED | SPECIALIZATION | The identification with the joint extremal quotient uses the source realizability argument. Lean checks closure, indecomposability and a forbidden pair in the explicit arithmetic monoid. | [`Aleph.Exhaustion.Istar_add_closed`](../../../../../../fm/lean/Aleph/ExtremalQuotient.lean), [`Aleph.Exhaustion.Istar_indecomposable`](../../../../../../fm/lean/Aleph/ExtremalQuotient.lean), [`Aleph.Counterexamples.c08_zero_one_not_in_Istar`](../../../../../../fm/lean/Aleph/Counterexamples.lean) |
| E09 | LEAN_VERIFIED | SPECIALIZATION | The explicit extremal monoid is not finitely generated. Its proof does not use interval saturation. | [`Aleph.Exhaustion.extremal_monoid_not_finitely_generated`](../../../../../../fm/lean/Aleph/ExtremalQuotient.lean) |
| E10 | CONJECTURE | UNKNOWN | All discharge spectra are intervals. The historical 4,800-case study is bounded evidence and was not rerun. | |
| E11 | OPEN | UNKNOWN | Multiplication forced by the primitive remains unresolved. | |
| W01 | LEAN_VERIFIED | ESTABLISHED | A supplied global section yields closed-walk survival. | [`Aleph.Comparison.global_section_implies_closed_walk_survival`](../../../../../../fm/lean/Aleph/Transport.lean) |
| W02 | LEAN_VERIFIED / PAPER_PROOF | ESTABLISHED | Bijective transport yields the fixed-point characterization in Lean. Counting its complement is the finite cardinality consequence. | [`Aleph.Comparison.bijective_holonomy_fixed_point_equiv`](../../../../../../fm/lean/Aleph/Transport.lean) |
| W03 | LEAN_VERIFIED | ESTABLISHED | Unique descent from any root state, plus the stated consistency terms, suffices for a section. | [`Aleph.Comparison.spanning_tree_unique_descent`](../../../../../../fm/lean/Aleph/Transport.lean) |
| W04 | LEAN_VERIFIED | SPECIALIZATION | Closed-walk survival alone cannot glue general relations, even on the four-vertex star. | [`Aleph.Counterexamples.c09_four_vertex_tree_no_global_section`](../../../../../../fm/lean/Aleph/Counterexamples.lean), [`Aleph.Counterexamples.c10_k4_three_color_closed_walk_no_global`](../../../../../../fm/lean/Aleph/Counterexamples.lean) |
| W05 | PAPER_PROOF | SPECIALIZATION | Path dependence and nonrealizability are independent. See C09 and C11. | |
| W06 | LEAN_VERIFIED | ESTABLISHED | Ordinary binary composition can lose the identity of a repeated variable. | [`Aleph.Comparison.naive_does_not_enforce_binding_equality`](../../../../../../fm/lean/Aleph/WitnessRelation.lean) |
| W07 / W08 | LEAN_VERIFIED | ESTABLISHED | Support-indexed witnesses compose by natural join, which is associative. | [`Aleph.Comparison.W_concat`](../../../../../../fm/lean/Aleph/WitnessRelation.lean), [`Aleph.Comparison.natural_join_assoc`](../../../../../../fm/lean/Aleph/WitnessRelation.lean) |
| W09 | LEAN_VERIFIED | ESTABLISHED | Endpoint projection is exact precisely when compatible overlap witnesses exist. | [`Aleph.Comparison.endpoint_projection_exact_iff`](../../../../../../fm/lean/Aleph/WitnessRelation.lean), [`Aleph.Comparison.endpoint_projection_shared_overlap_exact_iff`](../../../../../../fm/lean/Aleph/WitnessRelation.lean) |
| W10 | PAPER_PROOF | UNKNOWN | The source's unbounded witness-memory claim concerns its specified hierarchy. Its relation to consistency-width bounds remains to be resolved. | |
| W11 | REFUTED (universal form) | SPECIALIZATION | An unweighted finite witness network composes coherently without amplitudes. See C14. | |
| A01 | LEAN_VERIFIED / PAPER_PROOF | REDISCOVERED | Lean proves the largest observation-preserving equivalence stable under unary generators. For arbitrary arities use the parameterized sections argument below. | [`Aleph.IR.equivD_equivalence`](../../../../../../fm/lean/Aleph/ContextualCongruence.lean), [`Aleph.IR.equivD_congr`](../../../../../../fm/lean/Aleph/ContextualCongruence.lean), [`Aleph.IR.equivD_maximal`](../../../../../../fm/lean/Aleph/ContextualCongruence.lean), [`Aleph.IR.quotient_sound`](../../../../../../fm/lean/Aleph/SemanticQuotient.lean), [`Aleph.IR.sound_surjective_factorization`](../../../../../../fm/lean/Aleph/SemanticQuotient.lean) |
| A02 | LEAN_VERIFIED | ESTABLISHED | Unsoundness is equivalent to an equal-encoding, unequal-demand witness in a supplied context. | [`Aleph.IR.unsound_iff_obstruction`](../../../../../../fm/lean/Aleph/SemanticQuotient.lean) |
| A03 | LEAN_VERIFIED | ESTABLISHED | Combining demands intersects the contextual equivalences. | [`Aleph.IR.equivD_union`](../../../../../../fm/lean/Aleph/ContextualCongruence.lean) |
| A04 / A05 | LEAN_VERIFIED | SPECIALIZATION | Restricted predicates are classified by their tested hitting profiles. | [`Aleph.IR.profile_complete_invariant`](../../../../../../fm/lean/Aleph/NormalForm.lean) |
| A06 | LEAN_VERIFIED | SPECIALIZATION | Saturation preserves each profile and is its largest representative under inclusion. | [`Aleph.IR.subset_sat`](../../../../../../fm/lean/Aleph/NormalForm.lean), [`Aleph.IR.profile_sat`](../../../../../../fm/lean/Aleph/NormalForm.lean), [`Aleph.IR.sat_idem`](../../../../../../fm/lean/Aleph/NormalForm.lean), [`Aleph.IR.sat_unique_maximal`](../../../../../../fm/lean/Aleph/NormalForm.lean) |
| A07 | LEAN_VERIFIED | SPECIALIZATION | Unrestricted tests recover exactly the part in the observable region. A proper region can hide distinctions. | [`Aleph.IR.equivL_unrestricted`](../../../../../../fm/lean/Aleph/NormalForm.lean), [`Aleph.IR.full_recovery_iff`](../../../../../../fm/lean/Aleph/NormalForm.lean) |
| A08 | LEAN_VERIFIED | ESTABLISHED | A decoder for the target exists exactly when the target is constant on the joint report-and-receipt fibers, with a nonempty codomain for extension off the image. | [`Aleph.IR.lift_exists_iff_receipt_sufficient`](../../../../../../fm/lean/Aleph/LiftReceipt.lean) |
| A09 | LEAN_VERIFIED | SPECIALIZATION | An obstruction witness can block the base decoder and still provide no lift decoder. | [`Aleph.IR.obstruction_does_not_imply_repair`](../../../../../../fm/lean/Aleph/LiftReceipt.lean) |
| A10 | LEAN_VERIFIED | ESTABLISHED | Coarsening a sufficient receipt can destroy decodability. | [`Aleph.IR.receipt_coarsening_can_destroy_lift`](../../../../../../fm/lean/Aleph/LiftReceipt.lean) |
| A11 | LEAN_VERIFIED | ESTABLISHED | A lift that restores an erased distinction can require a larger carrier. | [`Aleph.IR.lift_requires_larger_carrier`](../../../../../../fm/lean/Aleph/LiftReceipt.lean) |
| A12 | LEAN_VERIFIED | ESTABLISHED | No fixed finite receipt alphabet recovers arbitrary demands on unbounded carriers with a constant report. | [`Aleph.IR.pigeonhole`](../../../../../../fm/lean/Aleph/LiftReceipt.lean), [`Aleph.IR.no_fixed_finite_receipt_budget`](../../../../../../fm/lean/Aleph/LiftReceipt.lean) |
| A13 | LEAN_VERIFIED | SPECIALIZATION | Being reduced for one demand does not establish adequacy for an enlarged demand. | [`Aleph.IR.internal_reducedness_not_external_adequacy`](../../../../../../fm/lean/Aleph/LiftReceipt.lean) |
| A14 | LEAN_VERIFIED | ESTABLISHED | Receipt equivalence is relative to the supplied demand family. | [`Aleph.IR.receipt_equiv_characterizes_sufficiency`](../../../../../../fm/lean/Aleph/LiftReceipt.lean) |

### Countermodels

| ID | Validity | Novelty | Result and boundary | Standalone Lean |
| --- | --- | --- | --- | --- |
| C01 | LEAN_VERIFIED | SPECIALIZATION | Equal local records with different gluing defeat incidence recovery. | [`Aleph.Counterexamples.c01_local_records_not_composition`](../../../../../../fm/lean/Aleph/Counterexamples.lean) |
| C02 | PAPER_PROOF | ESTABLISHED | An ordinary shared variable defeats universal necessity of ternary incidence. | |
| C03 | LEAN_VERIFIED | SPECIALIZATION | The coherent and comparison port loops defeat forgetting all orientation. | [`Aleph.Counterexamples.c03_orientation_obstruction`](../../../../../../fm/lean/Aleph/Counterexamples.lean) |
| C04 | LEAN_VERIFIED | ESTABLISHED | The Boolean quotient defeats the claim that blocking forces arithmetic. | [`Aleph.Counterexamples.c04_boolean_blocking_quotient`](../../../../../../fm/lean/Aleph/Counterexamples.lean) |
| C05 | LEAN_VERIFIED | SPECIALIZATION | One same-role gluing defeats a universal two-gluing minimum. | [`Aleph.Counterexamples.c05_single_role_reversing_gluing_irreducible`](../../../../../../fm/lean/Aleph/Counterexamples.lean) |
| C06 | PAPER_PROOF | ESTABLISHED | Parallel multiplicity saturation defeats unrestricted monotone counting. | |
| C07 | LEAN_VERIFIED / PAPER_PROOF | SPECIALIZATION | The spectrum {1,2} defeats unique depth. Lean checks the abstract spectrum. Its trace realization is in the source. | [`Aleph.Counterexamples.c07_non_unique_exhaustion_depth`](../../../../../../fm/lean/Aleph/Counterexamples.lean) |
| C08 | LEAN_VERIFIED | SPECIALIZATION | The absent pair (0,1) defeats the claim that every ordered extremal pair occurs. | [`Aleph.Counterexamples.c08_zero_one_not_in_Istar`](../../../../../../fm/lean/Aleph/Counterexamples.lean) |
| C09 | LEAN_VERIFIED | SPECIALIZATION | A four-vertex star has pairwise-compatible restrictions without a global section, defeating a cycle-only obstruction criterion. | [`Aleph.Counterexamples.c09_four_vertex_tree_no_global_section`](../../../../../../fm/lean/Aleph/Counterexamples.lean) |
| C10 | LEAN_VERIFIED | SPECIALIZATION | Three-color inequality on K₄ allows closed-walk survival and defeats global patching. | [`Aleph.Counterexamples.c10_k4_three_color_closed_walk_no_global`](../../../../../../fm/lean/Aleph/Counterexamples.lean) |
| C11 | LEAN_VERIFIED | SPECIALIZATION | A complete two-vertex relation has ambiguous transport and a global section. | [`Aleph.Counterexamples.c11_ambiguous_transport_globally_realizable`](../../../../../../fm/lean/Aleph/Counterexamples.lean) |
| C12 | PAPER_PROOF | ESTABLISHED | Galilean comparison defeats forcing Lorentz symmetry from comparison alone. | |
| C13 | PAPER_PROOF | ESTABLISHED | Euclidean comparison defeats forcing Minkowski signature from comparison alone. | |
| C14 | PAPER_PROOF | ESTABLISHED | The finite unweighted relation model defeats forcing amplitudes from coherent witness joins. | |
| C15 | LEAN_VERIFIED | SPECIALIZATION | A proper observable region defeats unrestricted recovery. | [`Aleph.Counterexamples.c15_incomplete_observable_region`](../../../../../../fm/lean/Aleph/Counterexamples.lean) |
| C16 | LEAN_VERIFIED | SPECIALIZATION | Distinct minimal generators defeat uniqueness of smallest representatives. | [`Aleph.Counterexamples.c16_non_unique_minimal_generators`](../../../../../../fm/lean/Aleph/Counterexamples.lean) |
| C17 | LEAN_VERIFIED | SPECIALIZATION | The same receipt with incompatible refinements defeats reconstruction from obstruction alone. | [`Aleph.Counterexamples.c17_same_receipt_noniso_refinements`](../../../../../../fm/lean/Aleph/Counterexamples.lean) |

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
[`Aleph.Counterexamples.p4_three_history_clock_spin_underdetermination`.](../../../../../../fm/lean/Aleph/Counterexamples.lean)

### One and Aleph ownership

The [ANA-666 paper](../../../../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/paper.md#independent-memory-for-a-future-comparison)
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
[Integration module](../../../../../../fm/lean/Aleph/0.2.3.1.9.IndependentComparison.lean) ·
[Aleph obstruction owner](../../../../../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean) ·
[Quaternion matrix owner](../../../../../../fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/QuaternionQ8GaugeShadow.lean)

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
[Standalone audit.](../../../../../../fm/lean/Aleph/AxiomAudit.lean)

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

### Sources

## Condensed Research Record

> **Condensed version** of the canonical merged research history. This file preserves the argumentative skeleton, key definitions, theorems, counterexamples, and open obligations. Repeated relay prompts, duplicated exports, UI artifacts, and chain-of-thought scratchpads are omitted. Labels such as `PROVED` are historical model labels, not Lean certification or novelty confirmation.

---

## 0. Source, Deduplication, and Verification Status

**Canonical merged file:** `ir_discussion_v001.md`

**Merged from three historical exports:**

| Source | Description |
| --- | --- |
| `ir_discussion_v001a.md` | ChatGPT conversation export, 20,366 lines / 677,217 bytes |
| `ir_discussion_v001b.pdf` | Gemini conversation print export, 44 pages / 322,586 bytes |
| `ir_discussion_v001c.md` | DeepSeek conversation export, 14,458 lines / 661,937 bytes |

**Removed during deduplication, with no unique mathematical content dropped:**

- Duplicate broken-KaTeX copy of the Long-Horizon Comparison Networks through Lift-Receipt sequence.
- Redundant relay handoff prompts repeated verbatim as the next model’s incoming prompt.
- Duplicate Gemini responses already present in `v001a`.
- DeepSeek sidebar titles, internal chain-of-thought scratchpads, Gemini PDF headers/footers, and an OpenRouter / Artificial Analysis webpage paste.

**Verification note:** The record preserves raw multi-model discussion history, including superseded conjectures, failed proofs, and corrections. A claim labeled `PROVED` reflects the model’s label at that point in the relay. See Part 4 of the original for the literature novelty audit and `review.md` for the synthesis ledger.

**Scope of this condensation:** The supplied body covers Part 0 through Part 1, Round 2/5, Stage 3/3, where the text is truncated. Parts 2–4 are listed in the original table of contents but are not present in the supplied excerpt.

---

## 1. Core Thesis from the Pre-Relay Discussion

### 1.1 The “absolute stooka” category mistake

The central diagnosis is that the absolute is being treated as a **container or substrate**—a hidden thing “out there” that casts appearances as shadows. The corrective move is:

- Replace “What is the absolute object?” with “What universal property, equivalence relation, quotient, or obstruction does it satisfy?”
- Treat symmetries as residual gauge/equivalence structure of a construction, not as emanations from a hidden container.
- Understand **lift and forget** as a free–forgetful adjunction: lift into a structured presentation, then forget the presentation. The “shadow” is the presentation; there is no separate shadow-caster.

This is not uniquely Western. The container schema is plausibly embodied cognition—bounded body, inside/outside, object permanence—before it becomes metaphysics.

### 1.2 Numbers as quotient invariants

Numbers are not shadows of a hidden absolute. They are answers to counting/classification problems:

- Cardinal numbers are isomorphism classes of finite sets:  
  \[
  \mathrm{FinSet}/\!\cong \;\simeq\; \mathbb{N}.
  \]
- The number \(n\) is the class of all \(n\)-element sets under bijection; it is what remains after forgetting labels and internal structure.
- For a triangle: strip ambient space, metric, angles, lengths, embedding. What must be admitted is at least an abstract simplicial complex—three distinguishable vertices with incidence/cycle structure. The cardinal \(3\) is an invariant of the vertex set; \(S_3\) is the residual symmetry; three points without incidence are not a triangle.
- Number systems are layered closure/extension answers: \(\mathbb{N}\) counting, \(\mathbb{Z}\) group completion, \(\mathbb{Q}\) field of fractions, \(\mathbb{R}\) completion, \(\mathbb{C}\) algebraic closure.

### 1.3 Wizardry, decadence, and proof as public construction

The discussion of Anthropic mathematician Levent Alpöge is used as a case study in the “wizard” narrative:

- Claims of AI-assisted proofs of major conjectures, announced with obfuscated Lean identifiers, are criticized as replacing public mathematical intelligibility with privileged access.
- A proof is not a container; it is a public, checkable construction. Obfuscating identifiers turns it into a relic: machine-verifiable but humanly opaque.
- This does not adjudicate whether the claimed proofs are correct. The structural complaint is about disclosure form: correctness without intelligibility suspends the animating purpose of proof while retaining the form of verification.

### 1.4 Complexity, encryption, quantum, and hardness as presentations

- \(P\) vs \(NP\) is open. Crypto does not rest on \(P\neq NP\) alone; it rests on average-case hardness and specific assumptions. \(P=NP\) would kill one-way-function-based crypto but not information-theoretic secrecy.
- The one-time pad is information-theoretically secure relative to its assumptions: uniform key, key as long as message, never reused, key uncompromised. Its weakness is key distribution and tradecraft, not mathematics.
- Quantum key distribution is not a “quantum substance.” It is a protocol whose security proof is conditional on a quantum-theoretic presentation plus operational assumptions: device trust, authentication, no side channels, key distillation.
- General relativity is a relational/coordinate presentation of certain comparisons, not an ambient 4D container we inhabit.
- “Hardness” is relative to a representation, computational model, resource bound, and adversary class. “Polynomial time” is a convention, not a natural kind.
- The fermion sign problem is a presentation issue: signs appear because of the chosen basis/representation; a general trivializing presentation is not known, but not ruled out.

### 1.5 Algorithm, randomness, and compression

- “The algorithm is real because we are here” is an admissibility constraint, not a derivation: it shows at least one admissible generative process exists, not that it is unique, short, or recoverable.
- Randomness is not an explanation by itself. In physical cases it is usually coarse-grained ignorance of correlations; in algorithmic information it is incompressibility relative to a chosen model. The cell/DNA example: randomness supplies variation; constraints supply retention.
- Wolfram/Conway-style rule-first presentations simulate but do not compress. A genuine compression theorem would specify:
  1. a class of problems \(C\);
  2. a lift \(L:C\to P\);
  3. an equivalence/forget operation \(E\) on \(P\);
  4. an obstruction \(O:P\to A\) such that the problem is solvable iff \(O=0\);
  5. a theorem that \(O\) is computable/small for a nontrivial class;
  6. explicit limits.
- “Lift and forget” is downstream, not bedrock.

### 1.6 Coarse-graining corrected to gluing obstruction

The sharper common operation is not “coarse-graining” as a substance but:

\[
\text{local presentations} \;\to\; \text{forget structure} \;\to\; \text{attempt to glue} \;\to\; \text{obstruction}.
\]

| Case | Local data | Proposed global representation | Obstruction |
| --- | --- | --- | --- |
| Bell/contextuality | Context-indexed outcome tables | Positive global joint distribution | Marginal incompatibility |
| Evolution | Variation + selection + memory | Constrained quotient with retention | Not a single coarse-graining |
| Relativity | Clock/light comparisons | Common additive endpoint potential? | Relational/gauge presentation |
| L1→L2 Hilbert lift | Probability/interference records | Probability-only compositional representation | Lost relative phase |

Bell is the clean model case: local probability assignments fail to glue into a global section. The obstruction is the object; no hidden global container is required.

---

## 2. Ship Experiment and the Operational Calculus

### 2.1 The primitive experiment

The primitive is not measurement. It is:

\[
\boxed{\text{Distinguish} \;\to\; \text{Separate} \;\to\; \text{Compose} \;\to\; \text{Compare}}
\]

Two ships separate, maintain internally consistent local records, reunite, and compare. Each ship carries a clock, a sandwich, and a person. At reunion, three independently calibrated local processes exhibit a common relative transformation. No global clock is consulted.

The comparison matrix under the stipulated calibration is:

\[
M=
\begin{pmatrix}
8760 & 1\\
8760 & 1\\
8760 & 1
\end{pmatrix},
\]

which has rank one. The common factor emerges from comparison of physically different processes. This suggests proper time as a candidate common invariant of calibrated local physical transformations—not a primitive container. The rank-one condition is exact for the stipulated experiment; physical universality remains to be established.

### 2.2 Adequacy and obstruction criterion

Let \(P\) be a presentation and \(\mathcal{E}\) a family of admissible experiments. Define observational equivalence:

\[
a \sim_{\mathcal{E}} b
\iff
\forall E\in\mathcal{E},\; E(a)=E(b).
\]

A proposed forgetting map \(q:P\to Q\) is adequate precisely when:

\[
q(a)=q(b) \implies a\sim_{\mathcal{E}} b.
\]

An obstruction is a finite witness:

\[
q(a)=q(b) \;\land\; E(a)\neq E(b)
\]

for some admissible experiment \(E\).

This is the general form of the projection obstruction: a presentation may forget distinctions only when no admissible experiment can recover them. When a witnessed distinction obstructs forgetting, additional representational structure becomes necessary.

### 2.3 Three physical instances

| Presentation | Local records | Proposed global representation | Obstruction |
| --- | --- | --- | --- |
| Relativity | Accumulated clock/material histories | Common additive endpoint potential | Nonzero cycle residual |
| Bell | Context-indexed outcome tables | Positive global joint distribution | Marginal incompatibility |
| Quantum | Probability/interference records | Probability-only compositional representation | Lost relative phase |

These are not identical mathematical obstructions. They are instances of the same question: does a proposed representation preserve every distinction that admissible comparison protocols can witness?

### 2.4 Minus One signature

The proposed foundational signature is:

\[
\Omega=\langle \mathrm{Glue},\mathrm{Orient},\mathrm{Polarity}\rangle.
\]

- **Glue:** admission of a confrontation through compatible ports.
- **Orient:** distinction between directions of confrontation.
- **Polarity:** opposed positions within a confrontation.

Context, composition, and residual are intended as downstream constructions. The ship experiment is one physical realization; Bell and interference are others. The remaining question is whether the three physical experiments can be constructed directly from \(\Omega\) without silently importing time, probability, vector spaces, geometry, or an external observer.

---

## 3. Sprint 1: Three-Model Research Relay

> **Topic:** Minus One / \(\Omega\)-Presentations, Carrier Elimination, Subdivision Normal Form, Cycle Rank & Raw-Ratio No-Go.  
> **Relay:** ChatGPT → DeepSeek → Gemini → ChatGPT, five circuits.  
> **Compression rule:** every researcher must remove unnecessary structure, not merely add new structure.

---

### Round 1/5 — Stage 2/3 — DeepSeek

#### Definitions

- **\(\Omega\)-presentation:** a finite set \(X\) with binary relations \(G,O,P\subseteq X\times X\). No axioms: no reflexivity, symmetry, transitivity, functionality, or closure. An isomorphism is a bijection preserving \(G,O,P\).
  - \(G(x,y)\): admissible confrontation/glue.
  - \(O(x,y)\): orientation of the confrontation.
  - \(P(x,y)\): polar opposition of positions.
- **\(\Omega\)-internal experiment:** a finite first-order sentence over \(\{G,O,P\}\) with no constants, no labels, and no equality symbol, evaluated on an isomorphism class.
- **Confrontation:** a pair \((x,y)\) with \(G(x,y)\); oriented if \(O(x,y)\); opposed if \(P(x,y)\).

#### Results

**`PROVED 1` — smallest nontrivial \(\Omega\)-experiment:**

\[
E_1:\quad \exists x\exists y\,[G(x,y)\land O(x,y)\land P(x,y)].
\]

It records whether an admissible, oriented, opposed confrontation exists. It yields only a truth value; no residual object.

**`PROVED 2` — claimed \(\Omega\) cannot define composition:**  
No \(\Omega\)-internal relation can express that \((x,y)\) and \((y,z)\) share the occurrence \(y\), because equality/identification of a middle occurrence is not in the signature.

**`CHECKED` — countermodel to sufficiency of \(\Omega\):**  
Take \(X=\{a,b,c,d\}\) and

\[
G=O=P=\{(a,b),(b,c)\}.
\]

Two otherwise identical presentations are indistinguishable by \(\Omega\)-internal experiments; external declaration of a shared port is not in \(\Omega\).

**`PROVED 3` — proposed forced extension:**  
A ternary witnessed-sharing relation \(I\subseteq X^3\), read as “\(y\) is shared between \((x,y)\) and \((y,z)\),” yields:

\[
E_2:\quad \exists x\exists y\exists z\,[I(x,y,z)\land G(x,y)\land G(y,z)\land O(x,y)\land O(y,z)].
\]

**`CHECKED` witness:** \(X=\{a,b,c\}\), \(G=O=P=\{(a,b),(b,c)\}\). In \(A_I\), \(I(a,b,c)=1\); in \(B_I\), \(I(a,b,c)=0\). \(E_1\) is true in both; \(E_2\) is true only in \(A_I\).

**`CONJECTURE`:** \(I\) is minimal among single-primitive additions. Not proved.

#### Adversarial audit 1

- `ASSUMED`: \(\Omega\)-internal experiments are equality-free and isomorphism-invariant. If equality is allowed as logical identity, composition becomes definable and \(\Omega\) may suffice.
- “Smallest” is relative to signature and formula length.
- The distinction under \(\Omega_I\) is tautological once \(I\) is added; the nontrivial content is that \(\Omega\) alone cannot distinguish the pair.
- Unresolved: whether \(I\) alone generates residual comparison, or whether comparing residuals forces an equivalence/observation primitive.

---

### Round 1/5 — Stage 3/3 — Gemini Neon 4 High

#### Results Gemini

**`REFUTED` — syntactic claim in `PROVED 2`:**  
Variable reuse is built into first-order syntax. Equality-free formulas over \(\{G,O,P\}\) already permit bound-variable reuse, e.g.:

\[
\exists x\exists y\exists z\,[G(x,y)\land G(y,z)\land O(x,y)\land O(y,z)].
\]

**`PROVED` — what \(\Omega\) actually lacks:**  
The earlier countermodel had identical structures; there was no internal difference to separate. The real limitation is **witnessed port-identity** and **orbit collapse**: automorphisms identify occurrences with no differentiating relational signature. A genuine obstruction requires two non-isomorphic enriched presentations whose \(\Omega\)-reducts agree.

**`PROVED` — insufficiency of \(\Omega_I\) for residual comparison (claimed):**  
A Boolean ternary relation \(I\) allows existential shared-middle queries via bound-variable reuse, but cannot return or bind a residual witness across separate experiments without either:

- a comparison/equivalence relation \(E_W\subseteq X\times X\) or quaternary witness-pairing, or
- witness-valued evaluation (open formulas/assignments rather than closed sentences).

**T-shirt statement:**

> **A relation is not a witness; equality is not a glue.**

#### Adversarial audit 2

- `REFUTED / BUG`: variable reuse does not require an external identification primitive.
- `WEAKNESS`: calling \(I\subseteq X^3\) “forced” by \(E_2\) is slightly circular; the real theorem is definability/expressibility.
- `ASSUMED`: that “external names are exposition only” never forbids relational distinctions; the real boundary is automorphism orbits.
- `OVERREACH`: “minimal among single-primitive additions” is undefined without fixing target semantics: closed sentences vs. open witness-returning queries.

#### Outstanding obstruction

Under witness-reified evaluation, where an experiment outputs a finite set of witnesses rather than a Boolean, what is the exact arity/signature threshold required for iterated composition and cross-experiment residual comparison?

---

### Round 2/5 — Stage 1/3 — ChatGPT

#### Mathematical advance

**`PROVED` — local equivalence need not survive composition.**  
Retain \(\Omega=\langle G,O,P\rangle\). Construct two four-element presentations with \(G=O=P=R\):

- Presentation \(A\): \(R_A=\{(a,b),(b,c)\}\) — two composable confrontations.
- Presentation \(B\): \(R_B=\{(a,b),(c,d)\}\) — two disjoint confrontations.

Both have four elements and two confrontations. Every individual confrontation has the same intrinsic relational type. Define:

\[
E_2(R)=\exists x,y,z\,[R(x,y)\land R(y,z)].
\]

Then:

\[
E_2(A)=1,\qquad E_2(B)=0.
\]

No ternary primitive \(I\) is required. What was forgotten was not an individual confrontation but the **incidence between confrontations**.

#### Adversarial audit 3

- `REFUTED`: equality adds no distinguishing power on finite structures. Counterexample: empty relational structures of cardinalities one and two are equality-free elementarily equivalent but distinguished by \(\exists x\exists y\,(x\neq y)\).
- `REFUTED`: two existential conjuncts sharing a variable do not necessarily identify two distinct witnesses; one witness can satisfy both.
- `UNPROVED`: witness reification requires an additional primitive. The finite example already distinguishes compositional behavior using \(\Omega\) alone.
- Limitation: shared incidence is supplied by the relational carrier and variable binding. It is not yet established whether this is mathematical bookkeeping or an additional operational assumption.

**T-shirt statement:**

> **The parts agree. Their compositions disagree.**

More mathematically:

\[
q(A)=q(B),\qquad E(A)\neq E(B).
\]

The new question is whether \(\Omega\) necessarily generates the admissible experiments that witness this obstruction.

---

### Round 2/5 — Stage 2/3 — DeepSeek

#### Operational reading without a global carrier

An **\(\Omega\)-record** is a local confrontation object with two local port tokens \(p,q\), unique to that record, together with internal marks \(G(p,q),O(p,q),P(p,q)\). No identity between ports of different records is assumed. An \(\Omega\)-presentation is a finite multiset of such records. An \(\Omega\)-observable is the isomorphism class of this multiset of local record types.

#### Results Deepseek

**`PROVED` — operational insufficiency of \(\Omega\) for composition.**  
Let \(r_1=(p_1,q_1)\) and \(r_2=(p_2,q_2)\) be two \(\Omega\)-records of the same local type. Consider:

- \(R_0\): multiset \(\{r_1,r_2\}\), no port identification.
- \(R_1\): same multiset plus one witnessed identification \(q_1\sim p_2\).

They have the same \(\Omega\)-observable. In \(R_1\) there is a composed confrontation along

\[
p_1 \longrightarrow q_1 \sim p_2 \longrightarrow q_2.
\]

In \(R_0\) there is none. Therefore \(\Omega\) alone does not generate shared incidence. \(G\) supplies admissibility of a local confrontation through compatible ports; it does not identify ports across records.

**`REFUTED` — unconditional necessity of ternary \(I\).**  
Under standard first-order semantics with a carrier \(X\), composition is already expressible by

\[
E_2:\quad \exists x\exists y\exists z\,[G(x,y)\land G(y,z)].
\]

No ternary \(I\) is needed; carrier identity of \(y\) supplies sharing. The earlier “ternary \(I\) is forced” is conditional on excluding cross-record identity operationally.

**`CHECKED` — smallest operational trace:**  
Two records \(r_1=(p_1,q_1)\), \(r_2=(p_2,q_2)\), both \(G\)-admissible, plus one identification \(q_1\sim p_2\). One record cannot compose; two records require at least one identification.

**`CHECKED` — \(O\) and \(P\) not forced by this obstruction:**  
The composed-confrontation experiment uses only \(G\) and port identification. Setting \(O=P=G\) was unnecessary. \(O\) and \(P\) are forced only if one demands residual orientation or polarity of the composite.

**`CONJECTURE`:** If residual orientation/polarity is required, then \(O\) and \(P\) must compose under the gluing history, and that composition law will be additional forced structure.

#### Adversarial audit 4

- `ASSUMED`: operational reading uses local port tokens and explicit identification steps. These are not in \(\Omega\). If local ports are forbidden, \(\Omega\) collapses to unanalyzable events and composition is impossible.
- Under standard first-order carrier semantics, \(\Omega\) is sufficient for \(E_2\). The claim “\(\Omega\) is insufficient” is conditional on excluding cross-record carrier identity.
- The central fork is now **mathematical describability vs. operational availability**.
- `REFUTED`: ternary \(I\) is not unconditionally necessary; a witnessed binary identification history is operationally more primitive and avoids a global carrier.
- Unresolved: does gluing history require transitive closure or equivalence closure to compare residuals? No closure is assumed; explicit witnesses are required.

#### Current irreducible state

- **Primitive signature:** \(\Omega=\langle G,O,P\rangle\), operationally read as finite multiset of local confrontation records with local port tokens; no cross-record identity unless explicitly witnessed.
- **Strongest established theorem:** Under the operational no-global-carrier reading, \(\Omega\) cannot generate composition; shared incidence requires an explicit witnessed port-identification history. Under standard first-order carrier semantics, \(\Omega\) suffices for \(E_2\), so no ternary primitive is forced. \(O\) and \(P\) are not forced by the path-vs-matching obstruction.
- **Smallest witness:** two identical local records \(r_1=(p_1,q_1)\), \(r_2=(p_2,q_2)\); \(R_0\) no identification, \(R_1\) identification \(q_1\sim p_2\). Same \(\Omega\)-observable; \(R_1\) admits a length-2 composed confrontation, \(R_0\) does not.
- **Outstanding obstruction:** Is global carrier identity admitted as internal mathematical semantics? If yes, \(\Omega\) suffices. If no, what is the minimal witnessed gluing structure—binary identification history or ternary \(I\)—and does comparing two residuals force closure or an additional observation/equivalence primitive? Also: what experiment forces \(O\) and \(P\)?

---

### Round 2/5 — Stage 3/3 — Gemini Neon 4 High

#### Carrier-Elimination Theorem

**`PROVED` — carrier identity is external notation.**  
Under the permanent constraint “no ambient physical container,” a global carrier \(X\) is external notation, not \(\Omega\)-structure. On a global carrier, writing \(G(a,b)\) and \(G(b,c)\) silently pre-identifies the right port of the first confrontation with the left port of the second via the ambient element \(b\in X\) before any experiment occurs.

Stripping the ambient carrier yields a finite multiset \(\mathcal{M}=\{r_1,\dots,r_n\}\) of disjoint local records, each with two local port tokens \(p_i,q_i\) and internal Boolean marks \(G,O,P\). Because no cross-record port identity exists in \(\mathcal{M}\), any isomorphism-invariant \(\Omega\)-observable depends solely on the multiplicity vector in \(\mathbb{N}^8\) counting how many records realize each \((G,O,P)\in\{0,1\}^3\). Therefore no carrierless \(\Omega\)-observable can distinguish an unglued pair of records from a composed chain.

Composition is operationally impossible without an explicit **witnessed binary port-gluing**:

\[
S\subseteq \binom{U}{2},
\qquad
U=\bigsqcup_{i=1}^n \{p_i,q_i\}.
\]

#### Binary Gluing Sufficiency for Residual Comparison

**`PROVED` — neither ternary \(I\) nor transitive/equivalence closure is forced.**

- **Composition** of \(r_1=(p_1,q_1)\) and \(r_2=(p_2,q_2)\) is a single binary gluing \(q_1\sim p_2\); its **residual** is the unglued boundary port pair \((p_1,q_2)\).
- **Residual comparison** of two traces \(T_1\) with boundary \((p_1,q_2)\) and \(T_2\) with boundary \((p_3,q_4)\) is achieved by adding two binary gluings closing them into a loop: \(p_1\sim p_3\) and \(q_2\sim q_4\).
- No transitive closure is assumed: if \(u\sim v\) and \(v\sim w\) are witnessed, \(u\) and \(w\) remain connected by a 2-step gluing path, not a silent direct identification.

#### 2-Record Loop Obstruction

**`PROVED` — orientation obstruction and elimination of \(P\).**  
Consider two local records \(r_1=(p_1,q_1)\), \(r_2=(p_2,q_2)\) closed by two binary gluings into a 2-cycle:

- **Coherent loop \(\mathcal{L}_+\):** \(q_1\sim p_2\) and \(q_2\sim p_1\) — head-to-tail, head-to-tail.
- **Comparison loop \(\mathcal{L}_-\):** \(p_1\sim p_2\) and \(q_1\sim q_2\) — tail-to-tail, head-to-head.

**`CHECKED` — 4-port witness:**

1. Without local orientation \(O\), i.e. if each record is an unordered pair \(\{p_i,q_i\}\), \(\mathcal{L}*+\) and \(\mathcal{L}*-\) are isomorphic: both are the unoriented 2-cycle on four ports.
2. With local orientation \(O\), each record is an ordered pair \((p_i,q_i)\). Then \(\mathcal{L}*+\) and \(\mathcal{L}*-\) are non-isomorphic: \(\mathcal{L}*+\) is a directed cycle (composition/traversal), while \(\mathcal{L}*-\) is a parallel confrontation (comparison of two co-oriented records).
3. **Compression:** Polarity \(P\) is unforced as an independent primitive. Local opposition is already carried by the asymmetry of the ordered pair \((p,q)\); relational opposition between records is carried by the gluing type. Likewise, if every record is an admissible confrontation, \(G\) is redundant with record existence.

The four-primitive signature \(\langle G,O,P,I\rangle\) compresses at this level to:

\[
\boxed{\text{oriented 2-port records }(p_i,q_i)\text{ with witnessed binary port-gluings }\sim.}
\]

**T-shirt statement:**

> **A carrier hides the glue; a 2-loop splits traversal from comparison.**

#### Adversarial audit 5

- `ASSUMED`: every local record has exactly two distinguishable local ports \((p_i,q_i)\). If a confrontation can have one port or \(\ge 3\) ports, the compression of \(P\) and \(G\) must be re-checked.
- `ASSUMED`: binary gluing is symmetric, written \(u\sim v\). If gluing is directed, \(\mathcal{L}*+\) and \(\mathcal{L}*-\) could be distinguished even without internal record orientation \(O\).
- `WEAKNESS`: \(\mathcal{L}*+\) vs. \(\mathcal{L}*-\) distinguishes traversal from comparison as a 1-bit topological invariant, not yet a quantitative or multi-valued residual such as holonomy, phase, or a nontrivial defect on longer loops.
- `REFUTED`: the inherited conjecture that \(P\) is forced alongside \(O\) by residual comparison is refuted at the 2-record level.
- `UNRESOLVED`: on a general finite gluing graph of oriented 2-port records where a port may participate in \(\ge 2\) gluings, does port-degree \(\ge 2\) force a new primitive, or do all finite obstructions reduce to cycle parity / orientation defects?

#### Current irreducible state

- **Primitive signature:** finite multiset of disjoint oriented 2-port records \(r_i=(p_i,q_i)\), together with a finite set \(S\) of witnessed binary port-gluings \(u\sim v\) between local ports. \(G\), \(P\), and ternary \(I\) are eliminated as unforced at this level.
- **Necessary assumptions:** no ambient carrier; local records have two ordered ports; binary gluings are explicit witnesses with no assumed transitive closure, associativity, identity, or invertibility.
- **Strongest established theorem:** without an ambient carrier, \(\Omega\)-observables collapse to record-type multiplicities and cannot express composition; adding explicit binary port-gluings restores composition and residual comparison, and the 2-record loop forces local orientation \(O\) while rendering \(P\) redundant.
- **Smallest explicit witness:** two oriented records \(r_1=(p_1,q_1)\), \(r_2=(p_2,q_2)\) and two binary gluings:
  \[
  \mathcal{L}*+=\{q_1\sim p_2,\;q_2\sim p_1\},
  \qquad
  \mathcal{L}*-=\{p_1\sim p_2,\;q_1\sim q_2\}.
  \]
  Same unoriented structure; non-isomorphic once oriented.
- **Outstanding obstruction:** what is the minimal finite obstruction in oriented 2-port gluing graphs that produces a non-reducible residual—a defect that cannot be resolved by re-orienting records or adding local gluings—and does it force port-branching (degree \(\ge 2\) gluings) or a non-symmetric gluing law?

---

## 4. Condensed Ledger of Established and Open Claims

| Status | Claim |
| --- | --- |
| `PROVED` / historical | The basic adequacy criterion: a forgetting map \(q\) is adequate iff \(q(a)=q(b)\Rightarrow a\sim_{\mathcal{E}} b\). |
| `PROVED` / historical | The ship experiment gives a rank-one comparison matrix for clock, biological aging, and sandwich decomposition under stipulated calibration. |
| `PROVED` / historical | Carrier identity is external under the no-ambient-container reading; carrierless \(\Omega\)-observables collapse to local record-type multiplicities. |
| `PROVED` / historical | Explicit binary port-gluing restores composition and residual comparison; ternary \(I\) and transitive closure are not forced at the 2-record level. |
| `PROVED` / historical | The 2-record loop separates traversal from comparison once local orientation \(O\) is present. |
| `REFUTED` / historical | “\(\Omega\) cannot define composition syntactically because variable reuse requires identity.” |
| `REFUTED` / historical | “Equality adds no distinguishing power on finite structures.” |
| `REFUTED` / historical | “Ternary \(I\) is unconditionally necessary for composition.” |
| `REFUTED` / historical | “Polarity \(P\) is forced alongside orientation \(O\) by the 2-record residual comparison.” |
| `CONJECTURE` | A residual orientation/polarity composition law may be forced if composites must carry residual orientation/polarity. |
| `OPEN` | What experiment, if any, forces \(O\) and \(P\) independently of the 2-record loop? |
| `OPEN` | Does port-degree \(\ge 2\) branching force a new primitive, or do all finite obstructions reduce to cycle parity / orientation defects? |
| `OPEN` | Under witness-reified semantics, what is the exact arity/signature threshold for iterated composition and cross-experiment residual comparison? |
| `OPEN` | Can the ship, Bell, and interference experiments be reconstructed directly from the compressed primitive without silently importing time, probability, vector spaces, geometry, or an external observer? |

---

## 5. Truncation Note

The supplied record ends during Round 2/5, Stage 3/3, Gemini Neon 4 High, inside the prompt for ChatGPT. The remaining relay rounds and Parts 2–4 are not present in the supplied excerpt. This condensation therefore stops at the last complete mathematical state: **oriented 2-port records with witnessed binary port-gluings**, with the 2-record loop obstruction and the open branching/port-degree question.
