# MUB paper claim ledger

The identifiers below refer to the [synthesis](paper.md). **Replayed** names a performed computation. **Kernel-checked** names a Lean declaration. **Supplied** identifies an input from another proof. **Open** identifies work remaining for this program. The versioned manuscript and experiment trees are in the [change log](paper_change_log.md).

## Contribution register

| Claim | Origin of the result | Contribution of this working edition |
| --- | --- | --- |
| MUB-01, MUB-02 | Noah Erlwein / Invariant Systems supplied the isolated wall and attaining witness. Erlwein’s December paper supplies the corrected center certificate, sharp continuous-family extrema and equality rays. | Omega reproduces the isolated calculation and reviews the ten author jobs. The separate comparison crate includes declared derivative Rust ports. The center jet, its kernel dimension and the cubic/quartic locus ranks now have an independent Rust census. The native center replay also checks the positive Gram correction. [Port provenance](1_mub_omega_extension/PROVENANCE.md) · [December verification](../product_paper_ripper/one_equator_three_axes/1_README.md) |
| MUB-03, MUB-06 | Manvir Jaswal and, independently, Mateo Cárdenes Wuttig and Joseph Tindall supply the triplet classifications. The latter authors supply the exceptional-matrix corner invariant. | The paper dissections check the survivor and seed indices and recompute the corner invariant. A local run of the authors’ verifier also checks the subdivision tree for seed 2312. [Evidence](../product_paper_ripper/mub6_classification/1_README.md) |
| MUB-04 | Erlwein supplies the floor used as input. The probability identity, calibration implication and rational threshold appear together in this Omega synthesis. | Exact Rust and Lean checks cover the conditional margin. [Arithmetic](../../code/rust/math/mub/agreement.rs) |
| MUB-05 | Jaswal credits Jeremy H. Carroll for the all-permutations two-circulant proof and identifies the earlier identity-permutation argument. | Omega links the preserved proof to its existing Lean pairing and derives the odd-dilation consequence. [Jaswal, p. 58](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=58) |
| MUB-07 | Erlwein supplies the quaternionic quartet, its original Lean file and the subsequent fixed-pair and extension results. | The local quartet source preserves his v1.3 bytes. Omega supplies an independent Rust entry-by-entry replay. [Native verifier](../../code/rust/math/mub/quaternionic_quartet.rs) |
| MUB-08 | Invariant Systems supplies the dimension-ten baseline. The upgrade pack names Jeremy H. Carroll as author of the 460-digit extension and Clifford census correction. | The ledger retains the extension’s numerical scope. [Package credit](1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/CITATION.md) |
| MUB-09, MUB-10 | Carroll’s MUB archive, TFQM and Anomalon supply the local research program. Omega’s source-bound six-seed theorem is separately identified as DER-16572. OpenAI supplies its own Fourier theorem, cardinality paper and Lean family bound. | The system survey traces these sources, verifies the Diţă receipt’s 17 source hashes, and distinguishes the externally supplied family bound in the local bridge. [System inventory](system_inventory.md) |
| MUB-12 | The native Omega campaign supplies this four-basis ensemble and the certificate that a positive defect is not a nonexistence proof. | The math module recomputes the potential in the same cyclotomic arithmetic and rejects a repeated basis, an altered entry, and a nonexistence reading. [Frame potential](../../code/rust/math/mub/frame_potential.rs) |
| MUB-11 | OpenAI supplies the general two-cube-value identity for Hadamard row ratios on its stated terms. | Omega supplies the sixth-root histogram lemma and executable 462-multiset census as a specialization. [Lean source](../../fm/lean/MUB/CubeFibers.lean) |

This register attributes individual results and replays. Authorship of a future joint paper requires agreement from the people named.

## MUB-01 · The isolated complex wall

**Statement** For the fixed direct product triple $T_0$, the maximum wall score is $(88+3\sqrt6)/100$ and the minimum independent-copy agreement is $(24-\sqrt6)/120$.

**Holds On (Terms)** Normalize a pure state in $\mathbb C^6$. Choose one of the three named bases uniformly and use it on both independent copies. The comparison class is every pure state for that fixed triple. The minimized cost is its probability of two matching outcomes.

**Discharges / Extends** The original attained score and positive Gram certificate bound the same optimization from opposite sides. The December paper adds the exhaustive count of 72 minimizing rays.

**Counterexamples / Excluded Scope** countermodel: The state $(I_2/2)\otimes ee^*$ with $e$ in the unused qutrit basis matches with probability $1/6$.

obstructs: Extending the lower bound to all mixed preparations.

**Lean / Rust / Receipt Pointers** [Native June replay](../../code/rust/sciences/physics/quantum_physics/mub/INVARIANT_SYSTEMS.md) · [Identical-tree December full replay](../product_paper_ripper/one_equator_three_axes/evidence/full-replay.txt). The December replay checks the 72-ray orbit and the equality-ideal ranks against the published matrix. The Lean count uses the stated evaluation and degree-propagation hypotheses. [Wall certificate](../../code/rust/math/mub/isolated_wall.rs) · [Equality locus](../../code/rust/math/mub/isolated_locus.rs) · [Lean count](../../fm/lean/MUB/IsolatedLocus.lean)

## MUB-02 · Family extrema and the center

**Statement** The named family realizes the interval $[E_-,E_+]$ in §2. The endpoint triples have 12 and 24 minimizing rays. The center has exactly 36 and floor $(861-38\sqrt3)/4554$.

**Holds On (Terms)** At each parameter minimize independent-copy agreement over all pure states modulo phase. Then vary the parameter over the paper’s domain, counting equivalent endpoints in its closed fundamental sector. Accept the analytic construction, coordinate maps and root-ordering equivalences.

**Discharges / Extends** The December certificates turn the earlier stationary center value into a sharp optimum. The family proof combines a parameter cover with all-state bounds where the quantifiers require them.

**Counterexamples / Excluded Scope** An exact value at a stationary state allows another state with a lower score. Endpoint witnesses alone also allow a lower intermediate floor. Adding 1009 × 1033 to the first eigenbasis coordinate preserves both modular reports, so the ranks alone cannot identify the exact witness.

**Lean / Rust / Receipt Pointers** [Center integer replay](../product_paper_ripper/one_equator_three_axes/evidence/center-integer.json) · [Review of all 14 numbered results](../product_paper_ripper/one_equator_three_axes/2_dag.json) · [Independent jet and locus census](../../code/rust/math/mub/center_locus.rs) · [Kernel count](../../fm/lean/MUB/CenterLocus.lean). The native indirect-attainment path checks the June witness. The new census recomputes rank 132 on the 132-by-1,048 jet, kernel dimension 916, 36 rays, cubic rank 36 and quartic rank 90 at primes 1009 and 1033. Dropping a clock class or a ray changes the census. The independent [deposited coefficient replay](../../code/rust/math/mub/check_center_witness.py) supplies the exact radicand and six coordinate pairs against which the Rust checker rejects that edit. The native replay checks Erlwein’s six Gram blocks, exact stationarity at all 36 rays, conditioning on the image and family endpoint certificates. A residual in a left-null direction can be arbitrarily small and still have no preimage. The jet-kernel dimension and the target’s vanishing jets supply the required image membership. [Center replay](../../code/rust/math/mub/t1_center_gram.rs) · [Family bounds](../../code/rust/math/mub/family_bounds.rs)

## MUB-03 · Exhaustiveness over all complex triples

**Statement** Given either cited exhaustive classification, the set of all complex floors is $[E_-,E_+]\cup\{(24-\sqrt6)/120\}$, and each such triple belongs to the continuous family or to the isolated class.

**Holds On (Terms)** Equivalence of triples preserves agreement. Cárdenes Wuttig–Tindall supply their atlas and branch certificates. Jaswal supplies his finite cover, clock criterion, descending graph and Appendix A.1 execution terms as an alternative route.

**Discharges / Extends** Extends MUB-01 and MUB-02 from the named cases. The separate nonextension of a Fourier pair yields the no-quartet corollary once the classification is supplied.

**Counterexamples / Excluded Scope** A theorem about the maximum number of bases alone leaves room for different types of triple. The four minimum-transition seed rows cannot be used on an arbitrary distinguished transition. In seed 2312, halving one leaf radius leaves part of its assigned cell uncovered and the verifier reopens the tree.

**Lean / Rust / Receipt Pointers** [Two classified routes and their dependencies](../product_paper_ripper/mub6_classification/2_dag.json) · [Independent record checks](../product_paper_ripper/mub6_classification/8_checks.py). Local enumerations cover the 1,565 Jaswal survivors and 2,775 tagged seed IDs. A local run of the authors’ verifier also closes all 16 leaves of seed 2312. The global classification still depends on the remaining certificates and the atlas arguments. [Seed 2312 replay](../product_paper_ripper/mub6_classification/1_README.md#replay-seed-2312)

## MUB-04 · A tolerance for a prospective fourth ray

**Statement** If $C_T(v)\ge L$, $|q_{Bj}-p_{Bj}|\le e$ and $L>1/6+6(r+e)^2$, then some reported entry satisfies $|q_{Bj}-1/6|>r$. With $L$ from the weakest family enclosure, $e=1/1000$ and $r=1/40$, the strict gap is $8023514353/117187500000000$.

**Holds On (Terms)** The 18 ideal probabilities form three normalized rows for the same state. Use every entry when bounding the largest absolute deviation. Arithmetic about the reported probabilities is deterministic and assumes the stated per-entry error guarantee.

**Discharges / Extends** Converts a supplied floor into a bound on the largest entry deviation, directly applicable to a candidate unbiased ray. Uniform coverage of arbitrary triples uses MUB-03.

**Counterexamples / Excluded Scope** At equality with the calculated ceiling the strict test is inconclusive. An experiment with unbounded preparation, sampling or calibration errors cannot infer this per-entry guarantee from a raw count.

**Lean / Rust / Receipt Pointers** [Exact Rust arithmetic](../../code/rust/math/mub/agreement.rs) · [Rational-list implication and strict threshold](../../fm/lean/MUB/AgreementMargin.lean) · [Commands and outputs](paper_change_log.md). The real-probability derivation is in §3. No Hilbert-space semantics or decimal floor certificate is assumed to have been formalized by the rational lemma.

## MUB-05 · Two-circulant cancellation and odd charges

**Statement** With the signed adjoint block form, the balanced charge cancels for all 20 row assignments and both matrix orientations. Every odd integer multiple cancels on this same block class.

**Holds On (Terms)** Six independent unit phases supply the first rows of the two circulants. Taking the adjoint inverts the associated phase. Each column is evaluated with the same ordering of the six row exponents.

**Discharges / Extends** Reconstructs Proposition 9.12(b) for both printed charges and factors out the reason that odd dilation preserves the result. Jaswal credits dbccpage’s earlier posted proof for (b).

**Counterexamples / Excluded Scope** countermodel: With all six phases equal to one, every even-dilation term equals one, giving unnormalized sum six.

obstructs: Extending this whole-block cancellation to all integer multiples. Arbitrary complex Hadamard matrices lack the displayed block structure.

**Lean / Rust / Receipt Pointers** [Carroll’s preserved proof](https://github.com/dbccpage/omega_codex/blob/a59dcac023119dac02f14177618e533d7f21563c/experiments/noah_invariant_systems_mub/mub6/documentation/theorem_two_circulant_parity_pairing.md) · [Finite exact Rust calculation](../../code/rust/math/mub/two_circulant.rs) · [Lean exponent permutations](../../fm/lean/MUB/TwoCirculant.lean) · [Jaswal review](../product_paper_ripper/mub6_classification/jaswal/5_dissection.md). Lean establishes equality up to permutation of formal exponent lists and preservation under scaling. The unit-phase interpretation and odd-sign argument are in §4.

## MUB-06 · The two exceptional order-six matrices

**Statement** The printed corner invariant $R$ is zero on all 400 three-row, three-column corners of $F_6$. On Tao it is zero 40 times and equals 243 on 360 corners.

**Holds On (Terms)** Unnormalized Fourier and Tao representatives; exact sixth-root entries; the invariant of Cárdenes Wuttig–Tindall’s Methods. One representative per row triple and column triple suffices for this invariant.

**Discharges / Extends** Directly checks these specializations of the reconstruction argument and the distinction between Fourier and Tao.

**Counterexamples / Excluded Scope** countermodel: Tao has both a zero corner and a strictly positive one.

obstructs: Identifying Fourier from a single zero or ruling out Tao from a single positive corner.

**Lean / Rust / Receipt Pointers** [Independent exact integer check](../product_paper_ripper/mub6_classification/8_checks.py) · [Topology review](../product_paper_ripper/mub6_classification/cardenes_wuttig_tindall/5_dissection.md). General reconstruction and connectedness remain external.

## MUB-07 · The quaternionic quartet

**Statement** Four explicit right-quaternionic bases exist in dimension six. The largest orthogonal subset of the 384 isolated rays and eight reported circles unbiased to this quartet has size two. Two of those isolated rays cannot belong to any orthogonal unbiased triple.

**Holds On (Terms)** Use the right-Hilbert inner product, the published multiplication order and the specified quartet. The unrestricted-third exclusion takes its first two rays from the isolated set.

**Discharges / Extends** The 816 surviving isolated-pair candidates partition into 624 quadratic and 192 cubic exclusions. The 96 discrete phase checks are supplemented on the four equal-sign components of $v=iu$ by five contiguous closed intervals covering $[-1/200000,1/200000]$ in the Cayley parameter.

**Counterexamples / Excluded Scope** Testing 24 phases on a circle cannot bound a function between them without further information. Whether unclassified rays supply a triple or fifth basis remains open.

**Lean / Rust / Receipt Pointers** [Native quaternionic quartet](../../code/rust/math/mub/quaternionic_quartet.rs) · [Deposited Lean proof, compiled in MUB](../../fm/lean/MUB/QuaternionicMUB6.lean) · [Quartet axiom report](../product_paper_ripper/one_equator_three_axes/evidence/quartet-lean.txt) · [Full replay including pairs and circles](../product_paper_ripper/one_equator_three_axes/evidence/full-replay.txt). The archived Gram identities concern the explicit quartet. Rust bounds the cubic on each closed interval. Lean checks the rational contradiction given the Gram, normalization, physical-trace and cubic estimates. [Interval replay](../../code/rust/math/mub/quaternionic_obstructions/circles.rs) · [Lean hypotheses](../../fm/lean/MUB/QuaternionicObstructions.lean)

## MUB-08 · Omega controls and dimension ten

**Statement** The archived fixed first-quadrant $T_0$ cover visits 177 boxes and has zero unresolved leaves. The dimension-ten search gives a high-precision critical ray and finds one antiunitary fixer in addition to the identity in its stated census.

**Holds On (Terms)** The cover uses the particular gauge and cell. The separate dimension-ten jobs use their own basis triple, finite Clifford search, numerical alignment tolerance and precision.

**Discharges / Extends** The interval cover checks a restricted region. The antiunitary case corrects the earlier reported trivial stabilizer. The 77 bounded relation searches document the range of a numerical search.

**Counterexamples / Excluded Scope** An antiunitary fixer obstructs a trivial-stabilizer inference when antiunitaries are included. Failure of bounded PSLQ leaves higher-degree or larger-height relations possible.

**Lean / Rust / Receipt Pointers** [Native module and precision contract](../../code/rust/sciences/physics/quantum_physics/mub/INVARIANT_SYSTEMS.md) · [Deposited dimension-ten findings](https://github.com/dbccpage/omega_codex/blob/a59dcac023119dac02f14177618e533d7f21563c/experiments/noah_invariant_systems_mub/0_mub_invariant_systems/mub_d10_wall/d10_findings_for_noah.md). A sharp dimension-ten global optimum remains open.

## MUB-09 · The archive and the comparator

**Statement** The research archive supplies finite models, certificate obligations and conditional transports. The pinned OpenAI comparator asks for a Fourier-vanishing result and $\mathrm{Attainable}(n)\Rightarrow n\le5$. The omega TFQM bridge takes the family-size bound as an explicit input.

**Holds On (Terms)** Track the actual source revision, concrete basis model, normalized character convention, theorem type, and every supplied premise. The upstream challenge file contains a proof placeholder. Its paired upstream solution and scope documentation have distinct roles.

**Discharges / Extends** The old modules make useful entry points for a shared program. Their local coverage, soundness and exhaustiveness premises must be retained when modules move.

**Counterexamples / Excluded Scope** R6 and R7 are recorded as `NOT_A_CERTIFICATE`. A proof of $n\le5$ allows $n=4$. Neither item discharges the local no-four theorem.

**Lean / Rust / Receipt Pointers** [Archive ledger][archive-ledger] · [Local bridge](../../lean4/Tfqm/MubOpenAIBridge.lean) · [Upstream scope](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/docs/266.md) · [Lean inventory](../../lean4/MUB/inventory.tsv).

[archive-ledger]: https://github.com/dbccpage/omega_codex/blob/a59dcac023119dac02f14177618e533d7f21563c/experiments/noah_invariant_systems_mub/mub6/mub6_claim_ledger.md

## MUB-10 · Six Diţă neighborhoods

**Statement** For each of the six specified Diţă seeds and each exactly standard-flat vector, every permitted pair of perturbed matrices has a column whose squared overlap differs from 1/6 by more than 1/40,000.

**Holds On (Terms)** Use the normalized seed columns of the DER-16572 receipt. Perturb each real and imaginary component of the twelve columns by at most 1/1000 and fix the standard basis. The vector remains exactly flat in that basis. The two other matrices can vary independently within their boxes.

**Discharges / Extends** Carroll’s preexisting Omega result discharges OWE-3528 for the six centers and their closed neighborhoods. The existential witness is a column of the given input. It also excludes a whole fourth unbiased basis there.

**Counterexamples / Excluded Scope** Dropping the neighborhood constraint and taking both matrices to be the identity makes every squared overlap of a standard-flat vector equal to 1/6. This example concerns arbitrary replacement columns. Global conclusions over arbitrary MUB triples require the separate classification and coverage premises.

**Lean / Rust / Receipt Pointers** The seventeen source digests match the Lean receipt. `six_seed_neighborhood_gap`, `six_seed_no_common_vector` and `six_seed_centers` depend on `propext` and `Quot.sound`. Two historical Rust input files have changed since their recorded interval replays. [Lean theorem](../../fm/lean/Math/DitaTorus.lean) · [Lean receipt](../../dag/derivations/integration/dita_torus_replay/DitaTorus.relocated.json) · [Recorded Rust runs](../../dag/derivations/integration/dita_torus_replay/replay.omega-mub.json) · [Source mapping](../../dag/derivations/integration/dita_torus_replay/current_sources.json)

## MUB-11 · Sixth-root cube fibers

**Statement** For counts of sixth roots in exponent order, vanishing of both the first and second power sums is equivalent to equality within each parity class of counts. Both cube fibers have zero sum. For six entries exactly three histograms meet these conditions.

**Holds On (Terms)** The roots are powers of a primitive sixth root and the multiplicities are nonnegative integers. The two moments are inputs. Distinct rows of a Hadamard whose entrywise square is also Hadamard provide these moments for their row ratios.

**Discharges / Extends** The upstream Hadamard cube-fiber theorem gives the broader phase statement on two cube values. This edition gives an independent finite specialization and enumerated regression check in Omega’s own arithmetic.

**Counterexamples / Excluded Scope** Three copies each of 1 and −1 give zero first moment, second moment six, and sum three on the positive cube fiber. First-moment orthogonality alone cannot justify the inference.

**Lean / Rust / Receipt Pointers** `zero_moments_iff`, `cube_fibers_cancel` and `six_entry_histograms` depend on `propext`, `Classical.choice` and `Quot.sound`. `first_moment_alone` uses none. The CLI checks all 462 histograms using exact cyclotomic arithmetic. [Upstream proof](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/Hadamard/CubeFibers.lean#L172-L178) · [Lean specialization](../../fm/lean/MUB/CubeFibers.lean) · [Rust census](../../code/rust/math/mub/cube_fibers.rs)

## MUB-12 · Frame potential of one candidate quartet

**Statement** The standard identity basis, together with the Fourier, chirped Fourier and Tao phase matrices each divided by $\sqrt6$, has order-2 frame potential 45. The chirped matrix has entries $C_{rj}=\zeta_6^{rj+2r^2}/\sqrt6$ for $0\le r,j<6$. The ideal value for four mutually unbiased bases in dimension six is 36, so the defect on this ensemble is 9. The total lies above the Welch bound $192/7$. The nonexistence flag stays false.

**Holds On (Terms)** The space is $\mathbb C^6$. Each of the four bases is orthonormal. The potential sums the fourth powers of all pairwise inner-product moduli, including the pairs inside each basis. The ideal value is $k(d+k-1)$ at $k=4$ and $d=6$.

**Discharges / Extends** Recomputes the native campaign's fixed four-basis ensemble. It does not extend to a census of all quartets, and it does not discharge an external cardinality theorem.

**Counterexamples / Excluded Scope** Replacing Tao's basis by a second Fourier basis gives total 50 and is rejected. Adding 1 to the first identity coordinate gives total 315 and destroys orthonormality. Reading the defect 9 as a proof that no quartet exists is rejected.

**Lean / Rust / Receipt Pointers** `ideal_order_two_potential`, `ensemble_defect`, and `candidate_exceeds_welch_bound` depend on no axioms. The Rust census evaluates the ensemble and the three failing controls. The native campaign file remains in place. [Lean counts](../../fm/lean/MUB/FramePotential.lean) · [Rust census](../../code/rust/math/mub/frame_potential.rs) · [Native campaign](../../code/rust/sciences/physics/quantum_physics/mub/native/mub6_frame_potential.rs)

## MUB-13 · Product-state ceilings and conditioning

**Statement** For aligned product settings with a complete smaller-factor chain, every pure product state has score at most $(d-a)/(d-1)$. When a large-factor state is unbiased to every used large-factor basis it attains the ceiling with any small-factor ray. At the conditioned six-dimensional triple there are exactly six attaining product rays.

**Holds On (Terms)** Use the centered-projector score, $d=ab$, and $a+1$ matched settings. At the indirect triple use its specific conditional qutrit bases.

**Discharges / Extends** The complete-chain collision identity gives the inequality. Equality on every occupied branch gives the indirect count.

**Counterexamples / Excluded Scope** The entangled isolated witness exceeds the dimension-six product ceiling of $4/5$. This obstructs using a product optimum as an upper bound for all pure states.

**Lean / Rust / Receipt Pointers** [Direct proof](1_mub_omega_extension/public-export/docs/PRODUCT_CEILING_LAW.md) · [Conditioned proof](1_mub_omega_extension/public-export/docs/UNALIGNED_CEILING_NOTE.md) · [Native guide](../../code/rust/sciences/physics/quantum_physics/mub/INVARIANT_SYSTEMS.md)

## MUB-14 · The Weyl board cap

**Statement** The twelve full lines of the six-dimensional Weyl board admit exactly 24 maximal almost-disjoint triples. A family of four such lines is impossible.

**Holds On (Terms)** Lines are order-six cyclic subgroups of the phase space. Compatible lines intersect only at the identity. The optimization counts such lines with fixed phase space and equivalence.

**Discharges / Extends** Each line identifies one cell of the three-by-four CRT board. The row and column projections of any compatible family are injective.

**Counterexamples / Excluded Scope** The nine disjoint classes of the three-qubit board use another phase space. Arbitrary six-dimensional bases need an argument placing them on the Weyl board before the cap applies.

**Lean / Rust / Receipt Pointers** [Finite theorem and dependencies](1_mub_omega_extension/public-export/lean/README.md) · [Board construction](1_mub_omega_extension/public-export/docs/ICHING_GO_BOARDS.md)

## MUB-15 · The twelve-to-twenty-four dimensional lift

**Statement** Every lifted code-sector vector satisfies $23(1-f_{24})=11(1-f_{12})$ in the induced rooms. The unrestricted wall scores satisfy $23(1-W_{24})\le11(1-W_{12})$.

**Holds On (Terms)** Use the specified Pauli code, the four matched settings, the Clifford equivalence to the smaller room and the normalized residual score. Each unrestricted supremum ranges over pure rays in its own room.

**Discharges / Extends** A halved, doubled-multiplicity probability profile gives the sector identity. Taking the supremum over a class containing that sector gives the inequality.

**Counterexamples / Excluded Scope** A better state outside the sector would make the global inequality strict. Equality of the two measured deficiencies to about 50 digits leaves that possibility open.

**Lean / Rust / Receipt Pointers** [Lift construction and mixed exact/numerical checks](1_mub_omega_extension/public-export/python/mub6_lift_law_lemma.py) · [Evidence packet](1_mub_omega_extension/public-export/evidence/lift-law-lemma-2026-06-12.json)
