# U0 to finite QM and WDP, as inputs and obstructions

program_id: finite-qm-wdp
role: program

This is a reading line over the finite-QM and WDP crosswalk. It records the algebraic generator, the Born boundary, the record boundary, and the Bell boundary as that note states them: inputs or obstructions, not a derivation from marks. The classical area-preserving flow stays in the dynamics program. The relative-state reading stays in the Everett program.

## Start

The shared U0 comparison is the pair of maps D: X → X → R and Z: R → Prop in [virtual work from primitive difference](../ana_001_to_dynamics/virtual_work_from_difference.md). N(x, y) := Z(D(x, y)) is the zero test. [The crosswalk](../ana_001_to_finite_qm_wdp/09_finite_qm_and_wdp_source_connections.md) reads later finite-QM and WDP passages against the picture sheets. Its opening sequence is declared comparisons, composable histories, signed differences, reports that may forget needed distinctions, an observer-relative pairing, a compatible quarter-turn, and conditional quantum states and transformations. Each arrow has a hypothesis. The crosswalk does not claim that the hypotheses follow from an unstructured mark.

The signed-mixing and quarter-turn steps of that sequence are the L1–Hilbert program. This line starts from the same comparison and then follows §§4–5 of the crosswalk, where the Hamiltonian result, Born, records, and Bell are given their limits.

## Steps

1. The algebraic generator (§4 of the crosswalk, and the closing section of [math sheet v5](../ana_001_to_dynamics/math_sheet_v5.md)). Supply the full matrix algebra M_d(Q(i)), its conjugate-linear adjoint, and a Q(i)-linear map δ that obeys the product rule δ(AB) = δ(A)B + Aδ(B) and δ(A†) = δ(A)†. The sheet sets S = Σ_j δ(E_{j1}) E_{1j}, replaces S by (S − S†) / 2, and puts H_0 = iS. Then H_0 is self-adjoint and δ = −i[H_0, ·], unique modulo a rational scalar multiple of the identity. The product rule is a substantial assumption. It is not obtained by showing two frames of an arrow. The result supplies no clock, no exponential flow, no physical energy, and no selected continuous interpolation. Proofs §4.3, as the crosswalk reports it, adds a visual limit: a two-label toggle has no half-step among two-label maps, and a fixed unitary full step has more than one logarithm. The endpoints do not determine the motion between them.

2. Direction after joining, as an obstruction to a report-only update (§5). Equal square reports can separate after the same mixing map. Population descent for integer matrices holds exactly when each row has at most one nonzero entry. The signed carrier, the report, and the mixing operation remain inputs. The crosswalk calls this a failure of a particular report, not a failure of all l1 geometry. The normalized rational example is ψ± = (3, ±4) / 5 with the orthogonal U displayed in the crosswalk's §7. The square report stays supplied.

3. A squared readout, inside a stated family (§5). The crosswalk's power-family fact is that (3/5)^p + (4/5)^p = 1 selects p = 2 within that family. The Pythagorean context, the power family, and the normalization requirement are inputs. The crosswalk does not call this uniqueness among all readouts. A broader trace form, as the crosswalk reports FQM §13.8.13, needs positive normalized valuations additive on all effects of the supplied rational or Hermitian matrix carrier. Matrix order and effect additivity are inputs. Projection-only rational frame additivity is a weaker boundary, and the account retains it.

4. Records, without a many-worlds selection (§5). A coherent joint state and its dephased mixture can share pointer reports and still respond differently to an admitted joint control. The joint carrier, the preparation, the coupling, the readout, and the ability to reverse the coupling are inputs. The crosswalk says this picture must not identify an entangled pure state with a classical mixture, and it does not prove many worlds uniquely. Finite equal-weight counting represents rational weights and cannot exactly represent the irrational weights the crosswalk exhibits. A branch decomposition, and any reading of counts as probabilities, stay inputs. The worlds verdict itself is the Everett program: worlds are not needed and not excluded.

5. Bell, as a stated obstruction and a stated model (§5). A positive common joint law bounds CHSH by 2. A supplied rational quantum model gives 14/5. A real algebraic model attains 2√2. The state, the tensor composition, the measurements, and the Born pairing are inputs. Physical locality and setting independence belong to the physical interpretation and are not derived here. The crosswalk notes that a minus sign changes position between sections of the source it read, and that the bounds match under a local sign relabeling.

## Terms

Parties to the generator agree on the full algebra over Q(i), the adjoint, and the product rule. Uniqueness is modulo a rational scalar identity. Parties to the squared-rule sentence agree on the power family and the normalization (3/5)^p + (4/5)^p = 1. Parties to the Bell sentence agree on a positive common joint law for the classical bound, and on the supplied models for 14/5 and 2√2. Nothing in this list selects physical energy, a clock, or a unique outcome.

The crosswalk's later corrections stay in force as limits on this line. Trace-norm shape, under all-dimensional contractivity for every CPTP channel, is fixed up to one common scale, and the domain and the normalization remain inputs. The rational turns Q/Z complete to the circle R/Z in the usual circle metric, not to the time line.

## Checked and paper

The crosswalk is a targeted reading. It says it is not a full audit of the WDP monograph, not a Lean build, and not a verification of publication history. It records SHA-256 values of the three supplied files it read and says the associated Lean code was not run there. The independent core review is preserved verbatim in the historical adversary note. This program does not edit that note and does not rerun Lean or Cargo.

The generator identities and the CHSH numbers above are the crosswalk's and the math sheet's stated results under the inputs those passages name. This program does not promote them to a derivation from the zero test alone.

## Bound

This program does not derive Born probabilities, Everett's interpretation, Bell correlations, or physical laws from marks alone.

Balance, the algebraic generator, Born, records, and Bell remain inputs or obstructions on this line. A product-rule generator on matrices is not the classical area-preserving Hamiltonian flow; that flow is the dynamics program. The historical sentence in [start_here.md](../archive/start_here.md) stays in place. This program is new text beside that package.

## Sources

- [virtual_work_from_difference.md](../ana_001_to_dynamics/virtual_work_from_difference.md), U0 comparison
- [09_finite_qm_and_wdp_source_connections.md](../ana_001_to_finite_qm_wdp/09_finite_qm_and_wdp_source_connections.md), §§4–5 and the limits in §§6–7
- [math_sheet_v5.md](../ana_001_to_dynamics/math_sheet_v5.md), the separate algebraic Hamiltonian route
- [07_l1_hilbert_source_map.md](../ana_001_to_l1_hilbert/07_l1_hilbert_source_map.md), the preceding signed-mixing line
- [the folder README](../archive/README.md), package bound
