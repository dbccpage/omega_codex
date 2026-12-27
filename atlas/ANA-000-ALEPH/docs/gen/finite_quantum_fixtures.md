# Can one mark serve nine questions?

There are 18 labels numbered 0 through 17. Each numbered context in the table asks for exactly one marked label. A mark belongs to its label everywhere it occurs. Cover the context labeled **8** and mark **9, 10, 15, 16 and 17**. Count the marks in contexts **0 through 7**. Then uncover context **8**.

| Context | Four labels | Context | Four labels |
|---:|---|---:|---|
| 0 | 0, 3, 8, 17 | 5 | 3, 4, 9, 11 |
| 1 | 0, 7, 9, 14 | 6 | 5, 7, 12, 16 |
| 2 | 1, 2, 8, 15 | 7 | 6, 11, 13, 16 |
| 3 | 1, 5, 10, 14 | 8 | 6, 12, 15, 17 |
| 4 | 2, 4, 10, 13 | | |

Contexts 0 through 7 each contain one mark. Context 8 contains two (15 and 17). Could moving the marks fix it? Nine rows would need nine marks counted with repetitions. Every label appears twice, so every assignment gives an **even** total. This rules out a shared solution. Lean proves the stronger result allowing arbitrary natural-number weights on labels with each row sum one. Both this theorem and the eight-row control use `propext`. The coordinates, the table, and the rule that every occurrence of a label shares one value are terms you supplied. Cabello proof (`../../../../lean4/WitnessedDifference/CabelloParity.lean`, historical path, not in current tree) · [Receipt](../../../../dag/derivations/integration/evidence/lean_receipts/wdp_cabello_parity_verification.json)

### Two paths and three paths

Give a path an integer amplitude a and read its weight as a². For two paths of amplitude 1, the individual weights sum to 2 while the combined weight is 4. Now use three paths of amplitude 1. Remove every pair contribution and restore each singleton. The residual is **9 − 4 − 4 − 4 + 1 + 1 + 1 = 0**.

Lean proves the corresponding identity for every integer-valued form B additive in both arguments, with weight B(a,a). The two-path difference consists of the two cross terms. The three-path residual vanishes. The choice of a quadratic valuation is supplied. Another reading, a³, gives residual 6 on the same three unit amplitudes. Both general quadratic identities use `propext` and `Quot.sound`. Interference proof (`../../../../lean4/WitnessedDifference/Interference.lean`, historical path, not in current tree) · [Receipt](../../../../dag/derivations/06_wdp/evidence/lean_receipts/wdp_interference_verification.json)

### What each archived fixture adds

| Project | Checked setting and boundary |
|---|---|
| `p203_composite_systems` | Rebracketing inverses preserve the three projections of a supplied product. The bridge indicator is part of the input. |
| `p204_operational_valuations` | Normalized local effects on a four-entry natural-valued composite recover the other marginal by distributivity. The valuations are chosen. |
| `p208a_path_interference` | The Gaussian-integer quadratic valuation supplies a concrete three-path identity. |
| `p208b_contextuality_nonlocality` | An odd incidence sum contradicts twice an integer. The native 18-label table above identifies where the sharing requirement enters. |
| `p208c_commutator_tomography` | Trace of a finite matrix commutator vanishes. For positive dimension over the integers it cannot equal a nonzero scalar identity. This statement allows nonzero commutators. The archive also gives specific mutually unbiased basis checks. |
| `p209a_wigner_phase_space` | Explicit finite matrices satisfy named covariance identities for the chosen order-three model. The representation is given. |
| `p209b_clifford_symplectic` | H/S-generated matrices stay inside the finite symplectic set. Quantification is over this grammar. |
| `p209c_stabilizer_codes` | Named single-X errors have the listed Steane syndromes. The stabilizers and error set are inputs. |
| `p209d_nonclassical_horizons` | The fixture’s branch count is 1,024 at ten stages. A lower bound for all classical algorithms remains a different obligation. |
| `qm_bridge` | The archive compares reversal-invariant readouts and separate versus shared choices in a parity example. Its readout and constraints are declared. |

The source register gives a line anchor and pinned blob for every Lean file in these projects. The native finite-trace obstruction uses `propext` and `Quot.sound`. Source register (`primitives__omega_codex_eschaton__research_readings__s6_4.json`, historical path, not in current tree) · Finite trace proof (`../../../../lean4/WitnessedDifference/FiniteCommutatorTrace.lean`, historical path, not in current tree) · [Trace receipt](../../../../dag/derivations/integration/evidence/lean_receipts/wdp_finite_commutator_trace_verification.json)

```mermaid
flowchart LR
    T["18 labels and nine shared rows"] --> P["Parity obstruction"]
    B["Supplied biadditive form"] --> I["Zero third-order residual"]
    W["Residual from the primitive model"] -. "weight assignment still open" .-> Q["Sector weights"]
    Q -. "additional scalar and inner-product terms" .-> H["Hilbert representation"]
```

**What remains open.** The reconstruction still needs a rule that takes the primitive residual to sector weights and justifies which scalars, phases, inner product and dynamics belong to it. The finite tables above demonstrate consequences once you choose particular structures. They supply no derivation of a Hilbert model for the primitive cosmos. The packet deliberately carries this open obligation forward. [TFQ-0355](../../../../dag/derivations/07_l1_emergence/tfq_0355_stop_at_the_open_residual_to_weight_gap_and_do_not_import_a_hilbert.md)
