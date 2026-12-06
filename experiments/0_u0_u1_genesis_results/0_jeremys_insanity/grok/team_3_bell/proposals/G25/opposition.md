# G25 opposition

AuthorityEffect: None. Reader 2 against the G25 packet. The target claim is the Wigner sum `3/5 + 4/5 + 4/5 − (−3/5) = 14/5`, together with inequality of `(3/5, 3/5, 4/5, −4/5)` and `(3/5, 4/5, 4/5, −3/5)`.

## What does not break

The arithmetic stands:

```text
3/5 + 4/5 + 4/5 − (−3/5) = 14/5.
```

`dag_witnesses.rs` forms that sum from four rationals and checks equality with `14/5`. The lines that do so contain no operators. The test at lines 1041–1042 expects the array `[3/5, 4/5, 4/5, −3/5]` and the CHSH value `14/5`.

The two tuples differ. The second coordinate is `3/5` in the Q2 record and `4/5` in the Wigner record. The fourth coordinate is `−4/5` in the Q2 record and `−3/5` in the Wigner record. Inequality of the tuples stands.

## What breaks

**The arithmetic sum is not the operator product in the same Rust file.** `evaluate_wigners_friend_chsh` does build lab operators, including `B1 = (4/5) Z_bar − (3/5) X_bar`, and then traces. That construction is a different text from the four-term sum in `dag_witnesses.rs`. The brief allows a product only when the packet builds the four numbers from those operators. If G25's stated claim is the sum, the sum is not that product. If the packet silently treats line 453 as a replay of the 16-by-16 traces, the identification fails: one side names `rat(3, 5)`, `rat(4, 5)`, `rat(4, 5)`, and `rat(-3, 5)` only. This opposition does not recompute either product. Q2's stored direction for the last observable is `(3Z − 4X)/5`, which is not the Wigner `B1` label above. Different labels are not a license to multiply them here.

**Two tuples with one sum are not all the tuples with that sum.** The three correlator tuples are different objects that can share a sum:

```text
Q2     = (3/5, 3/5, 4/5, −4/5)
Wigner = (3/5, 4/5, 4/5, −3/5)
S19    = (4/5, 4/5, 4/5, −2/5)
```

Each has CHSH value `14/5`. G25 separates the first from the second. It does not make the third disappear, and it does not make the constant loss `(3/20, 3/20, 3/20, 3/20)` into either tuple. A packet that stops at "the Wigner tuple is the 14/5 object" fails on `S19`, whose first coordinate is `4/5`, not `3/5`.

**The shared sum is not the quantum bound.** The Wigner test records `wf_chsh_squared = 196/25` and a flag whose source is the strict comparison `s_wf_sq < 8`. Strict inequality is not attainment of `2√2`. Section 19.11 has the same sum and is refused, by the monograph, as a placement in the quantum set. `chsh(1, 1, 1, −1) = 4` is not the Wigner value. `14/5 ≠ 4`, and `4 * 4 > 8`, so `4` is not the conditional bound `S^2 ≤ 8`.

**`14 * 14 < 8 * 25` is not a density matrix.** It is `196 < 200`. The Wigner state matrix and the Q2 Bell projector, where those files declare them, are not this integer sentence. The sentence has no entries. It does not become `ρ` by being true of the square of a sum that both tuples happen to have.

## Narrow remainder

The parties can check one operator-free rational sum and one coordinatewise separation between the Q2 tuple and the Wigner tuple. They cannot check a Pauli product from that sum, a unique 14/5 object, a quantum bound equal to `4`, or a density matrix equal to `196 < 200`.

## Sources opened

- `code/rust/wdp/dag_witnesses.rs`, lines 441–456.
- `code/rust/sciences/physics/quantum_physics/verification/quantum_import_finite_maps/finite_qm_expressibility_and_measurement.rs`, lines 598–622 and 1041–1045.
- `atlas/archive/001_witnessed_difference_programme/evidence/q2_reconstruction_package_receipt.json`, lines 14–20 and 39–42.
- `atlas/archive/001_witnessed_difference_programme/witnessed_difference_programme.md`, lines 7880–7886.
- `fm/lean/Math/WitnessedDifference/ReconstructionClassification.lean`, lines 18–23.
- `fm/lean/EmpiricalModel.lean`, lines 160–161.
- `fm/lean/Archive/RationalChshGluing.lean`, lines 178 and 293–294.
