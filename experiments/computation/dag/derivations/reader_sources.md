# What the equal/different readout preserves

**Statement**

One question from Jeremy H. Carroll’s *Projection Obstruction for Factorized States* applies at the first steps of this DAG. Can two underlying configurations give the same report now and different reports after the allowed next step? Such a pair disproves the existence of an update on reports alone. For a fixed, total step `T` and report `q`, any proposed update `g` must satisfy `q(T(x)) = g(q(x))` for every configuration. Tracking individual configurations and predicting their next report are different tasks.

**Holds On (Terms)**

The supplied U0 has a carrier, a fixed-point-free partner involution and single-orbit coverage. Bare pole exchange changes every pole, but an exchange-invariant unary report on that orbit is constant. The construction credited to `experiments/z_jhc/fugu.md` adds unordered pairs **with repetition**, a directed noninjective equivariant update, and an initial state in the equal class. A computable equal/different report also uses decidable equality. The two equal starting states are exchanged. Their class is invariant and neither member is fixed. Specifying which representative was prepared is additional information.

**Discharges / Extends**

| Configuration | Pole exchange | Report now | Allowed update | Report after |
| --- | --- | --- | --- | --- |
| aa | bb | equal | mixed | different |
| bb | aa | equal | mixed | different |
| mixed | mixed | different | mixed | different |

The projection forgets which equal pair was prepared. It predicts the next report exactly because all three inputs reach the mixed pair. The mixed pair is already fixed, so the report “different” alone cannot distinguish “started mixed” from “took the step from equal”. That interpretation requires the initialization term. The canonical bridge proves existence of a suitable before-state in `Prop`. Selecting a pole or measuring an actual run requires its own terms.

Carroll’s paper (version 6.9.26, CC BY 4.0, source `SRC-2f5f7cf7e6f67eaf`) makes a related distinction for a retraction Π. Section 3.4 separates instantaneous normal leakage, the finite-time difference between an evolved state and its retraction, and failure of the projected evolution to compose. Section 6.1 gives a two-qubit example with product-of-marginals retraction. For the evolution from |00⟩ under J X⊗X and |Jt| ≤ π/4 the paper computes a trace-norm defect of 2|cs| + 2c²s² with c = cos(Jt) and s = sin(Jt). At Jt = π/4 both one-qubit marginals are maximally mixed while the joint state is pure. The defect is 3/2 in trace norm. That calculation motivates choosing the retained observable at each DAG step. The finite latch is a separate discrete construction.

**Counterexamples / Excluded Scope**

- If aa stays aa while bb moves to mixed, the two equal starts give different next reports. This alternative drops exchange equivariance. It exhibits exactly the premise the prediction needs.
- On ordered pairs the exchange has two free orbits. There are 16 equivariant self-maps, eight noninjective. On unordered pairs with repetition there are three equivariant self-maps, one noninjective. On the bare two poles both equivariant self-maps are injective.
- Projection by itself supplies neither an update nor a bound on the cost of predicting it. This slice leaves programmable execution, P versus NP, and computational irreducibility open.

**Lean / Rust / Receipt Pointers**

The [replay record](witnessed_latch_evidence.json) identifies the frozen Lean sources, transitive imports and the axiom dependencies of each queried declaration. The Lean input modules are `WitnessedInternalTransition`, `CanonicalU0Bridge` and `WitnessedTransitionSupportBridge`. The last module includes a second change of terms. Unit natural weights on the two equal starts give mass two. Signed integer weights +1 and −1 on those same starts cancel at the observed boundary. The [Rust checks](../../rust/src/witnessed_latch.rs) enumerate every self-map of the two-, three- and four-state fixtures. The [replay command](../../code/claims/witnessed_latch.py) also verifies the saved prompt, reply and receipt bindings. Provider metadata identifies the returned model as `sanitized-fixture`.

## Two pulses with the same interaction

Start in |00⟩. Set Jt = π/4 in Carroll’s §6.1, so the pulse is U = (I − i X⊗X)/√2. After one pulse the joint state is (|00⟩ − i|11⟩)/√2. Either qubit has the local density matrix I₂/2. Replacing the joint state by the product of those two reports gives I₄/4.

Apply the same pulse again. The coherent state becomes −i|11⟩, so either qubit now reads 1 with certainty. The product reconstruction stays I₄/4 under unitary conjugation, so either qubit reads 1 with probability 1/2. The two preparations had identical one-site density matrices before the second pulse. No function taking only those matrices as input can return the correct next one-site marginals for both. Equivalently, evolving for two pulses and then taking the product of marginals differs from taking that product after each pulse. This specializes the two compositions in §2.2 to the Hamiltonian in §6.1.

The [Lean calculation](../../lean/ComputationReview/TwoPulseProjection.lean) uses Gaussian integer matrix numerators with the denominator tracked at each step. Three closed declarations check equality of the first marginals, both exact final density matrices, and inequality of the next marginals. All three print an empty axiom list. The [Rust calculation](../../rust/src/two_pulse_projection.rs) independently multiplies the full 4 × 4 matrices and traces out each qubit. Preparation, a two-qubit tensor product, unitary evolution and the probability readout are supplied here. Deriving those terms from U0 and measuring a device remain open. [Verification record](two_pulse_evidence.json)

## Where Reader E’s source pointer goes wrong

The [reader reconciliation](reader_source_evidence.json) gives a digest span, index line, full source path, Git revision and blob for each of 307 entries. The five readers contributed 39, 39, 67, 67 and 95 entries. The published manifest supplies 273 pointers. For 272 the path agrees with the intake directory. An additional 34 entries can be located at the primary revision using the original directory structure. These links establish identity and make each underlying claim inspectable. Full reading of the digest bodies and the sources they cite is tracked separately.

Reader E lines 547–553 and index line 281 identify the OWE-05 occurrence-license dossier. Its folder label, open obligation and shared-endpoint example match the dossier-specific ledger. The published pointer leads to the global ledger with the same basename. The reconciliation retains the published pointer and the local correction, each with its distinct Git blob. This matters for the computation root because OWE-05 leaves open the license to supply an occurrence. [Dossier ledger](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/owe_05_occurrence_license/CLAIM_LEDGER.md) · [Published target](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/CLAIM_LEDGER.md)

The [dated source supplement](../../sources/2026-11-27-supplement.json) records 641 visible paths in the seven named directories at the comparison checkout. Of those, 581 matched the original bytes, 23 were new paths, and 37 were new versions of inventoried paths. One version differs solely by line endings. The original hashes and their historical reviews continue to identify the exact bytes that each receipt used.

AuthorityEffect None
