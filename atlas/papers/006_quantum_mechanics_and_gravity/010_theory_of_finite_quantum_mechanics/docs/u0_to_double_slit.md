# U0 to the Double Slit: Overlap, Complementarity, and the Eraser

**AuthorityEffect:** None.

**Scope:** Package reading of slit overlap, visibility and distinguishability, rational dilation, the quantum eraser, and the typed non-establishments DS-05, DS-06, and DS-07. Executable witnesses for this edition live in this package. Historical experiment notes stay as origin records.

**World predicate:** $\mathcal{W} \notin \operatorname{args}(\operatorname{Pred})$. Adjoining a world label or its negation leaves the trace predictions of the witnesses below unchanged.

---

## Terms

| Tag | Role |
|---|---|
| Terms | Rational weights, a coherence factor, and a finite record space are supplied. |
| holds_on | Exact `int` and `Fraction` arithmetic in the controls named below. |
| supplies_terms | Detector overlap, a phase, and the choice of embedding are inputs. |
| Receipt | Script receipt `double_slit_complementarity` with `AuthorityEffect=None`. |
| Derived [Lean 4] | [`lean4/finite_qm_core/FiniteQM/EverettAndSlit.lean`](../../lean4/finite_qm_core/FiniteQM/EverettAndSlit.lean) |
| Witnessed [Python] | [`code/python/double_slit_complementarity_control.py`](../../code/python/double_slit_complementarity_control.py) |
| Witnessed [Rust] | [`code/rust/finite_qm/src/lib.rs`](../../code/rust/finite_qm/src/lib.rs) |
| Supplied | External articles whose full text was not ingested. |
| Refuted | The claim that a double-slit fringe forces the scalar field to be $\mathbb{C}$. |
| Open | Outcome selection, pointer basis, Gleason at dimension at least 3, and the OWE list in §7. |

Sibling chains: [`u0_to_everettian_qm.md`](u0_to_everettian_qm.md), [`u0_to_finite_qm_wdp.md`](u0_to_finite_qm_wdp.md).

---

## 1. DS-01 and DS-02 — phase-blind weights

**Terms.** A finite amplitude vector $c$ has sector weights $w_i = |c_i|^2$. The simplex projection forgets phases. Exponent $p = 2$ is not selected by the weight simplex alone. It enters when a linear norm-preserving mixer can still interfere.

**holds_on.** Row sparsity: a matrix descends to a population map on every input if and only if each row has at most one nonzero entry. The identity has that shape. The block $(3/5, -4/5; 4/5, 3/5)$ does not. That sparsity check is Witnessed [Python] in [`code/python/wdp_generator_crosswalk_control.py`](../../code/python/wdp_generator_crosswalk_control.py) (`at_most_one_nonzero_per_row`).

---

## 2. DS-03 — visibility and distinguishability

**Statement.** For nonnegative weights $w_1, w_2$ with $W = w_1 + w_2 > 0$ and a coherence factor whose square is $g \in [0, 1]$,

$$
V^2 = \frac{4 w_1 w_2 g}{W^2}, \qquad D^2 = 1 - V^2,
$$

so $V^2 + D^2 = 1$ when the detector is pure. Clearing the common denominator is the integer identity

$$
4 w_1 w_2 g + (W^2 - 4 w_1 w_2 g) = W^2.
$$

**Derived [Lean 4].** `slit_visibility_duality_polynomial` in [`EverettAndSlit.lean`](../../lean4/finite_qm_core/FiniteQM/EverettAndSlit.lean).

**Witnessed [Python] and Witnessed [Rust].** `cleared_duality` and `complementarity_squares` in the Python control; `double_slit_visibility_duality` in the Rust crate.

**Receipt.** Equal priors $w_1 = w_2 = 1/2$ and $g = 1$ give $V^2 = 1$ and $D^2 = 0$. Priors $(w_1, w_2) = (9/10, 1/10)$ and $g = 1$ give $V^2 = 9/25$ and $D^2 = 16/25$, hence $V = 3/5$ and $D = 4/5$. The cleared integers $(w_1, w_2, W, g) = (9, 1, 10, 1)$ give $36 + 64 = 100$. `slit_pythagorean_9_1_10` records that sum.

**Mixed detector.** Priors $9/10$ and $1/10$, detector $\operatorname{diag}(3/4, 1/4)$, and a controlled phase flip give phase factor $\operatorname{Tr}(\rho Z) = 1/2$. Visibility comes from the interference formula with coherence square $1/4$, so $V^2 = 9/100$. Distinguishability comes from $D = \lVert w_1\rho - w_2\rho\rVert_1$, so $D^2 = 16/25 = 64/100$. The sum is $73/100$ and the gap is $27/100$. `controlled_phase_flip_gap` keeps those two calculations separate. `mixed_detector_gap` is the same arithmetic with the scale $1/4$ supplied directly. `slit_noisy_attenuation_gap` is Derived [Lean 4] for the integers $9 + 64 = 73$ and carries no detector hypothesis. The sum falls strictly below $1$. That is a finite gap, not a continuum decoherence theorem.

Jaeger, Shimony, and Vaidman (Phys. Rev. A **51**, 54, 1995) and Englert (Phys. Rev. Lett. **77**, 2154, 1996, doi:10.1103/PhysRevLett.77.2154) are Supplied. Their full texts were not ingested. The package checks the rational identity above. It does not re-derive their continuum arguments.

---

## 3. DS-04 — dilation, Kraus dephasing, and the eraser

**Dilation.** The real block operator

$$
U = I_2 \oplus \frac{1}{5}\begin{pmatrix} 3 & -4 \\ 4 & 3 \end{pmatrix}
$$

satisfies $U U^{\mathsf{T}} = I$. `dilation_block` and `dilation_is_orthogonal` compute that product. They do not return a stored Boolean in place of the multiply.

**Kraus steps.** $K_0 = \operatorname{diag}(1, 3/5)$ and $K_1 = \operatorname{diag}(0, 4/5)$. Starting from the projector with every entry $1/2$, the off-diagonal entry is $3/10$ after one step, $9/50$ after two steps, and $27/250$ after three steps. `kraus_step` and `dephasing_off_diagonals` perform the matrix product.

**Eraser marginals.** For rational amplitude $a$, partner $b$, and phase $p$,

$$
(a + p b)^2 + (a - p b)^2 = 2(a^2 + p^2 b^2).
$$

**Derived [Lean 4].** `eraser_marginals_sum_flat`, for every integer amplitude, partner, and phase. **Witnessed [Rust].** `quantum_eraser_flat_sum` returns the plus term, the minus term, and the flat target $2 f_U$. For $a = b = p = 1$ the triple is $(4, 0, 4)$, and the two marginals sum to the flat target. **Witnessed [Python].** `eraser_marginals`. The unconditional weight is $q I_+ + (1-q) I_-$. The outcome probability $q$ is an extra input. `eraser_unconditional` checks that $q = 1/2$ returns $f_U$ and that $q = 1/4$ does not.

Scully, Englert, and Walther (Nature **351**, 111, 1991), Storey, Tan, Collett, and Walls (Nature **367**, 626, 1994), and Kim, Yu, Kulik, Shih, and Scully (Phys. Rev. Lett. **84**, 1, 2000, quant-ph/9903047) are Supplied. Full texts were not ingested. The local claim is the rational sum identity.

**Coherent reversal versus record discard.** On the ordered amplitudes $(3, 0, 4, 0)$ the off-diagonal product is $12$. One CNOT, control on the system bit and target on the record bit, sends the vector to $(3, 0, 0, 4)$ and the off-diagonal to $0$. A second CNOT restores $(3, 0, 4, 0)$ and the off-diagonal $12$. Discarding the record keeps populations $(9, 0, 0, 16)$. Resetting the environment mass onto the zero record and applying the same CNOT stays at $(9, 0, 0, 16)$. That vector is not the coherent population tuple $(9, 0, 16, 0)$.

**Derived [Lean 4].** `coherent_reversal_restores_offdiag`. **Witnessed [Python].** `coherent_reversal_witness` in [`code/python/everettian_deutsch_wallace_control.py`](../../code/python/everettian_deutsch_wallace_control.py).

---

## 4. DS-05, DS-06, and DS-07 — typed non-establishments

These are Derived [prose], checked by `non_establishment`.

- **DS-05.** The overlap formula has no consciousness parameter. A fringe does not establish consciousness.
- **DS-06.** A screen distribution does not separate an unsimulated world from a simulation that writes the same distribution.
- **DS-07.** Expanding a sum into branches does not establish many worlds.

An unknown tag raises `ValueError`. A Boolean tag, including a `bool` passed where an integer might otherwise be accepted, raises `TypeError`, because `bool` is a subclass of `int` and is refused before the integer branch. The world predicate stays outside the arguments of Pred. Worlds are not needed for these predictions and are not excluded by them.

---

## 5. QM_094 downgrade and the QM_091 retag

**QM_094 / DS-QM094 (downgraded).** Finite relative states give an isometric refinement of an overlap. They do not establish an ontological many-worlds verdict. The monorepo declaration DER-24425 (`ds_qm094_everett_reduced_state_overlap_isometric_refinement_and_collapse_refutation`, OWE-4425) and DER-24440 (`ds_qm094_everett_relative_state_and_qm101_threshold_five_obligations`, OWE-4440) are cited. This package does not re-implement them and does not promote the local slit polynomial into those theorems.

**QM_091 (retag, scope fence).** The slit duality, the eraser sum, and the reversal witness do not decide a Deutsch decision theorem, an Everett ontology, or a threshold theorem. A decision argument that assumes the probability rule does not establish that rule. Appendix-style audits of that circle stay Supplied. The retag is recorded in the claim ledger, Part 4.

---

## 6. Draft-audit firewall

**Refuted.** A double-slit fringe does not force the scalar field to be $\mathbb{C}$. Stueckelberg (1960) and Renou, Baumer, Boreiri, Cavalcanti, Gisin, and others (Nature **600**, 625, 2021, arXiv:2101.10873) are the Supplied literature for that refusal. Full texts were not re-verified here beyond the citation.

The same fence keeps the following items from being read as consequences of the slit witnesses:

- The finite canonical-commutation trace obstruction: the trace of a commutator is zero, so $[X, P] = c I$ fails in finite dimension.
- Stone's theorem: a rational rotation can have infinite order and still fail to select a unique continuous logarithm.
- Collapse-model scaling in the sense of Bassi, Lochan, Satin, Singh, and Ulbricht (2013) is Supplied. It is not a theorem of this package.
- The WDP checklist CH00–CH22 is a lookup of source claims. It is not re-derived here.
- GenesisDerivation declarations in the monorepo are cited, not copied.
- The internal-observer equivocation is refused: an observer inside a record does not, by that placement alone, turn a finite overlap into a probability rule or a world ontology.

QM_020, QM_060, and QM_122 remain cited fences from the earlier monograph. They are not reopened by the slit arithmetic.

---

## 7. Open

OWE-3885, OWE-3008, OWE-3067, OWE-3135, OWE-3513, and OWE-4851 stay Open. The narrowest claim in this note is the cleared integer duality, the three-step rational dephasing, the eraser sum, and the reversal-versus-discard comparison.

**Receipt.** `receipt=double_slit_complementarity`, `AuthorityEffect=None`.
