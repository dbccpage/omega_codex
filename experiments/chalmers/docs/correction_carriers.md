# Which subsystem carries one correction?

The same three-qubit chain yields three subsystem answers depending on readout time: middle register alone, a three-register relation, or any single register later, differing from the smallest fixed subsystem retaining the distinction across all prior cuts. [Condensed argument](Chalmers_condensed.md)

## The two encounters

An incoming cue carries fair bit $s$ in $|\psi_s\rangle=(|0\rangle+(-1)^s|1\rangle)/\sqrt{2}$. Computational-basis counts give $(1/2,1/2)$ for both $s$, whereas a Hadamard gives $(1,0)$ vs $(0,1)$, so the post-Hadamard law cannot be computed from the first count table alone (measuring and discarding would erase the sign). [QM–020](https://github.com/dbccpage/omega_codex/blob/dcbd8e481d7ba1ed4b1559dfb8f4df2bc70cdd70/dag/derivations/08_l1_to_l2/sources/qm_020_born_normalization_and_conditional_hilbert_lift.md#L1383) normalizes weights $w_i$ and supplies the optional Hilbert phase lift $c_i=\sqrt{w_i}e^{i\theta_i}$; states, gates, phase reference, and Born weights are external inputs.

Chain $A$–$B$–$C$ starts in $|000\rangle$; cue $s$ swaps into $A$ and departs in $|0\rangle$, starting the clock. Let $F=\mathrm{CNOT}_{B\to A}\mathrm{CNOT}_{B\to C}$. Each trial runs one fixed pulse schedule:

| Network proper time | 1 | 3 | 5 | 7 | 9 | 11 |
|---|---|---|---|---|---|---|
| Gate | SWAP A,B | $F$ | $F$ | $H_B$ | $F$ | $H_A H_B H_C$ |

At readout, fresh probe $|\psi_q\rangle$ ($q$ fair, independent of $s$) enters a Hadamard, passes selected $X/Z$-port CNOTs, and outputs $s\oplus q$ (`keep`/`withdraw`) via one fixed circuit for all $(s,q)$. For sequential-probe causal caveats (`AB-WAVE2-01`/`08`: a sequential $A\to B\to C$ probe carrying $s$ reaches `1`, whereas $s$-blind sequential probes stay $\le 3/4$ and spacelike readouts cap local mixtures at `3/4`), see [`unified_experiment_protocol.md`](unified_experiment_protocol.md) and [`CH-04`](../paper_claim_ledger.md#ch-04).

## Search, erasure and ties

- **Task:** Return $s\oplus q$ across all four $(s,q)\in\{0,1\}^2$ pairs using one fixed port circuit.
- **Comparison class:** All $2^3=8$ register subsets (including $\varnothing$), scanning allowed $X/Z$ port parities and output polarities.
- **Cost measure:** Subset cardinality $|S|$ achieving zero error (`1` vs `1/2` chance; every losing subset has identical reduced states for $s=0,1$, capping any joint measurement at `1/2`).

| Outer gap | Inner gap | At readout | At every cut | Erase for chance |
|---:|---:|---|---|---|
| 3 | 2 | B | AB | B |
| 6 | 4 | ABC | ABC | A or B or C |
| 18 | 12 | A or B or C | ABC | ABC |
| 6 (flat control) | 6 | B | ABC | B |

At time `2`, $B$ holds $|\psi_s\rangle$ (fixed set `AB` includes $A$'s earlier span). At time `4`, the state is $(|000\rangle+(-1)^s|111\rangle)/\sqrt{2}$: tracing out any one site erases coherence, while $X_A X_B X_C$ recovers $(-1)^s$. At time `12`, $|\psi_s\rangle^{\otimes 3}$ gives three orthogonal copies (any one site suffices at readout; `ABC` is still needed across all prior cuts). Irrelevant fair replay $|\psi_r\rangle$ drops accuracy to `1/2`; resetting the minimal candidate to $|0\rangle$ before readout drops it from `1` to `1/2` (except resetting only $A$ at `12` leaves $B,C$ intact).

## Timed by two proper clocks

With emitter at $16L/7$ and compact apparatus at $4L/3$ in Schwarzschild ($c=L=1$), static clock rates are $3/4$ and $1/2$ (`2/3` ratio) across symmetric inward null rays ([Manipulation / clock model](../paper.md#4-which-spacetime-history-does-the-duplicate-get)). In both static $t$ (gap `8`) and rescaled $u=(r/L)t$ (`128/7` at emission, `32/3` at reception), outer gap `6` selects inner proper time `4` (`ABC`); flat Minkowski at the same radii selects time `6` (`B`). Each cut runs on its own trial. Run exact integer/rational verification with [`correction_carriers.py`](../code/python/correction_carriers.py); an independent 2-bit-per-site classical model matches all `3,584` probe distributions via [`classical_control.py`](../code/python/classical_control.py).
