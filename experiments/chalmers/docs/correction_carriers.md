# Which subsystem carries one correction?

The same three-register chain gives three answers. At one readout only the
middle register can correct a fresh probe on its own. At another readout the
correction lives in a relation among all three registers. Later each register
can make it independently. A subsystem that can act now and a fixed subsystem
that retained the distinction through the whole interval can have different
sizes. [Condensed argument](Chalmers_condensed.md)

## The two encounters

At the first encounter an incoming cue carries a fair bit $s$ in the state
$|\psi_s\rangle=(|0\rangle+(-1)^s|1\rangle)/\sqrt{2}$. Counting in the
original basis gives $(1/2,1/2)$ for either value. A Hadamard followed by
the same count gives $(1,0)$ for $s=0$ and $(0,1)$ for $s=1$. Thus the
outcome law of this later comparison cannot be computed from the first table
alone. Taking that table as the report leaves the original preparation
coherent. Actually measuring the cue and discarding the outcome would erase
the sign. QM–020 already gives this two-sector witness. Normalizing weights
$w_i$ to $w_i/\sum_j w_j$ supplies the first table. The optional Hilbert
lift $c_i=\sqrt{w_i}e^{i\theta_i}$ also carries the relative phase that the
next gate uses. The states, gates, calibrated phase reference and Born
probabilities are inputs to the experiment.
[QM–020, finite normalized witness](https://github.com/dbccpage/omega_codex/blob/dcbd8e481d7ba1ed4b1559dfb8f4df2bc70cdd70/dag/derivations/08_l1_to_l2/sources/qm_020_born_normalization_and_conditional_hilbert_lift.md#L1383)

Three persistent qubits form the chain A–B–C and start in $|000\rangle$.
The cue swaps with A and departs in $|0\rangle$ for either input. The clock
starts at that meeting. Write $F$ for two commuting nearest-neighbour CNOTs,
both controlled by B, one targeting A and the other C. The same local pulse
schedule runs on every trial.

| Network proper time | 1 | 3 | 5 | 7 | 9 | 11 |
|---|---|---|---|---|---|---|
| Gate | SWAP A,B | $F$ | $F$ | $H_B$ | $F$ | $H_A H_B H_C$ |

At the second encounter the schedule pauses and a fresh probe arrives in
$|\psi_q\rangle$, with $q$ fair and independent of $s$. The task is to return
**keep** for a match and **withdraw** for a mismatch. The target bit is
$s\mathbin{\oplus}q$. The probe first undergoes a Hadamard. As it passes the
selected ports along the chain, each can flip the probe by a CNOT, using its
register in the $X$ or $Z$ basis. A final count on the probe is the action.
The same circuit must work for all four input pairs. Clocks and gate timings
carry neither hidden bit.

## Search, erasure and ties

Search all eight subsets of the persistent registers, including the empty
one. Minimize the number of registers able to perform the task perfectly.
For each subset the program tries the available port parities and both
output polarities. It also computes both reduced density matrices. Every
losing subset has identical reduced states for the two cues, so even an
arbitrary joint measurement with the fresh probe succeeds at most half the
time. Every winning subset has orthogonal supports and an explicit circuit
that succeeds on every input. In this example the same minima therefore
result if any advantage over chance qualifies. The table lists the smallest
subsystems at readout, the smallest fixed sets sufficient at every pulse
boundary, and the smallest erasures that reduce the whole chain to chance.

| Outer gap | Inner gap | At readout | At every cut | Erase for chance |
|---:|---:|---|---|---|
| 3 | 2 | B | AB | B |
| 6 | 4 | ABC | ABC | A or B or C |
| 18 | 12 | A or B or C | ABC | ABC |
| 6 (flat control) | 6 | B | ABC | B |

Each row is a fresh two-encounter trial. Letters written together denote
one subsystem. At network time 2 only B holds $|\psi_s\rangle$. At cue
departure only A held it, which explains the fixed set AB. At time 4 the
state is $(|000\rangle+(-1)^s|111\rangle)/\sqrt{2}$. Tracing out any one
site kills the cross term. The product of all three $X$ signs recovers it.
At time 12 the state is $|\psi_s\rangle^{\otimes 3}$, three copies of an
orthogonal label. Any one suffices then, but the earlier joint stage still
requires ABC for a fixed set to retain the distinction throughout.

Flipping the cue reverses the action at fixed $q$, and changing the fresh
comparison reverses it at fixed $s$. For the matched irrelevant replay,
send $|\psi_r\rangle$ on the same route with the same timing, taking $r$ fair
and independent of the scored $s$. The full chain falls to 1/2. For the
erasure intervention, trace out the selected registers immediately before
readout and reset them to $|0\rangle$. Every minimum candidate falls from
1 to 1/2 when tested on its own ports. At the last readout, resetting just
A still leaves B and C able to make the correction. These are different
physical interventions.

## Timed by two proper clocks

Use the paper's static emitter at areal radius $16L/7$ and the network at
$4L/3$ on a prescribed Schwarzschild exterior of radius $L$, in units
$c=L=1$. Identical inward null routes give equal emission and reception
intervals in static coordinate time $t$. The outer and inner clock rates
are $3/4$ and $1/2$, so the network experiences two thirds of the emitter's
proper gap. The three registers are internal degrees of freedom of one
compact supported apparatus. Gates are ideal pulses, with negligible tidal
variation across the apparatus. [Clock model in the manuscript](../paper.md#4-which-spacetime-history-does-the-duplicate-get)

Use a second chart $u=(r/L)t$ with the same areal radii. The clock rate
per unit $u$ is $\sqrt{1-L/r}/(r/L)$, and the coordinate pulse separation
at reception is $r_{\rm in}/r_{\rm out}$ times its value at emission. For
outer proper gap 6, the two $t$ intervals are both 8. The $u$ intervals are
$128/7$ at emission and $32/3$ at reception. Both charts select network
proper time 4, the same intervening gates, and ABC. Replacing the metric
by Minkowski space at the same radii and outer gap selects time 6 instead.
The second $F$ has then returned the sign to B.

The pulse sequence was chosen to move, spread and copy a distinction. Given
these couplings, the register split and the available ports, the search
locates a bearer for the stipulated task. Each pulse boundary is assessed on
its own trial so that inspecting an earlier cut cannot disturb a later one.
Identifying an individual across
arbitrary histories, or saying what this correction felt like, requires a
further argument. Run the exact integer-amplitude and rational-probability
calculation with `python code/python/correction_carriers.py` from the paper directory.
[Runnable calculation](../code/python/correction_carriers.py)

An independent two-bit-per-site classical trajectory reproduces all 3,584 tested probe distributions across both cue signs, seven pulse boundaries, eight reset masks, eight port subsets, two bases and two fresh probe inputs. Run `python code/python/classical_control.py`. This is equivalence for the specified probe family. [Classical control](../code/python/classical_control.py)
