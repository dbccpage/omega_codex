## Main result

The strongest defensible result is a **limit on what records determine**, not a new physical foundation:

\[
q=\bar q\circ p
\quad\Longleftrightarrow\quad
p(x)=p(x')\ \Rightarrow\ q(x)=q(x').
\]

A demanded continuation \(q\) can be decoded from a report \(p\) exactly when it is constant on every set of histories that the report treats as identical. The proof is elementary: a decoder forces constancy on each report fiber; conversely, fiber-constancy lets us define the decoder on the image of \(p\). This is a standard factorization/descent criterion, **not a novel physical law**.

It exposes the central underdetermination: local records alone do not select a metric, a quantum state, the Born rule, a Bell bound, or gravitational dynamics. A common mathematical representation can be useful or even required for a chosen calculation without being established as a physical container.

## Two-ship and quantum checks

Under the usual special-relativistic assumptions—ideal clocks, inertial homogeneity and isotropy, a relativity principle, and invariant signal speed \(c\)—an idealized round trip at \(0.8c\), lasting 10 years in the inertial ship’s frame, gives proper times of **10 years** and **6 years**: a **4-year** difference. The assumptions and clock data, not “two records” by themselves, select the Lorentzian model.

In a weak gravitational field, the standard approximation gives \(\Delta\tau/\tau\simeq gh/c^2\). For a one-metre height difference over one day, that is about **9.43 ps**. A 1 GHz energy gap would accumulate about **0.0593 rad** of phase from that proper-time difference, using \(\Delta\phi=\Delta E\,\Delta\tau/\hbar\). These are effective predictions using an admitted classical metric and standard quantum dynamics—not a derivation of either theory from a shared primitive.

The finite quantum countermodels are equally decisive:

- A real Hadamard matrix satisfies \(H^2=I\), while the classical stochastic transition matrix \(P=\left[\begin{smallmatrix}1/2&1/2\\1/2&1/2\end{smallmatrix}\right]\) satisfies \(P^2=P\). Transition probabilities alone lose the interference distinction.
- Interference in this example does **not** select complex amplitudes; the Hadamard is real, and the same matrix also works as a quaternionic matrix.
- The PR-box table is no-signalling yet has **CHSH \(S=4\)**. Thus no-signalling does not derive quantum theory or Tsirelson’s bound. The usual \(S\leq2\sqrt2\) requires additional quantum-model assumptions.

No dynamical gravitational degree of freedom, backreaction law, or quantum-gravity prediction was derived.

## Computation and formal status

The benchmark compares exhaustive assignment enumeration with demand-directed propagation on a deliberately restricted parity-cycle family. The measured speedups are large against that exhaustive baseline, but a competent generic parity-graph algorithm is already linear on the task. **This does not establish a hundredfold improvement over a reasonable general baseline or over the research program.**

The Python checker ran successfully for the exact PR-box, Hadamard/stochastic, and parity-certificate checks. The Lean file includes the factorization-preservation result and a two-state countermodel, with no declared axioms, `sorry`, or `admit`; **it is uncompiled**, because Lean was unavailable in the execution environment.

## Files

The full report, **cosmos_without_container_research_note_v3.html**, contains the twelve requested sections, adversarial countermodels, candidate-approach table, admission ledger, benchmark, and independent challenge. It uses a navy and blue-grey palette with cyan/amber accents, IBM Plex Serif/Sans/Mono typography, and a local-ledger comparison diagram. It opens in a browser; use **Print → Save as PDF** for a paper copy.

The accompanying files are **operational_factorization_v2.lean** and **finite_checks_and_benchmark.py**. The report’s structural HTML checks passed; its visual rendering was not verified.

