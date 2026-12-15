# QC-H1-03 — bounded advance (node remains OPEN)

AuthorityEffect: None. Nothing pushed; parent pushes. No DAG status changed.

## Node and availability

DAG `atlas/papers/006_quantum_mechanics_and_gravity/qc_limits_and_classical_solvers_dag.json`
(schema 1.3.0, blob SHA 3c096581, 16 nodes: 6 ESTABLISHED_ON_DECLARED_TERMS,
10 OPEN). Next open in file order with dependencies satisfied:
**QC-H1-03** "Disorder-ABS indistinguishability and correlated quasiparticle
poisoning device Terms (M-R6)", deps QC-H1-01 and QC-H1-02 both
ESTABLISHED_ON_DECLARED_TERMS. (QC-H2-02 and QC-H3A-01 are also ready;
file order selects QC-H1-03. No explicit ordering rule in the DAG file.)

Atlas decomposition (owner map): QC-H1-03 = MAJ-12 OPEN (device Term) +
MAJ-13 OPEN (readout/carrier Terms). Exact M-R6 (005_majorana/README):
three empty Terms — (1) device Hamiltonian+environment implementing both
boundary conditions with relative parity resolved at stated uncertainty;
(2) two loop parities, not face syndrome alone; (3) device→finite-carrier
identification. Fence: the DAG node's holds_on (sub-Ohmic 1/f bath, γ_qp,
σ_V, twist correlator) is a synthesis, not verbatim M-R6.

## What was derived

Finite obstruction core, `formal/QcH103.lean` (Lean 4.35.0, core/Init only,
no imports, exact Int, 29 theorems), Python exact-Fraction mirror
(122 checks). Coordinator re-ran `formal/run_checks.sh`: exit 0.

- PROVED (axiom-free): general collision obstruction
  `no_decoder_of_collision`; declared local conductance bin collides on
  topo/disorder ABS states with opposite parity targets; no decoder or
  threshold decoder through the local report recovers parity; declared
  twist-correlator sign separates and a decoder through it recovers parity;
  second collision instance: flip marginals collide at t=0 vs t=2, no
  marginal decoder recovers both-flip weight, joint weights do.
- PROVED ([propext, Quot.sound]): symmetric two-island flip family
  w=(9+t,3−t,3−t,1+t)/16, marginals fixed 1/4 per island for all t,
  factorization holds exactly at t=0, both-flip excess = t/16 over the
  independent case, covariance numerator 16t (scaled), admissible iff
  −1≤t≤3; boundary controls t=0 (9,3,3,1) factorizes, t=2 (11,1,1,3)
  both-flip 3/16 vs 1/16, t=−1 anticorrelated, t=4/−2 refused;
  budget form: declared t≤T bounds both-flip ≤(1+T)/16.
- FINITELY CHECKED: Python mirror, exhaustive decoder enumeration for both
  collision instances, exact Fractions, no floats.
- ASSUMED (declared inputs, not derived): local-bin collision, opposite
  parity labels, opposite twist signs, symmetric one-parameter flip family.
- OPEN: all three M-R6 Terms and the bridge lemma (below).

Existing owners not duplicated: ReadoutControls.lean (1,0)/(1,1) split is
the prior ABS content; this packet adds the general decoder obstruction,
threshold form, and correlated-joint/marginal separation. Register-supplied
owners (ExactWitnesses, Core.lean positivity, QcLimitsSchedules) not
re-read; verify before building on them.

## holds_on Terms / priced Terms

Declared finite two-state carrier, declared report/target/twist functions,
declared rational flip weights in sixteenths. Hilbert space, ℂ, Born rule,
tensor product, Stone theorem, continuum time: not used, remain priced
Terms for any device instantiation. No Hamiltonian, σ_V, Δ₀, bath spectral
density, γ_qp, or τ_braid enters; no cease-point threshold
(σ_V/Δ₀, γ_qp·τ_braid, loop SNR) is stated or derived.

## What it does not establish

Nothing about a physical disorder ABS sharing a conductance report with a
topological state, twist readout separating them on a device, correlated
poisoning in hardware, QC-H1-GATE, or H1. QC-H1-03, MAJ-12, MAJ-13 stay
OPEN; neither hardware verdict is supported.

## Residual obligation (exact)

One checked record supplying: (1) named nanowire/tetron Hamiltonian +
environment (bath PSD incl. sub-Ohmic/1/f, γ_qp with correlation structure,
σ_V distribution, measured gap/ABS density) implementing both boundary
conditions with relative parity resolved at stated uncertainty;
(2) simultaneous boundary-twist/two-loop parity correlator with SNR
quantified against the disorder-ABS confusion threshold on those Terms;
(3) device→finite-carrier identification; plus the bridge lemma to an
InAs–Al bound with derived cease-point inequality.

## Fences

Atlas packet tooling unavailable in this workspace (gap recorded; owner
recovery read DAGs/register/README/Lean directly, no 429). DAG status
update not invoked (node not closed; committed-refresh rules not triggered).
Proposed push layout: `atlas/papers/006_quantum_mechanics_and_gravity/005_majorana/qc_h1_03/`
with formal/ + owners/ + this file, or parent's choice.
