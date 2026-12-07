# Formal quantum computation and related papers

The selected Google DeepMind repository files are pinned at `489edc7039aa4cdded53724b39ea90e33d2c88b4`. The [upstream README](formal_quantum_computation/README.md), [license](formal_quantum_computation/LICENSE), and [source manifest](formal_quantum_computation_sources.json) record the source and file hashes. Software uses Apache 2.0 and the README assigns CC BY 4.0 to other repository material. The project uses Lean 4.35.0 with Mathlib and Physlib's QuantumInfo, while Omega's main toolchain is Lean 4.33.0. This is a source comparison, with no new Lean build or axiom inspection.

The library combines quantum circuits and registers with a quantum Hoare logic for programs that also have classical variables. Its separate `QuantumComputationSpecs` library contains benchmark specifications. The project README places discovered programs on a separate branch and describes detailed classical-computation and control-flow costing as a future milestone.

| Omega research | Source | Comparison to pursue |
| --- | --- | --- |
| Finite quantum measurement | [Register measurement](formal_quantum_computation/QuantumComputation/Registers/Measurement.lean) and [partial density operators](formal_quantum_computation/QuantumComputation/Maths/PartialDensityOperator.lean) | Compare computational-basis outcome projectors and trace-bounded positive states with Omega's finite measurement and receipt terms. |
| Programs and observation | [Hoare logic semantics](formal_quantum_computation/QuantumComputation/QuantumHoareLogic/Semantics.lean) | Compare its classical store, measurement branches and state updates with Omega's observation and replay models. |
| Resource claims | [Resource counting](formal_quantum_computation/QuantumComputation/QuantumHoareLogic/ResourceCounting.lean) | Its semantic model accepts user-supplied weights for assignments, measurements, resets and unitaries. A complexity transfer needs a matching cost policy and bounds for classical processing. |
| Quantum Fourier transform | [QFT verification](formal_quantum_computation/QuantumComputation/Algorithms/QFT/Verification.lean) | The module presents weakest-precondition formulas for counting loops and a generic QFT program. Compare it with Omega's existing finite algebraic QFT reconstruction, which cites this same upstream revision in `atlas/external_lean_sources.md`. |
| Search and chemistry | [Grover verification](formal_quantum_computation/QuantumComputation/Algorithms/Grover/Verification.lean), [ground-energy specification](formal_quantum_computation/QuantumComputationSpecs/Algorithms/P450GroundEnergy.lean) | Compare the stated search and energy specifications with Omega's finite problem encodings and success criteria. |

## Papers retrieved

The [paper manifest](papers/sources.json) lists arXiv identifiers, download URLs, byte counts and SHA-256 digests. Each copy is for research review and retains its original authorship and applicable source terms.

- [Shirobokov et al., *Discovering formally verified quantum programs with AI*](papers/shirobokov-quantum-programs.pdf) accompanies the quantum computation library. Check its program specifications and proof dependencies against the corresponding repository revision.
- [Reggiani, *The geometry of sedenion zero divisors*](papers/reggiani-sedenion-zero-divisors.pdf) and [Moreno, *The zero divisors of the Cayley–Dickson algebras over the real numbers*](papers/moreno-cayley-dickson-zero-divisors.pdf) are primary sources named by the Gororoba survey. Compare the exact subspaces, conventions and distance metrics before interpreting the survey's reported five-versus-six discrepancy.
- [Grassl, *On SIC-POVMs and MUBs in Dimension 6*](papers/grassl-sic-mub-dimension-six.pdf) is cited by Formal Conjectures and Omega's Fourier witness work. Its finite classification is relevant to the eight-ray argument.
- [Klimesh](papers/klimesh-catalytic-majorization.pdf) and [Turgut](papers/turgut-catalytic-majorization.pdf) are cited by Formal Conjectures' catalytic-majorization file. Compare their conditions and entropy inequalities with the file's precise statements.

The original [two-repository review](README.md) preserves the upstream references and the separate status of conjecture statements, external proofs, and recorded calculations. No paper result has been independently verified in this intake.
