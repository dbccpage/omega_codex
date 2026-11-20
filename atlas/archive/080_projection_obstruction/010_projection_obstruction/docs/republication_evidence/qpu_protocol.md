# Two-qubit hardware measurement for Projection Obstruction

The protocol tests the finite linear-entropy example in the [§6.4 evidence summary](README.md). Its input is \(R_y(\pi/6)|0\rangle\) on each qubit. The implemented unitary is \(U_h(\tau)=\exp[-i\tau(ZZ+h(XI+IX))]\). The circuit uses digital synthesis of the two-qubit unitary. This is the circuit experiment on the modeled dynamics. An analog quench would require a separate drive and interaction calibration.

## Planned settings

| Condition | Drive \(h\) |
| --- | --- |
| Zero drive with \(ZZ\) still active | \(0\) |
| Negative detuning | \((1-1/16)/\sqrt2\) |
| Nominal cancellation | \(1/\sqrt2\) |
| Positive detuning | \((1+1/16)/\sqrt2\) |

Measure each condition at \(\tau=0.25,0.45,0.65,0.85,1.05\), with a shared zero-time preparation control. The ordinary time points use \(XX,YY,ZZ\) to obtain all three local means on each qubit. Use all nine paired Pauli settings at zero time, \(0.65\), and \(1.05\) to estimate global purity as well. Use one connected physical pair for the complete batch and keep the circuit ordering seeded in the plan.

The [ideal circuit plan](qpu_plan.json) lists each of 117 circuits and its reference bit probabilities. The default is 8,192 shots per circuit, 958,464 total. IBM's baseline gives about 337 seconds of QPU usage before provider-specific scheduling and overhead adjustments. Actual usage and queue time depend on the selected device and account. A smaller shot budget can fit reduced remaining free quota. [IBM workload usage](https://quantum.cloud.ibm.com/docs/en/ibm-quantum-compute/estimate-job-run-time)

In the ideal calculation at \(\tau=1.05\), the four entropies in the table's order are \(0.02329,0.11562,0.12914,0.14362\). The later time points have greater separation between the detunings. This grid tests the curves and the controls. Resolving the ideal 1% crossing within the very narrow mathematical bracket would require its own precision study.

An offline preflight checked all 117 compiled circuits against their ideal operators and verified the readout layout on a synthetic connected backend. The generic compilation used at most two CX gates per circuit. The analysis preflight converted the ideal probabilities to expected shot counts in memory. The conservative 8,192-shot intervals for the two detunings and the cancellation already overlap at \(\tau=1.05\), so this batch is a hardware pilot for those finer contrasts. The ideal probabilities and preflight counts have no experimental status.

## Raw counts and intervals

The runner saves the submitted ISA circuits and their hash, the job ID, the physical qubits and readout calibration, and the four raw counts available for every paired basis. Bit strings are \(c_1c_0\). The paired-basis label lists the axis on qubit 0 first. The analysis reads the raw record separately and includes its digest in the error-bar record.

For a single Pauli mean or a Pauli parity mean, let \(N\) be its shot count and \(M\) the number of plus outcomes minus the number of minus outcomes. Use \((M^2-N)/(N(N-1))\) for the squared mean under independent identically prepared shots. The reported 95% intervals combine exact equal-tailed binomial intervals with a Bonferroni allocation across the 6 or 15 reported means for each state. Propagate interval extrema through the squares and sums. These are within-state shot intervals. Device drift, state preparation, and gate or readout bias remain separate error sources. A positive lower bound on \(\operatorname{Tr}(\rho_{AB}^2)-\operatorname{Tr}(\rho_A^2)\), when the Pauli estimates describe a common state within systematic uncertainty, witnesses entanglement because separable mixtures satisfy \(\operatorname{Tr}(\rho_{AB}^2)\le\operatorname{Tr}(\rho_A^2)\).

## Execution on IBM Open Plan

The [runner](../../code/republication/qpu_experiment.py) was prepared for Qiskit 2.6.2, qiskit-ibm-runtime 0.52.1, and SciPy 1.18.1. IBM's Open Plan provides the equivalent of up to ten minutes of standard QPU time per rolling 28 days. The runner checks the active instance's plan before submitting and keeps job metadata separate from its credentials. [IBM Open Plan](https://quantum.cloud.ibm.com/docs/en/ibm-quantum-platform/plans-overview) · [IBM credentials and account setup](https://quantum.cloud.ibm.com/docs/en/ibm-quantum-compute/initialize-account)

After signing in and enabling the Open Plan, authenticate using a saved Qiskit Runtime account or a local `IBM_QUANTUM_API_KEY`. Submit with `python code/republication/qpu_experiment.py submit qpu_run_01`. After the recorded job completes, run `python code/republication/qpu_experiment.py collect qpu_run_01`. The count and interval deliverables are `raw_counts.json` and `error_bars.json` in that directory. A queued job can be collected independently of the original submission process.

The local design and analysis can be checked before authentication. Hardware counts enter the report after a verified QPU result is collected.
