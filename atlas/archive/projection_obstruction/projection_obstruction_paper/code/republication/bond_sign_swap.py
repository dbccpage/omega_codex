"""Two-copy Aer purity comparison for the two sign classes of a four-spin cut."""

import argparse
from hashlib import sha256
import json
import math
from pathlib import Path
import platform
import time

import numpy as np
import qiskit
import qiskit_aer
from qiskit import QuantumCircuit
from qiskit.quantum_info import partial_trace
from qiskit_aer import AerSimulator
from qiskit_aer.noise import NoiseModel, ReadoutError, depolarizing_error


EDGES = ((0, 2), (0, 3), (1, 2), (1, 3))
PAIR_BITS = (0, 4, 1, 5)
SIGNS = {
    "positive_loop": (1, 1, 1, 1),
    "negative_loop": (1, 1, 1, -1),
    "positive_gauge_control": (-1, -1, 1, 1),
}
NOISE = ((0., 0., 0.), (.001, .002, .005), (.005, .01, .02),
         (.015, .03, .05), (.04, .08, .10), (.10, .20, .15))
THETA = math.pi / 8
SHOTS = 262_144
SEED = 251100


def preparation(signs):
    circuit = QuantumCircuit(4)
    circuit.h(range(4))
    for (a, b), s in zip(EDGES, signs, strict=True):
        circuit.rzz(2 * THETA * s, a, b)
    return circuit


def bell_analysis(prep, measured):
    circuit = QuantumCircuit(8, 4) if measured else QuantumCircuit(8)
    circuit.compose(prep, qubits=range(4), inplace=True)
    circuit.compose(prep, qubits=range(4, 8), inplace=True)
    for a, b in zip(PAIR_BITS[::2], PAIR_BITS[1::2], strict=True):
        circuit.cx(a, b)
        circuit.h(a)
    if measured:
        circuit.measure(PAIR_BITS, range(4))
    return circuit


def noise_model(p1, p2, readout):
    model = NoiseModel()
    if p1:
        model.add_all_qubit_quantum_error(depolarizing_error(p1, 1), "h")
    if p2:
        model.add_all_qubit_quantum_error(depolarizing_error(p2, 2), ("rzz", "cx"))
    if readout:
        model.add_all_qubit_readout_error(
            ReadoutError([[1-readout, readout], [readout, 1-readout]]))
    return model


def swap_eigenvalue(value):
    # Bell decoding assigns -1 to the antisymmetric state on either pair.
    return (-1)**((value & 3 == 3) + (value & 12 == 12))


SWAP_WEIGHTS = [swap_eigenvalue(value) for value in range(16)]


def exact_controls(simulator, prep, model, readout):
    state = prep.copy()
    state.save_density_matrix()
    result = simulator.run(state, shots=1, noise_model=model).result()
    rho_a = partial_trace(result.data(0)["density_matrix"], [2, 3]).data
    purity = float(np.trace(rho_a @ rho_a).real)

    analyzer = bell_analysis(prep, measured=False)
    analyzer.save_probabilities(PAIR_BITS)
    probs = simulator.run(analyzer, shots=1, noise_model=model).result().data(0)["probabilities"]
    probs = np.asarray(probs)
    require(abs(probs.sum()-1) < 1e-12 and min(probs) >= -1e-14, "valid Bell probabilities")
    readout_probs = [
        sum(float(p) * readout**((i^j).bit_count()) * (1-readout)**(4-(i^j).bit_count())
            for j, p in enumerate(probs)) for i in range(16)
    ]
    return purity, float(probs @ SWAP_WEIGHTS), float(np.dot(readout_probs, SWAP_WEIGHTS)), readout_probs


def sample(simulator, prep, model, seed):
    circuit = bell_analysis(prep, measured=True)
    result = simulator.run(circuit, shots=SHOTS, noise_model=model, seed_simulator=seed).result()
    counts = dict(result.get_counts(0))
    require(sum(counts.values()) == SHOTS, "shot count")
    return counts


def require(condition, label):
    if not condition:
        raise ValueError(label)


def run():
    simulator = AerSimulator(method="density_matrix", max_parallel_threads=8,
                             max_parallel_experiments=1, max_parallel_shots=1)
    confidence_radius = math.sqrt(2*math.log(2*len(NOISE)*len(SIGNS)/.05)/SHOTS)
    cases = []
    raw_counts = []
    for level, noise in enumerate(NOISE):
        model = noise_model(*noise)
        for index, (name, signs) in enumerate(SIGNS.items()):
            prep = preparation(signs)
            purity, before_readout, predicted, probs = exact_controls(simulator, prep, model, noise[2])
            seed = SEED + level*len(SIGNS) + index
            counts = sample(simulator, prep, model, seed)
            estimate = sum(swap_eigenvalue(int(bits, 2))*n for bits, n in counts.items())/SHOTS
            se = math.sqrt((1-estimate**2)/(SHOTS-1))
            cases.append({
                "level": level, "sign_case": name, "seed": seed,
                "prepared_purity": purity, "mean_before_readout": before_readout,
                "predicted_readout_mean": predicted, "exact_readout_probabilities": probs,
                "purity_estimate": estimate, "shot_standard_error": se,
                "simultaneous_interval": [max(-1.,estimate-confidence_radius), min(1.,estimate+confidence_radius)],
                "sample_minus_model": estimate-predicted,
            })
            raw_counts.append({"level": level, "sign_case": name, "seed": seed, "counts": counts})

    contrasts = []
    for level, noise in enumerate(NOISE):
        positive, negative, control = cases[level*len(SIGNS):(level+1)*len(SIGNS)]
        differences = {key: positive[key]-negative[key] for key in (
            "prepared_purity", "mean_before_readout", "predicted_readout_mean", "purity_estimate")}
        lower, upper = positive["simultaneous_interval"]
        negative_lower, negative_upper = negative["simultaneous_interval"]
        contrasts.append({
            "level": level, "noise": noise,
            "prepared_purity_gap": differences["prepared_purity"],
            "preparation_bias_relative_to_ideal_gap": differences["prepared_purity"]-.125,
            "bell_gate_bias": differences["mean_before_readout"]-differences["prepared_purity"],
            "readout_bias": differences["predicted_readout_mean"]-differences["mean_before_readout"],
            "predicted_measured_gap": differences["predicted_readout_mean"],
            "measured_gap": differences["purity_estimate"],
            "shot_standard_error": math.hypot(positive["shot_standard_error"], negative["shot_standard_error"]),
            "simultaneous_interval": [lower-negative_upper, upper-negative_lower],
            "shot_error_against_predicted_gap": differences["purity_estimate"]-differences["predicted_readout_mean"],
            "gauge_control_prepared_gap": positive["prepared_purity"]-control["prepared_purity"],
            "gauge_control_predicted_measured_gap": positive["predicted_readout_mean"]-control["predicted_readout_mean"],
            "gauge_control_measured_gap": positive["purity_estimate"]-control["purity_estimate"],
        })
    for case, expected in zip(cases[:3], (.5, .375, .5), strict=True):
        require(all(abs(case[key]-expected) < 1e-12 for key in (
            "prepared_purity", "mean_before_readout", "predicted_readout_mean")), "analytic ideal purity")
    require(all(abs(row["gauge_control_prepared_gap"]) < 1e-12 and
                abs(row["gauge_control_predicted_measured_gap"]) < 1e-12
                for row in contrasts), "gauge-equivalent controls")
    return raw_counts, cases, contrasts, confidence_radius


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    output = parser.parse_args().output
    output.mkdir(parents=True, exist_ok=True)
    start = time.perf_counter()
    raw, cases, contrasts, radius = run()
    count_file = output / "bond_sign_swap_counts.json"
    count_file.write_text(json.dumps({"shots_per_circuit": SHOTS, "counts": raw}, indent=2)+"\n",
                          encoding="utf-8")
    receipt = {
        "host": platform.node(), "python": platform.python_version(), "numpy": np.__version__,
        "qiskit": qiskit.__version__, "aer": qiskit_aer.__version__,
        "method": "CPU density matrix",
        "theta": "pi/8", "edges": EDGES, "signs": SIGNS, "measured_qubits_in_classical_bit_order": PAIR_BITS,
        "ideal_loop_purity_gap": "1/8",
        "shots_per_circuit": SHOTS, "maximum_aer_threads": 8,
        "simultaneous_confidence": .95, "single_mean_hoeffding_radius": radius,
        "program_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "counts_sha256": sha256(count_file.read_bytes()).hexdigest(),
        "cases": cases, "contrasts": contrasts, "wall_seconds": time.perf_counter()-start,
    }
    (output/"bond_sign_swap_receipt.json").write_text(json.dumps(receipt, indent=2)+"\n", encoding="utf-8")
    print("level  prepared  exact measured  sampled  simultaneous interval")
    for row in contrasts:
        print(row["level"], *(f"{row[key]:.7f}" for key in (
            "prepared_purity_gap", "predicted_measured_gap", "measured_gap")),
            *(f"{value:.7f}" for value in row["simultaneous_interval"]))


if __name__ == "__main__":
    main()
