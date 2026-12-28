"""Eight-qubit Aer noise sweep and large exact-Clifford graph-state controls."""

import argparse
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import platform
import resource
import time

import numpy as np
import qiskit
import qiskit_aer
from qiskit import QuantumCircuit
from qiskit.quantum_info import Pauli, SparsePauliOp, Statevector, partial_trace
from qiskit_aer import AerSimulator
from qiskit_aer.noise import NoiseModel, ReadoutError, depolarizing_error

from aer_gap_statistics import analyse


OFFSETS = (-.02, 0., .02)
NOISE = ((0., 0., 0.), (.001, .002, .005), (.005, .01, .02),
         (.015, .03, .05), (.04, .08, .10), (.10, .20, .15))
SEED = 952783
SHOTS = 65536


def graph(n):
    half = n//2
    return [(a, half+(a+i)%half) for a in range(half) for i in range(4)]


def prepare(n, offset, noisy_slots=False):
    circuit = QuantumCircuit(n)
    circuit.h(range(n))
    if noisy_slots:
        circuit.id(range(n))
    for a, b in graph(n):
        circuit.rzz(math.pi/2+2*offset, a, b)
    return circuit


def star_sites(n):
    return [0, *range(n//2, n//2+4)]


def defect(pair):
    a = partial_trace(pair, [1]).data
    b = partial_trace(pair, [0]).data
    return float(np.abs(np.linalg.eigvalsh(pair.data-np.kron(b, a))).sum())


def ideal_controls():
    sim = AerSimulator(method="statevector", max_parallel_threads=1)
    values = []
    for offset in OFFSETS:
        circuit = prepare(8, offset)
        circuit.save_statevector()
        state = Statevector(sim.run(circuit, shots=1).result().data(0)["statevector"])
        measured = float(state.expectation_value(
            SparsePauliOp.from_sparse_list([("XZZZZ", star_sites(8), 1)], num_qubits=8)).real)
        pair = partial_trace(state, [i for i in range(8) if i not in (0, 4)])
        x = abs(math.cos(2*offset))*abs(math.sin(2*offset))**3
        values.append({"offset": offset, "edge_defect": defect(pair), "star": measured,
                       "predicted_edge_defect": x+x*x/2, "predicted_star": math.cos(2*offset)**4})
    return values


def measurement(prep, sites, bases):
    circuit = QuantumCircuit(prep.num_qubits, len(sites))
    circuit.compose(prep, inplace=True)
    for bit, (site, axis) in enumerate(zip(sites, bases, strict=True)):
        if axis == "Y":
            circuit.sdg(site)
        if axis in "XY":
            circuit.h(site)
        circuit.measure(site, bit)
    return circuit


def shot_sweep():
    sim = AerSimulator(method="density_matrix", max_parallel_threads=8,
                       max_parallel_experiments=8, max_parallel_shots=1)
    cases = []
    for p1, p2, readout in NOISE:
        noise = NoiseModel()
        if p1:
            noise.add_all_qubit_quantum_error(depolarizing_error(p1, 1), "id")
        if p2:
            noise.add_all_qubit_quantum_error(depolarizing_error(p2, 2), "rzz")
        if readout:
            noise.add_all_qubit_readout_error(ReadoutError([[1-readout, readout], [readout, 1-readout]]))
        for offset in OFFSETS:
            prep = prepare(8, offset, noisy_slots=True)
            labels = [a+b for a in "XYZ" for b in "XYZ"]+["star"]
            circuits = [measurement(prep, [0, 4], label) for label in labels[:-1]]
            circuits.append(measurement(prep, star_sites(8), "XZZZZ"))
            seed = SEED+len(cases)
            run = sim.run(circuits, shots=SHOTS, seed_simulator=seed, noise_model=noise).result()
            if not run.success:
                raise RuntimeError(run.status)
            cases.append({"noise": [p1, p2, readout], "offset": offset, "seed": seed,
                          "counts": {label: dict(run.get_counts(i)) for i, label in enumerate(labels)}})
            print("Completed", p1, p2, readout, offset, flush=True)
    return {"shots_per_circuit": SHOTS, "qubits": 8, "pair_sites": [0, 4],
            "star_sites": star_sites(8), "conditions": cases}


def clifford_scaling(sizes):
    sim = AerSimulator(method="stabilizer", max_parallel_threads=8)
    output = []
    for n in sizes:
        start = time.perf_counter()
        circuit = QuantumCircuit(n)
        circuit.h(range(n))
        # For degree four the four S gates per site cancel at the exact point.
        for a, b in graph(n):
            circuit.cz(a, b)
        labels = [a+b for a in "IXYZ" for b in "IXYZ" if a+b != "II"]
        for label in labels:
            circuit.save_expectation_value(Pauli(label[::-1]), [0, n//2], label=label)
        circuit.save_expectation_value(Pauli("ZZZZX"), star_sites(n), label="star")
        result = sim.run(circuit, shots=1, seed_simulator=SEED).result()
        if not result.success:
            raise RuntimeError(result.status)
        data = {label: float(result.data(0)[label]) for label in [*labels, "star"]}
        if data["star"] != 1 or any(data[label] != 0 for label in labels):
            raise ValueError(f"Clifford control disagrees with analytic formula for n={n}")
        output.append({"qubits": n, "edges": len(graph(n)), "method": "Aer stabilizer",
                       "offset": 0, "observables": data, "wall_seconds": time.perf_counter()-start})
        print("Clifford", n, output[-1]["wall_seconds"], flush=True)
    return output


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--sizes", nargs="+", type=int, default=[8, 128, 1000, 4096])
    args = parser.parse_args()
    path = args.output
    path.mkdir(exist_ok=True, parents=True)
    start, cpu = time.perf_counter(), time.process_time()
    controls = ideal_controls()
    if any(abs(c["edge_defect"]-c["predicted_edge_defect"]) > 1e-12
           or abs(c["star"]-c["predicted_star"]) > 1e-12 for c in controls):
        raise ValueError("ideal Aer control disagreed with formula")
    counts = path/"aer_graph_gap_counts.json"
    raw = shot_sweep()
    write_json(counts, raw)
    write_json(path/"aer_graph_gap_intervals.json", analyse(raw))
    scaled = clifford_scaling(args.sizes)
    write_json(path/"aer_graph_gap_brev.json", {
        "host": platform.node(), "python": platform.python_version(), "numpy": np.__version__,
        "qiskit": qiskit.__version__, "aer": qiskit_aer.__version__,
        "available_logical_cpus": len(os.sched_getaffinity(0)), "aer_max_threads": 8,
        "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "statistics_sha256": sha256(Path(__file__).with_name("aer_gap_statistics.py").read_bytes()).hexdigest(),
        "counts_sha256": sha256(counts.read_bytes()).hexdigest(),
        "intervals_sha256": sha256((path/"aer_graph_gap_intervals.json").read_bytes()).hexdigest(),
        "ideal": controls, "clifford_controls": scaled,
        "wall_seconds": time.perf_counter()-start, "cpu_seconds": time.process_time()-cpu,
        "peak_process_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    })


if __name__ == "__main__":
    main()
