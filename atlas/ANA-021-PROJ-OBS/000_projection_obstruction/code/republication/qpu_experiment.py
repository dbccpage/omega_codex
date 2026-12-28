"""Prepare, submit, collect and analyze the PO-000 two-qubit QPU experiment."""

import argparse
from datetime import datetime, timezone
from hashlib import sha256
from itertools import product
import json
import math
import os
from pathlib import Path
import random

import numpy as np
import qiskit
from qiskit import QuantumCircuit, qpy, transpile
from qiskit.circuit.library import UnitaryGate
from qiskit.quantum_info import Operator, Statevector
from qiskit.transpiler.preset_passmanagers import generate_preset_pass_manager
import scipy
from scipy.linalg import expm
from scipy.stats import beta


DRIVES = {"zero_drive": 0.0, "minus_detuning": (1-1/16)/math.sqrt(2),
          "cancellation": 1/math.sqrt(2), "plus_detuning": (1+1/16)/math.sqrt(2)}
TIMES = (0.25, 0.45, 0.65, 0.85, 1.05)
PAIRED_BASES = tuple(a+b for a, b in product("XYZ", repeat=2))
SEED = 673


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def save_new(path, value):
    with path.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, indent=2, allow_nan=False)
        stream.write("\n")


def closed_entropy(h, t):
    q = 1 + 4*h*h
    r = 1.5*math.sin(t)**2 - (1.5+4*h)*math.sin(math.sqrt(q)*t)**2/q
    i = 0.75*math.sin(2*t) - 1.25*math.sin(2*math.sqrt(q)*t)/math.sqrt(q)
    return (r*r+i*i)/8


def design():
    circuits, rows = [], []
    conditions = [("initial", 0.0, 0.0)] + [(name, h, t) for name, h in DRIVES.items() for t in TIMES]
    maximum_error = 0.0
    for condition, h, t in conditions:
        base = QuantumCircuit(2)
        base.ry(math.pi/6, range(2))
        if t:
            hamiltonian = np.array([[1,h,h,0], [h,-1,0,h], [h,0,-1,h], [0,h,h,1]])
            base.append(UnitaryGate(expm(-1j*t*hamiltonian), label="U"), [0, 1])
        state = Statevector.from_instruction(base).data
        maximum_error = max(maximum_error, abs(2*abs(state[0]*state[3]-state[1]*state[2])**2-closed_entropy(h,t)))
        bases = PAIRED_BASES if t in (0.0, 0.65, 1.05) else ("XX", "YY", "ZZ")
        for axes in bases:
            name = f"{condition}_{round(100*t):03d}_{axes}"
            circuit = base.copy(name=name)
            for j, axis in enumerate(axes):
                if axis == "Y":
                    circuit.sdg(j)
                if axis != "Z":
                    circuit.h(j)
            ideal = Statevector.from_instruction(circuit).probabilities_dict()
            circuit.measure_all()
            rows.append({"id": name, "condition": condition, "h": h, "tau": t,
                         "axes_q0_q1": axes, "ideal_entropy": closed_entropy(h,t),
                         "ideal_probabilities_c1c0": ideal})
            circuits.append(circuit)
    if len(circuits) != 117 or maximum_error > 1e-12:
        raise ValueError("Circuit design or closed-form check failed")
    order = list(range(len(circuits)))
    random.Random(SEED).shuffle(order)
    return [circuits[i] for i in order], [rows[i] for i in order], maximum_error


def validated_plan(shots):
    circuits, rows, error = design()
    native = transpile(circuits, basis_gates=["rz", "sx", "x", "cx"],
                       optimization_level=3, seed_transpiler=SEED, num_processes=1)
    for original, compiled in zip(circuits, native):
        if not Operator(original.remove_final_measurements(inplace=False)).equiv(
                Operator(compiled.remove_final_measurements(inplace=False)), atol=1e-9):
            raise ValueError(f"Basis compilation changed {original.name}")
    return {"status": "validated_ideal_design", "qiskit": qiskit.__version__, "scipy": scipy.__version__,
            "shots_per_circuit": shots, "circuit_count": len(circuits), "randomization_seed": SEED,
            "ibm_baseline_qpu_seconds": 2+0.00035*shots*len(circuits),
            "maximum_closed_form_error": error,
            "maximum_generic_cx_count": max(c.count_ops().get("cx", 0) for c in native),
            "bit_order": "c1c0, measurement axes listed q0 then q1", "circuits": rows}


def moment(counts, qubits, tail):
    total = sum(counts.values())
    if total < 2 or any(bit not in ("00", "01", "10", "11") or type(n) is not int or n < 0
                        for bit, n in counts.items()):
        raise ValueError("Need nonnegative measured two-bit counts and at least two shots")
    plus = sum(n for bit, n in counts.items() if sum(int(bit[1-q]) for q in qubits) % 2 == 0)
    lo = -1.0 if plus == 0 else float(2*beta.ppf(tail, plus, total-plus+1)-1)
    hi = 1.0 if plus == total else float(2*beta.ppf(1-tail, plus+1, total-plus)-1)
    mean = (2*plus-total)/total
    square = ((2*plus-total)**2-total)/(total*(total-1))
    return {"mean": mean, "mean_interval": [lo, hi], "square_unbiased": square,
            "square_interval": [0.0 if lo <= 0 <= hi else min(lo*lo, hi*hi), max(lo*lo, hi*hi)]}


def analyze(rows, raw):
    if len(rows) != len(raw) or set(raw) != {row["id"] for row in rows}:
        raise ValueError("Raw circuit IDs do not match the design")
    cases = {}
    for row in rows:
        cases.setdefault((row["condition"], row["tau"]), {})[row["axes_q0_q1"]] = row
    estimates = []
    for (condition, tau), settings in sorted(cases.items()):
        full = set(settings) == set(PAIRED_BASES)
        # Equal-tailed exact binomial intervals, simultaneous over the 6 or 15
        # means for this state by a union bound. Correlations can share shots.
        tail = 0.05/(2*(15 if full else 6))
        means = {}
        for axis in "XYZ":
            counts = raw[settings[axis+axis]["id"]]
            means[axis+"I"] = moment(counts, (0,), tail)
            means["I"+axis] = moment(counts, (1,), tail)
        if full:
            for basis, row in settings.items():
                means[basis] = moment(raw[row["id"]], (0, 1), tail)

        def sum_squares(keys):
            terms = [means[key] for key in keys]
            return (sum(item["square_unbiased"] for item in terms),
                    sum(item["square_interval"][0] for item in terms),
                    sum(item["square_interval"][1] for item in terms))

        q0, a, b = sum_squares(axis+"I" for axis in "XYZ")
        result = {"condition": condition, "tau": tau, "entropy_q0": (1-q0)/2,
                  "entropy_q0_interval": [(1-b)/2, (1-a)/2], "means": means}
        if full:
            all_pairs, low, high = sum_squares(means)
            result["global_purity"] = (1+all_pairs)/4
            result["global_purity_interval"] = [(1+low)/4, (1+high)/4]
            result["global_minus_q0_purity_interval"] = [(1+low)/4-(1+b)/2, (1+high)/4-(1+a)/2]
        estimates.append(result)
    return estimates


def open_service():
    from qiskit_ibm_runtime import QiskitRuntimeService

    token = os.environ.get("IBM_QUANTUM_API_KEY")
    if not token and not QiskitRuntimeService.saved_accounts():
        raise SystemExit("An IBM Quantum API key in the local environment or a saved Qiskit account is required.")
    return QiskitRuntimeService(channel="ibm_quantum_platform", token=token, plans_preference=["open"])


def select_pair(backend):
    scores = []
    for name in ("cz", "ecr", "cx"):
        if name not in backend.target:
            continue
        for pair, gate in backend.target[name].items():
            if not pair or not gate or gate.error is None:
                continue
            readout = [backend.target["measure"].get((q,)) for q in pair]
            if all(value and value.error is not None for value in readout):
                scores.append((2*gate.error+sum(value.error for value in readout), pair))
    if not scores:
        raise ValueError("No calibrated connected qubit pair on the selected backend")
    return list(min(scores)[1])


def compile_on_pair(circuits, backend, pair):
    isa = generate_preset_pass_manager(backend=backend, initial_layout=pair,
                                       optimization_level=3, seed_transpiler=SEED).run(circuits, num_processes=1)
    for circuit in isa:
        mapping = {circuit.find_bit(item.clbits[0]).index: circuit.find_bit(item.qubits[0]).index
                   for item in circuit.data if item.operation.name == "measure"}
        if mapping != {0: pair[0], 1: pair[1]}:
            raise ValueError(f"Physical measurement layout changed in {circuit.name}")
    return isa


def submit(directory, shots):
    from qiskit_ibm_runtime import SamplerV2

    service = open_service()
    backend = service.least_busy(operational=True, simulator=False, min_num_qubits=2)
    selected = service.active_instance()
    if not any(instance.get("crn") == selected and instance.get("plan") == "open"
               for instance in service.instances()):
        raise ValueError("The active instance did not verify as IBM Open Plan")
    if backend.configuration().simulator:
        raise ValueError("Expected a hardware backend")
    directory.mkdir(parents=True, exist_ok=False)
    circuits, rows, error = design()
    pair = select_pair(backend)
    isa = compile_on_pair(circuits, backend, pair)
    with (directory/"isa.qpy").open("xb") as stream:
        qpy.dump(isa, stream)
    calibration = {str(qubit): backend.target["measure"][(qubit,)].error for qubit in pair}
    save_new(directory/"submission.json", {"backend": backend.name, "pair_q0_q1": pair,
                                            "shots": shots, "circuits": rows,
                                            "readout_error_at_submission": calibration,
                                            "qiskit": qiskit.__version__,
                                            "native_depths": [circuit.depth() for circuit in isa],
                                            "ideal_reference_error": error, "plan": "open",
                                            "isa_sha256": digest(directory/"isa.qpy")})
    sampler = SamplerV2(mode=backend)
    sampler.options.twirling.enable_gates = False
    sampler.options.twirling.enable_measure = False
    sampler.options.dynamical_decoupling.enable = False
    sampler.options.max_execution_time = 540
    job = sampler.run(isa, shots=shots)
    save_new(directory/"job.json", {"job_id": job.job_id(), "submitted_utc": datetime.now(timezone.utc).isoformat()})
    print(job.job_id())


def collect(directory):
    submission = json.loads((directory/"submission.json").read_text(encoding="utf-8"))
    identity = json.loads((directory/"job.json").read_text(encoding="utf-8"))
    raw_file = directory/"raw_counts.json"
    if not raw_file.exists():
        job = open_service().job(identity["job_id"])
        result = job.result(timeout=60)
        if len(result) != len(submission["circuits"]):
            raise ValueError("Result count differs from submission")
        counts = {row["id"]: pub.data.meas.get_counts() for row, pub in zip(submission["circuits"], result)}
        save_new(raw_file, {**identity, "backend": submission["backend"], "shots": submission["shots"],
                            "qubits_q0_q1": submission["pair_q0_q1"],
                            "source": "ibm_quantum_qpu", "counts": counts})
    raw = json.loads(raw_file.read_text(encoding="utf-8"))
    if (raw["job_id"] != identity["job_id"] or raw["backend"] != submission["backend"]
            or raw["source"] != "ibm_quantum_qpu"
            or any(sum(counts.values()) != submission["shots"] for counts in raw["counts"].values())):
        raise ValueError("Raw counts disagree with the recorded hardware submission")
    save_new(directory/"error_bars.json", {"source": raw["source"], "job_id": raw["job_id"],
                                          "raw_counts_sha256": digest(raw_file),
                                          "confidence": "95% simultaneous within a state",
                                          "estimates": analyze(submission["circuits"], raw["counts"])})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("prepare", "submit", "collect"))
    parser.add_argument("path", type=Path, help="Plan JSON for prepare, run directory otherwise")
    parser.add_argument("--shots", type=int, default=8192)
    args = parser.parse_args()
    if args.shots < 2:
        parser.error("At least two shots per circuit are needed to estimate squared means")
    if args.action == "prepare":
        save_new(args.path, validated_plan(args.shots))
    elif args.action == "submit":
        submit(args.path, args.shots)
    else:
        collect(args.path)


if __name__ == "__main__":
    main()
