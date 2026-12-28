"""Brev replay of the local finite-shot sweep and schedule comparison."""

import argparse
from concurrent.futures import ProcessPoolExecutor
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
from qiskit_aer import AerSimulator
from qiskit_aer.noise import NoiseModel, ReadoutError, depolarizing_error

from aer_gap_statistics import analyse
from clifford_graph_local import (
    AXES, LABELS, NOISE, SIZES, cone, measurement_axes,
    outcome_distribution, product_minimax, star_signal,
)


PRIMARY_SHOTS = 1<<16
PRECISION_SHOTS = 1<<25


def input_circuit(n, label, schedule, noise, *, full=False):
    p1,p2,_ = noise
    if full:
        if n != 8:
            raise ValueError("full density matrix reserved for the eight-qubit control")
        m = n//2
        sites,axes = measurement_axes(n,label)
        gates = [(a,m+(a+j)%m) for a in range(m) for j in range(4)]
    else:
        n,sites,axes,gates = cone(n,label,schedule)
    circuit = QuantumCircuit(n)
    circuit.h(range(n))
    local_prepare = depolarizing_error(p1,1).to_instruction() if p1 else None
    if local_prepare is not None:
        for qubit in range(n):
            circuit.append(local_prepare,[qubit])
    one = depolarizing_error(p2,1).to_instruction() if p2 else None
    two = depolarizing_error(p2,2).to_instruction() if p2 else None
    for a,b in gates:
        if min(a,b) >= 0:
            if full:
                circuit.rzz(math.pi/2,a,b)
            else:
                circuit.cz(a,b)
            if two is not None:
                circuit.append(two,[a,b])
        elif one is not None:
            circuit.append(one,[max(a,b)])
    for v,axis in zip(sites,axes,strict=True):
        if axis == "Y":
            circuit.sdg(v)
        if axis in "XY":
            circuit.h(v)
    return circuit,sites


def exact_aer(sim, prep, sites, readout):
    exact = prep.copy()
    exact.save_probabilities(sites, label="p")
    task = sim.run(exact,shots=1).result()
    p = task.data(0)["p"]
    n = len(sites)
    # save_probabilities precedes readout. Convolve the exact probability
    # table with the same independent symmetric flips used by the sampler.
    return [sum(v * readout**((i^j).bit_count()) * (1-readout)**(n-(i^j).bit_count())
                for j,v in enumerate(p)) for i in range(1<<n)]


def run_setting(task):
    n,noise,label,schedule,kind,seed = task
    sim = AerSimulator(method="density_matrix", max_parallel_threads=1)
    circuit,sites = input_circuit(n,label,schedule,noise)
    exact = outcome_distribution(n,label,schedule,noise)
    error = max(abs(a-b) for a,b in zip(exact,exact_aer(sim,circuit,sites,noise[2]),strict=True))
    if kind == "control":
        full,full_sites = input_circuit(n,label,schedule,noise,full=True)
        error = max(error, max(abs(a-b) for a,b in zip(
            exact, exact_aer(sim,full,full_sites,noise[2]), strict=True)))
    if error > 1e-12:
        raise ValueError(f"probability mismatch {task}: {error}")
    counts = None
    if kind == "primary":
        measured = QuantumCircuit(circuit.num_qubits,len(sites))
        measured.compose(circuit,inplace=True)
        measured.measure(sites,range(len(sites)))
        model = NoiseModel()
        q = noise[2]
        if q:
            model.add_all_qubit_readout_error(ReadoutError([[1-q,q],[q,1-q]]))
        sampled = sim.run(measured,shots=PRIMARY_SHOTS,seed_simulator=seed,noise_model=model).result()
        counts = dict(sampled.get_counts(0))
    elif kind == "precision":
        # Multinomial draws have exactly the same joint count law as shots
        # from the independently checked simulator probabilities.
        picked = np.random.default_rng(seed).multinomial(PRECISION_SHOTS,exact)
        counts = {f"{i:0{len(sites)}b}":int(v) for i,v in enumerate(picked) if v}
    return counts,error,circuit.num_qubits


def tasks_for(n, noise, schedule, kind, base):
    return [(n,noise,label,schedule,kind,base+index) for index,label in enumerate(LABELS)]


def aggregate(group_tasks, rows):
    return [{
        "qubits": tasks[0][0], "noise": tasks[0][1], "offset": 0,
        "schedule": tasks[0][3],
        "seed_by_setting": {t[2]:t[5] for t in tasks},
        "counts": {t[2]:data[0] for t,data in zip(tasks,group,strict=True)},
    } for tasks,group in zip(group_tasks,rows,strict=True)]


def cursor(rows, n):
    group = [rows[i:i+len(LABELS)] for i in range(0,n*len(LABELS),len(LABELS))]
    return group,rows[n*len(LABELS):]


def run_trials(workers):
    primary = [tasks_for(n,noise,"row","primary",680024+1000*i+20*j)
               for i,n in enumerate(SIZES) for j,noise in enumerate(NOISE)]
    control = [tasks_for(8,noise,"row","control",0) for noise in NOISE]
    precision = [tasks_for(SIZES[-1],NOISE[-1],schedule,"precision",971124+20*i)
                 for i,schedule in enumerate(("row","matching"))]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        rows = list(pool.map(run_setting,(t for group in primary+control+precision for t in group),chunksize=1))
    a,b = cursor(rows,len(primary))
    c,d = cursor(b,len(control))
    e,_ = cursor(d,len(precision))
    checks = {
        "full_eight_qubit_original_rzz_probability_tables": len(control)*len(LABELS),
        "max_full_eight_qubit_probability_disagreement": max(row[1] for group in c for row in group),
        "max_primary_probability_disagreement": max(row[1] for group in a for row in group),
        "max_precision_probability_disagreement": max(row[1] for group in e for row in group),
        "max_cone_qubits": max(row[2] for row in rows),
    }
    return ({"shots_per_circuit":PRIMARY_SHOTS,"conditions":aggregate(primary,a)},
            {"shots_per_circuit":PRECISION_SHOTS,"conditions":aggregate(precision,e)},checks)


def intervals(raw):
    result = analyse(raw)
    for report,case in zip(result["conditions"],raw["conditions"],strict=True):
        report.update(qubits=case["qubits"],schedule=case["schedule"])
    return result


def resolution_trial(task):
    schedule,budget,seed = task
    trials = 4096
    rng = np.random.default_rng(seed)
    n = SIZES[-1]
    bit_means = {}
    for label in LABELS:
        dist = outcome_distribution(n,label,schedule,NOISE[-1])
        sampled = rng.multinomial(budget,dist,size=trials) / budget
        masks = range(1,32) if label == "star" else (1,2,3)
        signs = np.array([[(-1)**((mask & i).bit_count()%2) for mask in masks]
                          for i in range(len(dist))])
        bit_means[label] = sampled @ signs
    radius = math.sqrt(2*math.log(2*42/.05)/budget)
    left = {a:bit_means[a+"X"][:,0] for a in AXES}
    right = {b:bit_means["X"+b][:,1] for b in AXES}
    upper_squared = np.zeros(trials)
    for a in AXES:
        for b in AXES:
            cov = bit_means[a+b][:,2]-left[a]*right[b]
            upper_squared += (abs(cov)+radius*(1+abs(left[a])+abs(right[b]))+radius**2)**2
    upper = np.minimum(2,np.sqrt(upper_squared))
    star = bit_means["star"]
    singles = np.minimum(1,np.abs(star[:,[0,1,3,7,15]])+radius)
    passes = upper+np.prod(upper[:,None]+singles,axis=1) < np.maximum(0,abs(star[:,30])-radius)
    return {"schedule":schedule,"shots_per_circuit":budget,"seed":seed,"trials":trials,
            "resolved":int(np.count_nonzero(passes))}


def star_exposure_census(n):
    m = n//2
    left = np.arange(m)
    exposed = np.full(m,4,dtype=np.int8)
    for j in range(4):
        right = (left+j)%m
        for k in range(4):
            exposed += (right-k)%m > left
    summary = {int(k):int(count) for k,count in enumerate(np.bincount(exposed)) if count}
    # Every right endpoint sees the four different within-row positions.
    summary[10] = summary.get(10,0)+m
    return {"qubits":n,"edges":2*n,"row_exposure_histogram":summary,
            "matching_exposure_histogram":{10:n}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("--workers",type=int,default=32)
    args = parser.parse_args()
    cpus = len(os.sched_getaffinity(0))
    workers = min(cpus,args.workers)
    root = args.output
    root.mkdir(parents=True,exist_ok=True)
    start = time.perf_counter()
    primary,precision,checks = run_trials(workers)
    print("Finished all Aer probability controls and shot circuits",flush=True)
    budgets = (1<<16,1<<18,1<<20,1<<22,1<<24,1<<25)
    designs = [(schedule,budget,123824+10*i+j) for i,schedule in enumerate(("row","matching"))
               for j,budget in enumerate(budgets)]
    with ProcessPoolExecutor(max_workers=min(workers,len(designs))) as pool:
        resolution = list(pool.map(resolution_trial,designs))
    artefacts = {
        "large_clifford_counts.json":primary,
        "large_clifford_intervals.json":intervals(primary),
        "large_clifford_precision_counts.json":precision,
        "large_clifford_precision_intervals.json":intervals(precision),
        "large_clifford_resolution.json":{
            "scope":"Multinomial design simulations at the strongest noise setting",
            "confidence":.95,
            "monte_carlo_joint_radius":math.sqrt(math.log(2*len(designs)/.05)/(2*4096)),
            "budgets":resolution,
        },
    }
    for name,data in artefacts.items():
        (root/name).write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    home = Path(__file__).resolve().parent
    hashes = {name:sha256((root/name).read_bytes()).hexdigest() for name in artefacts}
    hashes.update({name:sha256((home/name).read_bytes()).hexdigest() for name in (
        "aer_clifford_graph_sweep.py","clifford_graph_local.py","aer_gap_statistics.py")})
    process = resource.getrusage(resource.RUSAGE_SELF)
    children = resource.getrusage(resource.RUSAGE_CHILDREN)
    receipt = {
        "host":platform.node(),"python":platform.python_version(),"numpy":np.__version__,
        "qiskit":qiskit.__version__,"aer":qiskit_aer.__version__,
        "available_logical_cpus":cpus,"worker_processes":workers,
        "wall_seconds":time.perf_counter()-start,
        "cpu_seconds":process.ru_utime+process.ru_stime+children.ru_utime+children.ru_stime,
        "largest_worker_peak_rss_kib":children.ru_maxrss,"driver_peak_rss_kib":process.ru_maxrss,
        "checks":checks,"sha256":hashes,"exposures":[star_exposure_census(n) for n in SIZES],
        "strongest_noise_star":[star_signal(NOISE[-1],k) for k in (16,10)],
        "balanced_product_minimax":[product_minimax(star_signal(noise,10)) for noise in NOISE],
        "size_method":"Aer density-matrix simulation of exact local probability reductions",
    }
    (root/"large_clifford_brev.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({k:receipt[k] for k in ("checks","wall_seconds","cpu_seconds","exposures")},indent=2))


if __name__ == "__main__":
    main()
