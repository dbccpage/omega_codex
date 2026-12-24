# What warrants carrying a distinction across a conformal boundary?

## Source comparison

In the ABC interview Penrose uses the loss of mass-bearing clocks and rulers to motivate why the remote future might be described without a metric scale. The Jaimungal captions give a similar explanation. The two ABC files come from the same interview, and the Substack item is the host's companion. The interview passages give the intuition. The repository copies of those interviews are no longer in the tree.

Meissner and Penrose propose a much richer claim in §§ I–II. The earlier aeon's future conformal infinity and the next aeon's conformally stretched Big Bang share a spacelike three-surface. Their model supplies geometry and proposed physics near that surface, with a smooth conformal structure away from the proposed Hawking points. Markwell and Stevens study an additional choice within a specified CCC framework. Their abstract and § 7 identify conditions on the conformal factor and give a class of solutions that fit Penrose's requirements subject to an additional relation. The joining of the two sides, the field equations across the join, and recovery of metric scale are distinct questions. [Meissner and Penrose (2025)](https://arxiv.org/abs/2503.24263v1) · [Markwell and Stevens (2023)](https://doi.org/10.1007/s10714-023-03142-3)

The point of agreement is that loss of scale can leave distinctions available. The disagreement concerns the warrant for *which* distinction continues where. In the containerless account each side has local relations and records, and any proposed identification must be justified by terms shared across the comparison. A common chart can express a proposed match. Its ability to do so leaves the matching question open. [Containerless presentation independence](sustained_witnessed_difference_program.md)

## Finite comparison

Each side has two tracks, with a data port and a calibration port on each. The signed squared intervals, in labels `calibration 0`, `calibration 1`, `data 0`, `data 1`, are `(4, -1, 3, 3, -1, 4)` in lexicographic edge order. Rescale the target table by `7/3`. The GR canonical representatives and causal signs agree. The terms preserve port roles and each track's calibration-to-data link, allowing precisely the identity and the simultaneous exchange of both tracks. The source record starts at `data 0`. The two permitted maps deliver it to `data 0` and `data 1` respectively.

Add a matching observation for the calibration port on source track `1`. The observation picks out one of the two bijections. The source track, source calibration track, and received calibration track determine the delivery by XOR. Renaming the tracks independently carries the delivery along with the target renaming. Erasing the calibration observation restores the original two deliveries. The input is a separate port observation, and the output is the destination of the data record. [Shared fixture](../evidence/conformal_crossover_fixture.json) · [GR report descent](../../../atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/lean4/GR002/ConformalScaleDescent.lean)

Lean proves the collision, absence of a decoder through the fixed-local-report quotient, calibrated decoding, and coherent relabeling. Python and Rust check the conformal interval fixture and matching calculation. This finite comparison leaves physical crossover, survival of an actual record, and the continuum or point-dependent Weyl problem open. [Lean](../lean4/review/ConformalCrossover.lean) · [Python replay](../code/python/conformal_crossover.py) · [Rust replay](../../../code/rust/checks/checks_g07/tests/test_chalmers_conformal_crossover.rs)

## Replay

From the repository root with the pinned Lean 4.33.0 toolchain and a GR002 build cache, use:

```sh
(cd atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/lean4 && lake build GR002.ConformalScaleDescent)
LEAN_PATH=atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/lean4/.lake/build/lib/lean \
  lean experiments/ana_000_to_chalmers/lean4/review/ConformalCrossover.lean
PYTHONPATH=atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/src \
  python experiments/ana_000_to_chalmers/code/python/conformal_crossover.py
cargo test --offline --locked --manifest-path code/rust/Cargo.toml \
  -p checks_g07 --no-default-features --test test_chalmers_conformal_crossover
```
