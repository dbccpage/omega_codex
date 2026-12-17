# One and Aleph

Experimental only. AuthorityEffect: None.

**Start with [repair](012_Construction.lean).** For existence tests, preserving the old answers permits exactly the new generator supports that are unions of old ones. With addition, multiplication and constants, subtract a common constant contribution from the target. Its remaining support must be a finite nonempty intersection of such unions. This corrects the archived lattice criterion. [R02](002_obstructions.md#two-independent-losses) gives the smallest failure.

|Lean 4.33.0 · independent files|Checked content|
|---|---|
|[Boundary](007_Boundary.lean)|Cotransitivity, parity wiring and pins, readout collisions, rotation and phase tests|
|[Words](013_Words.lean)|Split maps, infinite grounded orbit, word semantics in all split models, incompatible quotients and impossibility of pairing|
|[Reports](010_Reports.lean)|Realized and total decoding, future agreement, required mergers, abstract C14 criterion under the adjoining law|
|[Construction](012_Construction.lean)|Union criterion, parity exclusion, overflow equivalence and corrected repair theorem|
|[Chains](011_Chains.lean)|Nontransitive edges, reachability order, exact joint kernel, unit/base/EK obstructions, row bound, no three levels and base dichotomy necessity|

[Spine and counting proof](000_mathematical_spine.md) · [Review](001_review_and_disposition.md) · [Obstructions](002_obstructions.md) · [20 targets](003_frontier_dag.md) · [Three prompts](004_next_three_prompts.md) · [Source map](005_provenance.tsv) · [G1–3](RESEARCH_CONTRACT.md)

## Replay

Run lean on each linked file individually with the [pinned toolchain](../../fm/lean/lean-toolchain). The five proof files use default imports. The executable also imports Std.Data.HashMap. Each file prints dependencies for every theorem. Of 74 declarations, 32 use no axioms, 8 use propext, 21 use propext and Quot.sound, 13 additionally use Classical.choice. No added axioms. The two original gemini_001.md Lean blocks failed standalone with 13 and 9 diagnostics headed error (first at block lines 144 and 137). The new files prove their own statements. No general Lean enumeration of Bell numbers or staircase formula is claimed.

From the repository root with CPython 3.12.12 and Lean 4.33.0 (d8b18978322de05a8f3dba51ef03cf5461676c17):

```powershell
Get-ChildItem experiments/900_one_aleph/*.lean | ForEach-Object { lean $_.FullName; if ($LASTEXITCODE) { throw $_.Name } }
python3.12 -B -m unittest discover -s omega_engine_one_aleph_ir/tests -p test_component_boundary.py
Push-Location atlas/papers/000_anomalon_cosmos/ANA-668-ALEPH/code
python3.12 -B -c "import test_observation_construction as t; print([f() or k for k,f in vars(t).items() if k.startswith('test_')])"
Pop-Location
```

[Lean finite replay](006_Finite.lean) passed. Ideal DP agrees with the staircase formula n=1…8, including 292864 extensions and 48048 K-first at five. B sizes 1,2,11,170,7429 through five. All lawful tables 1,14,594 through three. Unit EK 1,2,3,11 through four and upper 1,1,2,9,76 through five. All simple graphs through six slots give 1,2,5,15,52,203 partitions. Independent temporary Python enumeration reproduced the counts and wire totals 8,16,8. Lean #eval is computational evidence. The three IR tests and six direct paper tests passed. pytest unavailable on this interpreter. PostgreSQL packet query timed out, so the review used the Git sources and CMP-008 card. No full Lake or Cargo build.

Originals preserved in [Git history](https://github.com/dbccpage/omega_codex/tree/7f42dbf53f870d9794a1d9a270e4ff0acc5b2c3b/experiments/900_one_aleph). Active size excludes archived bytes. See [review](001_review_and_disposition.md) for counting rules.

126 files / 3,846,762 bytes → 14 files / 132157 bytes including provenance.
