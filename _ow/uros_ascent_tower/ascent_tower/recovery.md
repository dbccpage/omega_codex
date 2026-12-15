# Recovery priorities for omega_engine v0.0.0

Disposition: accept the file inventory. Refine the recovery priorities before any migration.

The file ratings in `inventory.json`, `worth_keeping.md`, and `history.md` stay as recorded. This note does not re-rate files. Those ratings cover v0.0.0 Python and Rust only. They do not close v0.0.1, v0.0.2, v0.1.0, or the UROS tower. The accepted first pass over the eleven later reports, and the hash check that followed it, are in `_ow/omega_epistemic/omega_engine_v0_reviews/11-consolidated-disposition.md`. The byte match between this inventory and the flattened tree those reports read is `_ow/omega_epistemic/omega_engine_v0_reviews/12-v0-file-review-match.md`. This note separates four kinds of value that the 1-5 scale folds together, and it names the mechanisms to investigate first.

The file rating answers one question: does this historical file contain a definition, contract, or algorithm the live checkout can still mine? That question is the right one for a port. Reconstructing the engine also asks what connects those files.

| Kind of value | Question |
| --- | --- |
| Mathematical | Does the file hold a definition, theorem, or counterexample worth checking? |
| Computational | Does it implement an algorithm the live owner can run? |
| Architectural | Does it connect mechanisms that the live tree now holds apart? |
| Experimental | Does it preserve a comparison, a failure, or a hypothesis worth a new trial? |

A file can be redundant as arithmetic and still be the record of an interaction. A failed implementation can hold a hypothesis. A correct implementation can be unnecessary when the live crate already owns the mathematics. The mechanism list is `mechanisms.json`.

No historical source file is modified here. No file in the archive is compiled here. Live-owner names below are the inventory's suggested owners. They still need a line-level check before a port.

## SBE as an experimental programme

`omega_core/src/engines/sbe.rs` is rating 3, history. The inventory says the density-matrix observables are already in `code/rust/math/linear_algebra/linear_algebra/density.rs`, and that the process path turns character bigrams into a 28 by 28 matrix and labels symmetry by thresholds. On matrix arithmetic, that rating stands.

The interaction the file sits in is a separate object. Retain the programme. Leave the float implementation and the threshold labels in the archive.

| File | Rating | What the inventory records |
| --- | --- | --- |
| `omega_core/src/engines/sbe.rs` | 3 history | Density-matrix observables and a bigram matrix with threshold labels |
| `omega_core/src/engines/quantum_presheaf.rs` | 3 history | Event dimension from the size of the past, restriction as partial-trace indices |
| `omega_core/src/engines/cptp_proof_engine.rs` | 4 lift | Kraus mixture, then an edgewise norm comparison within `1e-8`. The inventory says this is not an exact certificate |
| `omega_core/src/engines/magic_gap.rs` | 4 lift | Stabilizer entropy, frustrated plaquettes, and a sampled gap paired with an average sign |
| `omega_core/src/engines/symmetry_breaking.rs` | 2 weak | A gap flag and a pruning search. The inventory calls the truth test a toy |
| `omega_core/src/prompt/forge.rs` | 3 history | Freezes a prompt morphism when recent edit distances and SBE variances sit under cutoffs |
| `omega_core/src/prompt/genealogy.rs` | 3 history | A JSONL ledger of morphism runs. The inventory says this is a prompt ledger, not a receipt |
| `omega_core/src/engines/habit_crystallizer.rs` | 4 lift | Counts repeated input and output hashes and emits `ReadyToHarden`. It does not register an operation |

`quantum_presheaf.rs` is history in the file inventory, not lift. The channel comparison in `cptp_proof_engine.rs` is the lift-rated piece. The programme is the row of interactions, not a promotion of every row to keep.

## Crystallization

Several files try to turn a repeated success into a reusable operation. The inventory is consistent about the limit of that attempt: repetition is recorded, and a proof is not.

| File | Rating | What is actually there |
| --- | --- | --- |
| `omega_core/src/engines/habit_crystallizer.rs` | 4 | Consecutive identical pairs, then `ReadyToHarden` |
| `application/agents/crystallizer.py` | 4 | A hash count, and SQL that marks a pattern crystallized at five |
| `application/services/crystallizer.py` | 4 | Repeated debate outcomes, a compression check on names and imports, then a file write |
| `application/agents/workflow/learning/pipeline.py` | 4 | A graduation predicate, then a request that a generator write a handler |
| `application/agents/workflow/dispatch/deterministic.py` | 3 | Handlers keyed by task type. Builtins are echo and noop |
| `application/services/scheme_detector.py` | 5 | An AST score against named recursion schemes |

The chain to reconstruct, inside Aleph IR and Woland:

$$
\begin{aligned}
\text{Investigation}
&\longrightarrow \text{Successful construction}\\
&\longrightarrow \text{Structural recognition}\\
&\longrightarrow \text{Verified generalization}\\
&\longrightarrow \text{Reusable operation}.
\end{aligned}
$$

Repetition proposes crystallization. A checked generalization licenses it. Five matching hashes are a candidate list. They are not a theorem.

This is the computational form of the Tower compression hypothesis. The historical `habit_crystallizer` stops at the proposal.

## The three keep files

### `application/services/scheme_detector.py`

Rating 5. Evidence symbol `score_scheme`. The file walks a Python function into a recursion skeleton and scores it against catamorphism, anamorphism, hylomorphism, paramorphism, histomorphism, and apomorphism. Required signals take a minimum. Bonuses take a maximum. Forbidden signals zero the score. The header calls the file a prototype.

That score is a candidate generator for Aleph IR. It is not a semantic equivalence test. The progression to investigate is:

$$
\text{Syntactic pattern}
\longrightarrow
\text{Candidate mathematical law}
\longrightarrow
\text{Lean verification}.
$$

A later question is whether those scheme names themselves have a common representation. The catalog in the file is the starting list, not the last list.

### `domain/invariants/temporal_monitor.py`

Rating 5. Evidence symbol `TemporalMonitor`. The contract checks bounded response after a trigger, strict decrease of a side fuel sequence, and require-entry against a trace that succeeds because it never started. The inventory also says the monotonic check ignores `field_name`, and the file imports `anomalon_kernel`.

Recover the contract into Woland's run discipline. The distinction to keep is:

$$
\text{Resolved}
\neq
\text{Exhausted}
\neq
\text{Never attempted}.
$$

The sprint copy at `.sprints/000_sprint_archive/140/src/temporal_monitor.py` is rating 4. Its `check_or_raise` does not raise. The domain file is the contract to read. The Python module is not the thing to port as a unit.

### `omega_core/src/ascent/orbit_reduction.rs`

Rating 5. Evidence symbol `compute_orbit_reduction`. This is the direct mathematical survivor of the Ascent Tower. `LatticeSymmetry` stores generators for a chain reflection, a dihedral ring, periodic square and honeycomb lattices, a kagome cell chain, and the symmetric group. `induced_h1_action` row-reduces a cycle basis over GF(2). `compute_orbit_reduction` flood-fills orbits for $\beta_1$ at most 20, uses Burnside when the enumerated group has order at most 5000, and for larger groups only sums generator fixed spaces.

The inventory records three implementation boundaries:

- A missing image edge is reported as index 0.
- $\beta_1$ above 63 yields a zero action.
- The large-group branch is not Burnside's lemma.

The lemma to test, for a finite group $G$ acting on a finite set $X$, is

$$
|X/G|
=
\frac{1}{|G|}
\sum_{g \in G} |\operatorname{Fix}(g)|.
$$

Where the declared symmetries preserve the computation being counted, an orbit representative can stand for the sector. That is one finite instance of compression by a symmetry that has been exhibited. It is the first historical reconstruction experiment for Aleph, after the three boundaries above are fenced out of any cited count. The live `checks_g06` Burnside count is a different family.

## Categorical algorithms

These files are rating 4. The inventory says several of them compute something the live shell does not. It does not say they satisfy the universal property of the construction they name. That check is still open. Until it is done, the historical algorithm is a candidate, not a replacement.

| File | Inventory evidence | Priority |
| --- | --- | --- |
| `omega_core/src/catkit/kan_finite.rs` | `left_kan`: coend quotient by union-find, right Kan by enumerating tuples. Live `limits_colimits/kan_extension.rs` is described as a label shell. A missing tuple index becomes 0 | High |
| `omega_core/src/catkit/presheaf.rs` | Sieve closure, pullback, meet, join, Heyting implication. Naturality check returns true. Heyting top and bottom are unreachable | High |
| `omega_core/src/catkit/category_laws.rs` | Poset category by reachability, then identity, associativity, and closure checks | High |
| `omega_core/src/catkit/dsl_gen.rs` | Free tree of pure and roll, `flat_map`, and a catamorphism into an algebra | High |
| `omega_core/src/catkit/fock_compress.rs` | Quotient differential with a Koszul sign. Magnitudes are floats | High |
| `omega_core/src/catkit/zx.rs` | Fusion, identity removal, double-wire cancellation, color change. The magic-state step zeroes a phase and deletes a node without reconnecting neighbors | High, after that step is fenced |
| `omega_core/src/catkit/session.rs` | Send, receive, choose, offer, close, with duality. Transport is type-erased | Medium |
| `omega_core/src/catkit/gauge_operad.rs` | Region inclusion and an additive winding cocycle. The descent obstruction for U(1) is a sum of windings, not a cohomology class | Medium |
| `omega_core/src/engines/spectral_sequence.rs` | E1 by deleting image labels. Higher differentials are zero, so the run stops at page 1 | Low until the page differential is a quotient |

There is no reason to commission a fresh Kan extension if `left_kan` survives a universal-property check on a finite example. That check is the gate. The historical file is the input.

The byte copies under `code/rust/historical/omega_engine_v0/` were removed. The finite category laws and the refusing Kan calculation live in `src/omega_engine_v0`. A missing tuple index is a refusal there, and the calculation is not a universal-property certificate. The Burnside estimate, the Python bindings, the serde files, the float Fock magnitudes, and the magic-state step that deletes a node were not borrowed. The archive originals are unchanged. The live `kan_extension.rs` shell is still not that calculation.

## One ascent, as a regression

`omega_core/src/ascent/kolmogorov.rs` is rating 2. `MinimalDescription::encode` writes a label and a stand-in energy, then sets `is_optimal` on every branch. `UrosStatus` marks the result sovereign from that stamp. That file is not a compressor.

`omega_core/src/ascent/tower.rs` is rating 4. `omniversal_ascent` computes $\beta_1$, counts $2^{\beta_1}$, and can replace the sector count by an orbit count. The proof context it builds does not match `proof_types::TowerProofContext`, so the two files do not compile together as written. The kagome builder is a 1D triangle chain.

Do not repair Meta-11 through Meta-20 as a stack. Reconstruct one ascent and record the cost on both sides:

$$
\begin{aligned}
&\text{Signed graph}\\
&\quad\Downarrow\\
&\text{GF}(2)\text{ cochain}\\
&\quad\Downarrow\\
&\text{Sign obstruction class}\\
&\quad\Downarrow\\
&\text{Admissible symmetry action}\\
&\quad\Downarrow\\
&\text{Orbit representatives}\\
&\quad\Downarrow\\
&\text{Verified reduction of one named computation}.
\end{aligned}
$$

At each arrow, record what was introduced, what was dropped, what was preserved, and which count became smaller. Compare description size and operation count before and after. A pass on one finite problem says why the ascent helped on that problem. It does not settle the fermion sign problem.

## Priorities

These rows are the recovery order. They are not a claim that the reviewers assigned them. They are not a license to port the named files.

| Priority | Direction | Destination | First sources |
| --- | --- | --- | --- |
| P0 | Scheme recognition, then a candidate law, then a Lean check | Aleph IR | `scheme_detector.py` |
| P0 | Crystallization that waits for a checked generalization | Aleph IR and Woland | `habit_crystallizer.rs`, `crystallizer.py`, `learning/pipeline.py` |
| P0 | Orbit compression with the three boundaries fenced | Aleph and finite QM | `orbit_reduction.rs` |
| P0 | The SBE programme: presentation, restriction, channel comparison | The quantum reasoning work | The eight-file table above |
| P1 | Finite Kan extension and sieve algebra, after a universal-property check | Aleph mathematics | `kan_finite.rs`, `presheaf.rs`, `category_laws.rs` |
| P1 | Free syntax and an interpreter | IR and operads | `dsl_gen.rs` |
| P1 | Exact cancellation and sign obstruction | Finite QM | `fock_compress.rs`, `zx.rs` with the magic-state step fenced |
| P1 | Bounded runs and the three-way stop | Woland | `temporal_monitor.py` |
| P2 | Prompt genealogy and replay | PFP and Woland | `prompt/genealogy.rs`, `prompt/forge.rs` |
| Archive | Persona cards, the Meta-11 through Meta-20 stack, product shells | The archive | `domain/agents` prompt cards, `kolmogorov.rs`, news, WordPress, marketing |

## What this leaves open

The five ideas to hold together are obstruction, structural extension, compositional discovery, verified crystallization, and retrospective compression. Whether they collapse to fewer mechanisms is open. `mechanisms.json` starts with six rows so that a later pass can merge them with evidence.

The original Tower tried to name the whole ascent in advance. The experiment above runs one ascent, writes the cost, and stops.
