# Pattern of omega_engine v0.0.0

This note reads the archive at `_ow/omega_engine_archive-main/omega_engine_v0.0.0` against the live checkout `omega_codex_1`. The file ratings are in `inventory.json`. The files worth mining are in `worth_keeping.md`. The ancestor list is in `history.md`. The accepted follow-up is in `recovery.md` and `mechanisms.json`. Those two files do not change the 1-5 ratings.

Thirty reviewers read all 1,024 Python files and all 180 Rust files. Coverage check: 1,204 paths, each once. Ratings: 3 keep, 137 lift, 333 history, 652 weak, 79 shit.

## One kernel, four coats

A problem enters `application/omega_entrypoint.py` at `solve_problem`. The function runs Meta-10 axioms, then Meta-9 rule choice, then `omega_py.bindings.scan`. That scan is `omega_core::scan` in `omega_core/src/lib.rs`. Scan lifts source through `functors::u::U`, runs arrow `check_magic_numbers` (rule Ω006), and logs a publish on `CategoricalBus`.

`CategoricalBus` in `omega_core/src/bus.rs` is a `TypeId` map of handlers. The name says category. The code is a typed event list.

`omega_engine.yaml` is the knob file for the character pipeline: monkey generates, jester attacks, sentinel validates, cartographer maps, stabilizer consolidates, curator judges. That six-seat loop, later expanded to a twenty-role retinue, is the ancestor of Woland.

The live checkout still has the first three coats, under other names. The fourth is the one the file inventory did not name:

1. Obstruction and sign. `omega_core/src/catkit` and `omega_core/src/engines` try to say when a finite structure does not extend: L1, Čech nerves, Heyting residuals, finite Kan extensions, fermion sign, Lefschetz thimbles, ZX phases, and Aut(G) orbits on H¹ sign sectors. The live side of this coat is `code/rust` (`math`, `solvers`, `po`, `wdp`) and the finite-obstruction and projection-obstruction papers.
2. Fail-closed process. Latches, temporal bounds, hash-chain witnesses, capability gates, two-row evaluation receipts, and sprint transition tables. The live side is receipts, governance gates, `three_role_gate`, `auth_incompleteness`, and `lggr`.
3. A retinue of roles. `domain/agents` is mostly prompt cards. A few files are executable ports (`woland.py`, `demiurge.py`, `council.py`). The live side is the Woland swarm and the pedagogy gates.
4. Conversion of a successful investigation into a reusable operation. Added after the file inventory was accepted. Repetition proposes a candidate. A checked generalization licenses it. The historical files name the proposal step. `habit_crystallizer.rs` counts repeated pairs and emits `ReadyToHarden`. It does not register a new operation. The live side of this coat is Aleph IR and Woland. The sources, the license step, and the priorities are in `recovery.md`.

`docs/INDEX.md` calls the same split by another route: an encyclopedia whose working core is the fermion sign problem, a category-theory layer, and a bounty list. The bounty list is the homework that filled `application/engines/hardened_lambdas` and much of `omega_core/src/engines`.

## What the directory tree is

| Path | Files | Role in the pattern |
| --- | ---: | --- |
| `omega_core/src` | 180 Rust | The kernel. catkit, engines, ascent, prompt forge, meta-9 and meta-10. |
| `domain` | 261 Python | Types, invariants, retinue cards, rules, pedagogy, ports. |
| `application` | 484 Python | Services, agent handlers, hardened-lambda bounties, SDLC, news, WordPress. |
| `infrastructure` | 86 Python | Config, persistence, security scan, logging. |
| `omega_py` | 57 Python | Python adapter over the Rust kernel. Many shims. |
| `frontend` | 38 Python | CLI and a story-engine UI. |
| `.sprints` | 52 Python | Archived latch, witness, and saga experiments. |
| other dotfolders and `scripts` | 46 Python | Compost demos, consciousness homework, sign-attack scripts. |

`application/services` is the wide coat. It holds the scheme detector, the crystallizer, codegen safety, education phases, pedagogy prerequisites, and also marketing, news, and WordPress. The kernel does not depend on those product services. `service_lib` is largely a re-export of types defined elsewhere.

`domain/agents` is a catalog of seats. Most files are an `Aspect` constant plus a system prompt. The executable residue is the state protocol, the council loop, the demiurge port pipeline, and the Woland job-posting facade.

## What is worth keeping

Three files rated 5. Each one still needs a check before anyone cites a number from it.

- `domain/invariants/temporal_monitor.py`. Bounded response, strict decrease of a fuel field, and a require-entry check. This is the contract shape behind live gate monitors. The header says Mature. The import path is `anomalon_kernel`, so the file is a design record in this tree.
- `application/services/scheme_detector.py`. Classifies a Python function AST against recursion schemes (cata, ana, hylo, and the rest) with required, bonus, and forbidden signals. The header says Prototype. The live code-manipulation and operad work can mine the signal table. The tropical End and Coend wording is min and max, not a theorem.
- `omega_core/src/ascent/orbit_reduction.rs`. Named lattice symmetries acting on sign sectors, with a group-order formula and an orbit count. The header says Goo. Keep the comparison class (chain, ring, square, honeycomb, kagome). Check the Burnside branch before treating an orbit count as a result.

The 137 lift files cluster in four places:

- `omega_core/src` (41). Finite Kan extension, presheaf sieves, Fock compression, Čech Betti numbers, Heyting residual, the sign reactor, the GF(2) cycle-space obstruction, the Hamiltonian descent bridge, the seven-rule sign latch, ZX phases, and the spectral-sequence page machine. Several of these fill a hole the live shells still leave open. Several also contain a known false step. `worldline_complex.rs` records a stoquastic result over GF(2) that the reviewer marked false. Mine with that warning attached.
- `application/engines/hardened_lambdas` (17). L1 uniqueness countermodels, pullback collapse, tree-versus-ring obstruction, Grothendieck covering pullback, Koszul pairing, dimensional collapse, the universal-coefficient functor, twisted cohomology, and the Heyting chain. These are the Python twin of catkit.
- `application/services` and `application/agents` (30). Scheme detection, crystallizer invariant, claim-versus-reality congruence, hashed event spine, fail-closed capability gate, two-row evaluation receipt, bounded workflow queue, codegen write gate, pedagogy prerequisite ladder, repetition-code syndrome table.
- `domain` invariants, rules, and verification (about 20). Latch combinators, witness hash chain, governance adjacency audit, Meta-10 signature and evidence shapes, dimensional homogeneity, classical-limit check, skill-markdown gate extraction.

`scripts/attack_004_solvable_models.py` and `scripts/attack_001_thimble_sweep.py` are lift as comparison-class records for the fermion-sign and Lefschetz work, not as solvers.

## What is history

Three hundred thirty-three files document a real ancestor and should not be ported.

The retinue prompt cards in `domain/agents` are the largest history block. They name seats the live swarm still has. They do not define the seats.

The catkit and engine sketches that stop at a type name, a single example, or a stub differential are the second block. They are the map of which objects v0 already tried.

The sprint archive, the SDLC phase machine, and the education outline-expand-compress-validate chain are the third block. The live pedagogy gates and receipt shape come from that chain. The phase executors do not.

## What to leave

Six hundred fifty-two files are weak: re-exports, empty shims, character prompts with no contract, generated physics demos, and duplicate retinue star-imports.

Seventy-nine files are shit: compost numerical toys, broken consciousness runners, fake success paths, credential-shaped config, and scripts that claim a result they do not compute. The slice-30 reviewer flagged two scripts in that last class. The slice-07 reviewer flagged a quantum-error-correction file that reports success it does not earn.

News scrapers, WordPress clients, marketing, Vertex demos, and the scam-session UI are a product shell. They are not the engine.

## How to use this

Open `worth_keeping.md` for the 140 files that repay a second reading. Open `history.md` when the question is where a live name came from. Open `inventory.json` for the rating, the one-line summary, the evidence symbol, and the slice id of any single file. Open `recovery.md` for the mechanism priorities. Open `mechanisms.json` for the six mechanisms and their historical sources.

Do not treat a rating of 5 as permission to copy the file into `code/rust` or `anomalon`. Do not treat the 140 keep and lift files as a migration queue. The next step is the P0 list in `recovery.md`. A line-level check against the live owner comes before any port.
