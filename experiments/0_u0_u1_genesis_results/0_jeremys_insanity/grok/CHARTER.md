# Grok cosmos draft

AuthorityEffect: None. This folder is a from-scratch side draft, the same kind of artifact as `gemini/` and `glm/`. It does not supersede a DAG claim, a register row, or a frozen archive.

Review update for PR #1042. The [verification record](REVIEW.md) reports the pinned-toolchain replay. Three rational declarations in G24 and G25 depend on `Classical.choice` through Lean 4.33.0's `Rat` implementation. Those declarations fall outside the original dependency target below.

Write only under this `grok/` directory. Do not edit `gemini/`, `glm/`, `atlas/archive/**`, pin `e38945d`, checksum manifests, `dag/derivation_dag.json`, or the review deposits in `documentation/grok_passes/`. Do not add `prompt.md` or a `receipts/` directory anywhere under `0_jeremys_insanity/`.

## What a finished proposal is

Each proposal lives in `team_<n>_<name>/proposals/Gxx/` and has all of these files:

- `prose.md` — what the parties can check, and what the check does not support
- `math.md` — the statement, the hypotheses, and one countermodel where a stronger reading fails
- `Witness.lean` — core Lean 4 only, `set_option autoImplicit false`, no Mathlib, no `sorry`, no custom axiom, no `Classical.choice`. One namespace `GrokCosmos`.
- `example.py` — standard-library Python with assertions. A kill is a passing assertion that the forbidden reading fails.
- `opposition.md` — the other reader's attempt to break the packet
- `arbiter.md` — `KEEP` or `KILL`, one paragraph, after at most five beats: proposal, implementation, opposition, developer reply, close

A kill is a complete packet when the Lean and the Python exhibit the obstruction. Do not convert a kill into a positive theorem.

## Beats

1. The assigned reader writes `prose.md` and `math.md`.
2. The assigned developer writes `Witness.lean` and `example.py`, or writes a refusal header in both if the reader's statement is false.
3. The other reader writes `opposition.md`.
4. The developer may append a short `Reply` section to `example.py` only.
5. The arbiter writes `arbiter.md` and stops.

Do not run `lake`, `cargo`, or a repo-wide Lean build. Another team may be writing at the same time.

## Terms that stay in force

A result has force only on terms between the parties. Use Terms. Do not rename historical "admission" inside frozen rows. Keep formal distinction, structural obstruction, operational specification, and performed witnessing separate.

Kernel axioms are not Terms. `propext`, `Classical.choice`, and `Quot.sound` are not supplied by a prose sentence.

## Killed readings

Do not rebuild these, even as a "two better" improvement:

- A black-wall theorem inside a new primitive vocabulary file. Chapters 11 and 15 already separate horizontal agreement from a vertical target. A finite toy may show two reports agreeing while the decisions differ. It may not declare the wall.
- One sequence made from item cost 2, `g(m)`, `carrierCard`, demand, and homological degree.
- Identifying the live folder count 151 with the archive census 151.
- Identifying these 14/5 objects: Q2 correlators `(3/5,3/5,4/5,−4/5)`, constant-loss isotropic score, monograph §19.11 `(4/5,4/5,4/5,−2/5)`, the inequalities `14*14 < 8*25` and `14 > 10`, and the Wigner tuple `[3/5,4/5,4/5,−3/5]`.
- A ceiling `2 + ceil((c1−c0)/ε)` for the affine cover. The proved shape is `L ≤ N*(2*ε)` given `cellWidth ≤ 2*ε`, `L ≤ N*cellWidth`, and `N ≥ 0`. Under `c0+ε < c1−ε` the classifier decides the outer rays and abstains on the open gap.
- Treating `receipt_verification_independent_of_jurisdiction` as a hash invariance law. It is two constant-true verifiers with different jurisdiction and appeal bits.
- Discharge of GEN-WDP-O01..O05, OWE-4264, DER-9304, OWE-05, the fifteen partial seeds, Tsirelson attainment, Born uniqueness, an all-temperature Meron limit, institutional standing, or a CODA, Prime, DDC, or PFP execution mandate.
- Reactivating WDP-P001-017, PGM-023, the Čech half of PGM-024, or the pentagon and bisimulation clauses of PGM-027.

## Reading list

Read before writing:

- `documentation/grok_passes/grok_passes_0-4_results.md`
- `documentation/grok_passes/grok_passes_5_plus_results.md`
- `documentation/grok_passes/slice_1_tfq_0581_covering_bound.md`
- `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/README.md`
- The team `BRIEF.md`
- The opening of `gemini/jeremys_insanity.md` and `glm/jeremys_insanity.md` as neighboring drafts, not as text to copy

Archive and experiment trees are read-only evidence. Cite a path and a line span you actually opened. Do not claim to have read every file under `atlas/archive` or `experiments/0_u0_u1_genesis_results`.

## Phase 2

The theory note is not written in this pass. After all forty packets have an `arbiter.md`, eighteen seats may draft `grok/TOE.md` inside the bounds above. Two seats, called Woland and Jesus by the assignment, accept or refuse that note and the forty verdicts. They do not grant institutional standing.
