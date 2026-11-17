swarm3: five seats on one claim.
  1. P1 SOL proposer (direct proof)      } in parallel
  2. P2 ASTRA proposer (counterexample first) }
  3. your machine: rustc --test, and lean if on PATH (axioms must be propext, Quot.sound)
  4. F SOL falsifier, one per candidate, medium effort: reads, never rewrites
  5. X ASTRA integrator: the only writer, one candidate from the survivors
Round 2 repeats 3-5 on the integrated candidate. Fable or Opus referees locally; nothing here
changes a DAG status or merges anything. Launches: 5 in round 1, 2 per later round.

Run (PowerShell, from experiments\swarm3 on the laptop; runs\ and cache\ are created next to the script and are git-ignored):
  .\swarm3.ps1 -Problem .\problem_seed_false.md     # calibration first: must end COUNTEREXAMPLE
  .\swarm3.ps1 -Problem .\problem_place_cost.md
Options: -Sol -Astra -Effort high -FalsifierEffort medium -Rounds 2 -MaxLaunches 8 -Minutes 120

Taken from the make-it-better contract (rev 3):
- Claim, evidence and run kept apart: claim_v1.md is frozen; a narrowed claim must call itself v2.
- Evidence rule: ESTABLISHED needs Rust pass + Lean pass with axioms only propext and
  Quot.sound; Rust alone gives "checked only on the stated scope"; REFUTED needs a counterexample
  the Rust test replays, otherwise PROOF_GAP.
- Budget: launches charged before dispatch, one deadline; stop reasons ROUND_LIMIT, STALLED
  (candidate digest repeats), BUDGET_EXHAUSTED, INFRASTRUCTURE_ERROR.
- Digests: claim, system prompt, each candidate, each Rust and Lean file (run.json).
- A seeded false claim (scenario 3, n^2+n+41) to show the controller can say no.
Not taken (yet): recomposition proof, worktrees, picker, lunchtime report, learning.

Caching: system.md is a fixed prefix with prompt_cache_key (cached-rate input tokens; run.json
counts them). Identical requests are served from .\cache with no call. Edit system.md rarely.
