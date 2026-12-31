# ANA-303 QUIP

**AuthorityEffect:** None.

The paper is [paper.md](paper.md). Lean, from `lean4/`:

    lake exe cache get && lake build

Rust, from `src/omega_engine_v0` and then `src/omega_engine_v0_runtime`:

    cargo test

Pilot (paid). The key `OPENROUTER_API_KEY` is read from the environment or from `.env` at the repository root:

    python code/select_items.py clamber_benchmark.jsonl items.tsv
    omega-v0 quip-pilot --items items.tsv --out results.jsonl --model openrouter:or-deepseek-v4.1 --allow-paid
    python code/analyse_pilot.py results.jsonl --items items.tsv

`results.jsonl` must be a new file. The scorer refuses two rows for one item.

The spending cap is $0.25 per process. A call is refused when its worst-case cost does not fit under what is left. Divide `--max-microusd` when using `--shard`. `--reasoning-off` is `judge` by default (also `none` or `all`); rows made with different settings are not scored together. Results hold the sampled readings, so keep them out of the repository while CLAMBER's licence is unknown.

Code-construction prompts (paid; Section 9.1). Prompts and answers are kept outside the repository:

    python code/ladder_run.py gen PROMPTS OUT --cap-usd 5
    python code/ladder_run.py choices PROMPTS OUT
    python code/ladder_run.py check OUT CRATE
    python code/ladder_run.py test OUT CRATE --tests code/ladder_known.rs
    pytest code/test_ladder.py

`check` and `test` need Linux with `bwrap` (bubblewrap). `CRATE` holds a `Cargo.toml` and `Cargo.lock` for a package `l` with `nalgebra = "0.33"`.

Exact worldline sign checks (Section 9.2, standard library only):

    python code/worldline_check.py

The archived 28 and 364 dimensional state, rebuilt and tested (needs numpy, no paid calls):

    python code/letter_pair_state.py ../.. clamber_benchmark.jsonl
