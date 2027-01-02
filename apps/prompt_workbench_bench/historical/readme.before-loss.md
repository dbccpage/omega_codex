# Procurement prompt comparison

This is one synthetic procurement experiment, not an antibody or broad Omega
evaluation. The [frozen protocol](PROTOCOL.md) specifies the primary endpoint.
See [the completed report](RESULTS.md) before interpreting its strict score.

`gen_tasks.py` owns seed generation and truth. The Rust `ab_workbench` binary uses
the actual Workbench preparation/check functions and production catalogue miner.
`run_arms.py` uses the existing PFP accounted OpenRouter gateway. `score.py` owns
the independent field/constraint oracle. `sensitivity.py` is explicitly post-hoc.

The first run is retained in `runs/first/` (gitignored): tasks, prompts, complete
Workbench stores, source snapshot, frozen manifest, 360 replies, raw provider
wires, six accounting databases, prices, scores and primary/diagnostic summaries.
No key is written into these artifacts. Protect the original root `.env`.

Commands from this directory, using the existing PFP virtual environment:

```powershell
$benchPython = 'C:\Users\a343o\source\repos\proposal_fidelity_protocol_pfp\.venv\Scripts\python.exe'
$benchBinary = '../../omega_engine/crates_rs/target/ab_workbench/debug/ab_workbench.exe'
& $benchPython -m unittest discover -s . -p 'test_*.py'
& $benchPython score.py runs/first
& $benchPython sensitivity.py runs/first
```

Build with `cargo build --offline -p omega_prompt_workbench --bin ab_workbench
--target-dir target/ab_workbench` from `omega_engine/crates_rs`. To prepare a new
experiment, use a new directory with `prepare.py <directory> --binary ...`.
Then `run_arms.py <directory> --binary ... --env-file ../../.env` dispatches paid
requests. Read its frozen protocol and current prices before doing so.

After collection, explicit UTF-8 file reading replaced Windows locale-dependent
reads. It produces exactly the same primary result as the original frozen scorer
run with Python's `-X utf8` switch. The original executed Python sources and
protocol are preserved in `runs/first/implementation-used/`; the first manifest
still binds those original versions. To resume or replay that frozen version use
`-X utf8` and the archived entry point, not newer source files. A newer script
correctly refuses the old manifest's code hash. The diagnostic was added only
after primary scoring and is not preregistered.
