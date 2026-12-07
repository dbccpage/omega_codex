# Jeremy's Insanity

AuthorityEffect: None.

The consolidated record in this folder is the quartet under `cosmos/`.

| File | Role |
| --- | --- |
| [cosmos/cosmos.md](cosmos/cosmos.md) | Monograph: ballot D1–D16, §6, the eight prompt distinctions, and the compression ledger |
| [cosmos/cosmos.lean](cosmos/cosmos.lean) | Init-only Lean 4 file, elaborated on `leanprover/lean4:v4.33.0` |
| [cosmos/cosmos.tex](cosmos/cosmos.tex) | LaTeX rendering of that monograph |
| [cosmos/cosmos.pdf](cosmos/cosmos.pdf) | PDF compiled from `cosmos.tex` |

`ASI/`, `audio/`, and [0_woland_retinue_solver.md](0_woland_retinue_solver.md) are unchanged by this consolidation. The ASI prompt and answers remain [ASI/README.md](ASI/README.md), [ASI/asi_prompt.md](ASI/asi_prompt.md), [ASI/deepseek.md](ASI/deepseek.md), [ASI/astra6_2_max.md](ASI/astra6_2_max.md), [ASI/OpenTerms.lean](ASI/OpenTerms.lean), [ASI/fugu.md](ASI/fugu.md), [ASI/fugu_asi_limits.md](ASI/fugu_asi_limits.md), and [ASI/nemotron.md](ASI/nemotron.md). The audio index is [audio/README.md](audio/README.md).

Questions from `01_mark-and-reader` through `08_frozen-genesis` are copied into the monograph. Those folders stay in the parent collection. Their `prompt.md` bytes are not rewritten here. `01_mark-and-reader` has no `prompt.md`.

No `prompt.md` or `receipts/` directory sits at this root, so `experiments/0_u0_u1_genesis_results/verify.py` keeps the collection inventory clean.

The `S(n)` arithmetic Lean formalization (formerly under `experiments/anomalon_cosmos/sn_arithmetic/`) now lives in [`atlas/papers/000_anomalon_cosmos/ANA-001-SN/lean4/SnArithmetic.lean`](../../../atlas/papers/000_anomalon_cosmos/ANA-001-SN/lean4/SnArithmetic.lean) alongside [`ANA-001-SN/paper.md`](../../../atlas/papers/000_anomalon_cosmos/ANA-001-SN/paper.md). This folder does not assign ANA-001 and does not choose a global MSS-N index. `S(n)` is not defined in `cosmos.lean`.

The source trees `glm/`, `genesis_original/`, `gemini/`, and `combined/` are removed. What was kept, merged, ported from Python into Lean, or deleted is recorded in [cosmos/cosmos.md](cosmos/cosmos.md).
