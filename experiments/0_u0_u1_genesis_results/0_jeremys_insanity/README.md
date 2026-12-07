# Jeremy's Insanity

AuthorityEffect: None.

The consolidated record in this folder is `cosmos/`: the monograph, its TeX and PDF, the Lean files, and the Python checks.

| File | Role |
| --- | --- |
| [cosmos/cosmos.md](cosmos/cosmos.md) | Monograph: ballot D1–D16, §6, the eight prompt distinctions, the ANA-000 / S(n) / MSS-N reading set, the authorization toy, the finite-fuel interface, the glyph-capacity counts, the school door, and the compression ledger |
| [cosmos/cosmos.lean](cosmos/cosmos.lean) | Init-only ground file, elaborated on `leanprover/lean4:v4.33.0`. This compression did not edit it |
| [cosmos/cosmos.tex](cosmos/cosmos.tex) | LaTeX rendering of that monograph |
| [cosmos/cosmos.pdf](cosmos/cosmos.pdf) | PDF compiled from `cosmos.tex` |
| [cosmos/AuthorizationCore.lean](cosmos/AuthorizationCore.lean), [OpenTerms.lean](cosmos/OpenTerms.lean), [QuotientReport.lean](cosmos/QuotientReport.lean), [ReportMinimum.lean](cosmos/ReportMinimum.lean), [GlyphCapacity.lean](cosmos/GlyphCapacity.lean), [GenesisExamples.lean](cosmos/GenesisExamples.lean), [OmegaCodexSheet.lean](cosmos/OmegaCodexSheet.lean) | Lean files for the authorization toy, the finite-fuel interface, the quotient decoder, the 5-cycle width, the glyph-capacity counts, the audio-sheet models, and the OmegaCodex excerpt |
| [cosmos/cosmos_checks.py](cosmos/cosmos_checks.py) | Recomputes the toy split, the sample demand count, the class integers, the fuel tuple, the Euler sums, the two-swap costs, and the OmegaCodex integers |

`cosmos/genesis_math/` holds the condensed sheet [cosmos/genesis_math/GENESIS_MATH.md](cosmos/genesis_math/GENESIS_MATH.md), [cosmos/genesis_math/GenesisExamples.lean](cosmos/genesis_math/GenesisExamples.lean), the Lean 4.33.0 pin, and [cosmos/genesis_math/verification.json](cosmos/genesis_math/verification.json). The four verbatim transcripts and their index are in [../_archive/audio_transcripts/](../_archive/audio_transcripts/). [0_woland_retinue_solver.md](0_woland_retinue_solver.md) stays in this folder. The ASI prompt and answers stay in this folder: [ASI/README.md](ASI/README.md), [ASI/asi_prompt.md](ASI/asi_prompt.md), [ASI/deepseek.md](ASI/deepseek.md), [ASI/astra6_2_max.md](ASI/astra6_2_max.md), [ASI/OpenTerms.lean](ASI/OpenTerms.lean), [ASI/fugu.md](ASI/fugu.md), [ASI/fugu_asi_limits.md](ASI/fugu_asi_limits.md), and [ASI/nemotron.md](ASI/nemotron.md). The copy elaborated with the monograph is [cosmos/OpenTerms.lean](cosmos/OpenTerms.lean). The audio-sheet copy elaborated with the monograph is [cosmos/GenesisExamples.lean](cosmos/GenesisExamples.lean). The OmegaCodex excerpt is [cosmos/OmegaCodexSheet.lean](cosmos/OmegaCodexSheet.lean). The four source modules stay at `fm/lean/Math/OmegaCodex/`.

Questions from `01_mark-and-reader` through `08_frozen-genesis` are copied into the monograph. Those folders stay in the parent collection. Their `prompt.md` bytes are not rewritten here. `01_mark-and-reader` has no `prompt.md`.

No `prompt.md` or `receipts/` directory sits at this root, so `experiments/0_u0_u1_genesis_results/verify.py` keeps the collection inventory clean.

The `S(n)` arithmetic Lean formalization (formerly under `experiments/anomalon_cosmos/sn_arithmetic/`) now lives in [`atlas/papers/000_anomalon_cosmos/ANA-001-SN/lean4/SnArithmetic.lean`](../../../atlas/papers/000_anomalon_cosmos/ANA-001-SN/lean4/SnArithmetic.lean) alongside [`ANA-001-SN/paper.md`](../../../atlas/papers/000_anomalon_cosmos/ANA-001-SN/paper.md). This folder does not assign ANA-001 and does not choose a global MSS-N index. `S(n)` is not defined in `cosmos.lean`.

The source trees `glm/`, `genesis_original/`, `gemini/`, and `combined/` are removed. What was kept, merged, ported from Python into Lean, or deleted is recorded in [cosmos/cosmos.md](cosmos/cosmos.md).
