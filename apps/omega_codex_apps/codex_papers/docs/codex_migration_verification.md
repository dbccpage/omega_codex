# Codex paper migration verification

The [import inventory](../ANOMALON_IMPORT.tsv) enumerates 1,421 pinned files, including the two copies of the Anomalon license and notice. The staged import matched 1,402 original Git blobs and all recorded modes. The 55 recovered kit files and the frozen reference packages matched their source blobs.

The 19 changed source files cover the following:

- The imported agent `AGENTS.md` and `README.md` mark the upstream snapshot. The paper template rule, two paper skills, and three authoring references point to Codex paths and commands.
- The paper package `README.md` and `__main__.py` describe and expose the Codex commands. The controller and paper-edition package initializers defer imports of upstream-only code.
- The rules port, rule conversion, rules adapters, and result package initializer use Codex imports and validate native results. The preflight use case requests the five checks together and retains the upstream receipt format.
- The scaffold use case resolves the recovered kit and validates destinations before writing generated files.

## Local replay

`py -3.12 -E -B -m unittest -v ops.research_papers.tests.test_codex_authoring` with Python 3.12.10 and `OMEGA_SYMBOL_GAME_HOST` pointed at the existing Anomalon `omega_symbol_game.exe`.

- Six tests passed. They exercised scaffold, destination and slug refusal, idempotent align, unavailable and incompatible hosts, and real-engine preflight on a valid package and two damaged variants.
- Native binary SHA-256 `85f66a2c619c9acd869e629517b0c5043b4d934a97e6abe9f3e0d5f37db414ec`. The hash identifies the artifact used for replay. Its build revision is unverified.
- Verification covered the local paper envelope. Full rebuild, swarm review, republication, and submission were outside this replay.

The module entry point also passed subprocess checks for scaffold, second-run align, and real-engine preflight. The scaffold target included a non-ASCII character and spaces.
