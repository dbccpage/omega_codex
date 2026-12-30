# Paper build switch (`/woland paper`)

**AuthorityEffect:** `None`.

`/woland paper <paper directory>` builds a research paper package down to its
TeX, PDF, plain text, checksum manifests and deterministic ZIP. The host runs
one command from the repository root with Python 3.12:

```sh
python -m omega_engine_applications.omega_codex_apps.codex_papers edition build-copy \
  --paper-path "<paper directory>" --build-dir "<new directory outside it>"
```

The command copies the package, rebuilds the copy and prints a JSON receipt with
each step and the SHA-256 of every root file it wrote. Files rebuilt to the same
bytes are listed too, and `built_files_identical_to_source` names them. The exit
code is nonzero unless every step passed. A build that stops partway still
prints its receipt, with `success` false.

The source package keeps its bytes, including historical manifests:

- An earlier release ZIP, `<source directory>_<date>.zip`, is left out of the copy
  and named in `release_zips_left_out`. The new ZIP takes the name of the build
  directory.
- Links that stay inside the package are copied as links. A link that leads out of
  the copy, back into the source or anywhere else, is refused before the build
  starts, and the message names it. No receipt is printed for a refused input.

## Needs

- `pandoc`, `xelatex` and Poppler's `pdftotext` on PATH, and the packages in
  `omega_engine_applications/omega_codex_apps/codex_papers/requirements.txt`.
- The paper's pinned Lean toolchain, with `lake` on PATH, when it has a Lake file.
- One root manuscript with its TeX, or the kit's canonical spine. For a new
  paper use `edition scaffold`, then run its `scripts/paper_spine.py init` once.
- One of `tools/rebuild_release.py` or `scripts/regen_sha256sums.py` in the package.

No native program is needed, with a TeX file or with the spine. If TeX drops a
character, the build fails and quotes the log line. With `OMEGA_SYMBOL_GAME_HOST`
set, the message also gives counts and a suggested preamble mapping.

The build executes the paper's own scripts, so use it on trusted packages only.

## Observed on 2026-12-30

| Package | Result |
| --- | --- |
| Fresh scaffold from the kit | Every step passed: figures, Lean census, TeX and PDF, manifests, ZIP, deposit verification |
| That built package again, same directory name | Every step passed. All six built files had the same bytes and are listed |
| That built package again, another directory name | Every step passed. The earlier ZIP was left out and a new one was written |
| Small package with only Markdown, TeX and the release tool | TeX, PDF, manifests and ZIP passed without the native program |
| ANA-011/001 and ANA-011/003 | Stopped. The vendored Lean dependency archive `lean4/vendor/dependencies.tar.gz` and the TeX source are not in the tree |
| ANA-021/110 | Stopped. Two root Markdown files count as manuscripts, and there is no TeX source |
| ANA-021/060 | Not finished within the time limit. Lake tried to reach a package registry that the machine could not open |

So the switch builds packages that follow the kit. The existing atlas papers need
those gaps closed first. Do not report a paper as built unless the receipt says so.

## What the switch does not run

- `python -m omega_engine_woland.entrypoints.cli` does not start in this
  repository, because `omega_engine_governance` is missing from it. The host
  therefore supplies the Retinue's review of the text directly.
- `edition swarm-review` needs a separate Anomalon runtime checkout.
- `preflight`, `edition verify` and `edition republication-gate` need the native
  `omega_symbol_game` program named by `OMEGA_SYMBOL_GAME_HOST`.
- Nothing is uploaded. Publication stays with the author.

`omega_engine_research_papers/` and `_kits/` at the repository root are the
restored originals of this builder and its templates. They are kept for
reference. The command above uses the maintained copies in `codex_papers`.
