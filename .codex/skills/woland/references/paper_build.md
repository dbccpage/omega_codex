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
each step and the SHA-256 of every root file it wrote. The source package keeps
its bytes, including historical manifests. The ZIP takes the name of the build
directory. The exit code is nonzero unless every step passed.

## Needs

- `pandoc`, `xelatex` and Poppler's `pdftotext` on PATH, and the packages in
  `omega_engine_applications/omega_codex_apps/codex_papers/requirements.txt`.
- The paper's pinned Lean toolchain, with `lake` on PATH, when it has a Lake file.
- One root manuscript with its TeX, or the kit's canonical spine. For a new
  paper use `edition scaffold`, then run its `scripts/paper_spine.py init` once.

The build executes the paper's own scripts, so use it on trusted packages only.

## Observed on 2026-12-30

| Package | Result |
| --- | --- |
| Fresh scaffold from the kit | Every step passed: figures, Lean census, TeX and PDF, manifests, ZIP, deposit verification |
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
