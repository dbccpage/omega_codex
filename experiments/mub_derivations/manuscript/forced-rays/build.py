"""Build the reading edition with pdfLaTeX and pypdf."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from pypdf import PdfWriter


HERE = Path(__file__).resolve().parent
TITLE = "Which witness survives the projection?"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--isp-paper", type=Path,
        default=HERE.parents[2] / "isp-hilbert-spaces" / "paper.pdf",
        help="Anthropic ISP paper.pdf from the pinned research snapshot",
    )
    isp_paper = parser.parse_args().isp_paper
    with tempfile.TemporaryDirectory() as tmp:
        # Use the same timestamp for the editorial pages on each build.
        env = {**os.environ, "SOURCE_DATE_EPOCH": "946684800", "FORCE_SOURCE_DATE": "1"}
        command = [
            "pdflatex", "-no-shell-escape", "-interaction=batchmode",
            "-halt-on-error", f"-output-directory={tmp}", "witnesses.tex",
        ]
        for _ in range(2):
            subprocess.run(command, check=True, cwd=HERE, env=env)

        with PdfWriter() as edition:
            edition.append(Path(tmp) / "witnesses.pdf", outline_item=TITLE)
            edition.append(HERE / "mub-forced-cap-two-page-proof.pdf",
                           outline_item="Forced rays at the six-dimensional Fourier pair", import_outline=False)
            edition.append(isp_paper,
                           outline_item="A counterexample to the invariant subspace problem")
            edition.add_metadata({
                "/Title": f"{TITLE} | Invariant subspaces and mutually unbiased bases",
                "/Author": "Omega Codex (addendum), Jeremy Carroll (MUB note), Claude (Anthropic, ISP paper)",
            })
            edition.write(HERE / "paper-with-mub.pdf")


if __name__ == "__main__":
    main()
