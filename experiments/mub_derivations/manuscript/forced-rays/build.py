"""Build the reading edition with pdfLaTeX and pypdf."""

import argparse
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import subprocess
import tempfile

from pypdf import PdfWriter


HERE = Path(__file__).resolve().parent
TITLE = "Which witness survives the projection?"
# Published source registered in ../../ATTRIBUTION_AND_LICENSES.md.
ISP_PAPER_SHA256 = "57bb73fb883701080af9beae9872bea6fed070ccf6ca69501d5713c4f51e0b5f"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--isp-paper", type=Path,
        default=HERE.parents[2] / "rsabreak" / "isp-hilbert-spaces" / "paper.pdf",
        help="Anthropic ISP paper.pdf from the pinned research snapshot",
    )
    isp_paper = parser.parse_args().isp_paper
    source = isp_paper.read_bytes()
    if sha256(source).hexdigest() != ISP_PAPER_SHA256:
        parser.error(f"ISP paper SHA-256 mismatch for {isp_paper} (expected {ISP_PAPER_SHA256})")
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
            edition.append(BytesIO(source),
                           outline_item="A counterexample to the invariant subspace problem")
            edition.add_metadata({
                "/Title": f"{TITLE} | Invariant subspaces and mutually unbiased bases",
                "/Author": "Omega Codex (addendum), Jeremy Carroll (MUB note), Claude (Anthropic, ISP paper)",
            })
            edition.write(HERE / "paper-with-mub.pdf")


if __name__ == "__main__":
    main()
