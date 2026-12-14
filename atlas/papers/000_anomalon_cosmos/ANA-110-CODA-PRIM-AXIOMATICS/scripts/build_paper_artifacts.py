"""Build the paper's .tex and .pdf from canonical Markdown."""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

PACKAGE_ROOT = Path(__file__).resolve().parents[1]
PAPER_MD = PACKAGE_ROOT / "primitive_axiomatics.md"
PREAMBLE = PACKAGE_ROOT / "scripts" / "obstruction-preamble.tex"
TEX_OUT = PACKAGE_ROOT / "primitive_axiomatics.tex"
PDF_OUT = PACKAGE_ROOT / "primitive_axiomatics.pdf"

TITLE = "Primitive Axiomatics of Finite Obstruction Calculus"
SUBTITLE = ("Evaluation Preorders, Quotient Residuals, Closure Charge, "
            "and Observer-Selected Geometry (Version v2.10.0)")
AUTHOR = "Jeremy H. Carroll"
DATE = "2026-09-21"
SOURCE_EPOCH = 1789958400


def need(tool: str) -> str:
    path = shutil.which(tool)
    if not path:
        raise SystemExit(f"BLOCKED: {tool} not found on PATH")
    return path


def front_matter(text: str) -> tuple[str, str]:
    lines = text.splitlines()
    # Find the second '---' line which ends the pre-abstract metadata block
    dash_indices = [i for i, ln in enumerate(lines) if ln.strip() == "---"]
    if len(dash_indices) >= 2:
        end = dash_indices[1]
    elif len(dash_indices) == 1:
        end = dash_indices[0]
    else:
        end = 0
    return "\n".join(lines[:end]), "\n".join(lines[end + 1:])


def build_tex(destination: Path) -> Path:
    pandoc = need("pandoc")
    raw = PAPER_MD.read_text(encoding="utf-8")
    _head, body = front_matter(raw)

    date = DATE
    match = re.search(r"\*{1,2}Date:\*{1,2}\s*(\S+)", raw, re.M)
    if match:
        date = match.group(1)

    meta = (
        "---\n"
        f"title: '{TITLE}'\n"
        f"subtitle: '{SUBTITLE}'\n"
        f"author: '{AUTHOR}'\n"
        f"date: '{date}'\n"
        "documentclass: article\n"
        "fontsize: 11pt\n"
        "colorlinks: true\n"
        "toc: true\n"
        "toc-depth: 2\n"
        "---\n\n"
    )
    with tempfile.TemporaryDirectory() as raw_tmp:
        tmp = Path(raw_tmp)
        source = tmp / "paper.md"
        source.write_bytes((meta + body).encode("utf-8"))
        cmd = [
            pandoc, str(source),
            "--from", "markdown+tex_math_dollars+pipe_tables+raw_tex"
                      "+backtick_code_blocks+fenced_code_attributes",
            "--to", "latex",
            "--standalone",
            "--pdf-engine", "xelatex",
            "--include-in-header", str(PREAMBLE),
            "--highlight-style", "kate",
            "--wrap", "preserve",
            "-V", "linkcolor=RoyalBlue",
            "-o", str(destination),
        ]
        run = subprocess.run(cmd, capture_output=True, timeout=1800)
        err = run.stderr.decode("utf-8", errors="replace")
        if run.returncode != 0:
            raise SystemExit("pandoc failed:\n"
                             + run.stdout.decode("utf-8", errors="replace")
                             + err)
        for line in err.strip().splitlines()[:10]:
            if line.strip():
                print(f"    pandoc: {line}")

    destination.write_bytes(
        destination.read_bytes().replace(b"\r\n", b"\n").replace(b"\r", b"\n")
    )
    return destination


def build_pdf(tex: Path, destination: Path) -> Path:
    xelatex = need("xelatex")
    env = dict(os.environ)
    env["SOURCE_DATE_EPOCH"] = str(SOURCE_EPOCH)
    env["FORCE_SOURCE_DATE"] = "1"
    with tempfile.TemporaryDirectory() as raw_tmp:
        tmp = Path(raw_tmp)
        work = tmp / tex.name
        shutil.copyfile(tex, work)
        for index in (1, 2):
            run = subprocess.run(
                [xelatex, "-interaction=nonstopmode", "-halt-on-error",
                 "-file-line-error", work.name],
                cwd=tmp, capture_output=True, timeout=1800, env=env)
            if run.returncode != 0:
                log = (tmp / (work.stem + ".log"))
                tail = ""
                if log.exists():
                    tail = "\n".join(log.read_text(encoding="utf-8", errors="replace").splitlines()[-40:])
                raise SystemExit(f"xelatex pass {index} failed:\n{tail}")
        shutil.copyfile(tmp / (tex.stem + ".pdf"), destination)
    return destination


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tex-only", action="store_true")
    args = parser.parse_args()

    print(f"Building .tex: {TEX_OUT}")
    build_tex(TEX_OUT)
    if args.tex_only:
        return

    print(f"Building .pdf: {PDF_OUT}")
    build_pdf(TEX_OUT, PDF_OUT)
    print("Build complete.")


if __name__ == "__main__":
    main()
