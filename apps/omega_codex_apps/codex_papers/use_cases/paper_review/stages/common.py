"""Common execution and resolution utilities for paper review stages.

AuthorityEffect: None.
"""

from __future__ import annotations

import os
import pathlib
import re
import subprocess
import sys
from typing import Dict, List, Optional, Tuple


def _configure_console_utf8() -> None:
    """Configure CLI-owned console output without mutating streams on import."""
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is not None:
            try:
                reconfigure(encoding="utf-8")
            except (OSError, ValueError):
                pass


def _get_python_runner() -> List[str]:
    """Resolve Python interpreter honoring the Windows Python 3.12 pinning directive."""
    if sys.platform == "win32" and sys.version_info >= (3, 14):
        try:
            res = subprocess.run(["py", "-3.12", "--version"], capture_output=True, text=True)
            if res.returncode == 0:
                return ["py", "-3.12"]
        except Exception:
            pass
    return [sys.executable]


def _run_cmd(
    cmd: List[str],
    cwd: Optional[pathlib.Path] = None,
    timeout: int = 120,
) -> Tuple[int, str, str]:
    try:
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=timeout,
            encoding="utf-8",
            errors="replace",
        )
        return proc.returncode, proc.stdout, proc.stderr
    except subprocess.TimeoutExpired:
        return -1, "", f"Command timed out after {timeout}s: {' '.join(cmd)}"
    except Exception as exc:
        return -1, "", str(exc)


def resolve_paper_paths(paper_path_input: str) -> Tuple[pathlib.Path, pathlib.Path]:
    """Resolve directory and main monograph path from paper_path input."""
    p = pathlib.Path(paper_path_input).absolute()
    if p.is_file():
        paper_dir = p.parent
        monograph = p
    elif p.is_dir():
        paper_dir = p
        # Look for markdown monographs
        md_files = sorted(
            f
            for f in paper_dir.glob("*.md")
            if not f.name.lower().endswith(
                (
                    "_change_log.md",
                    "_claim_ledger.md",
                    "_math_spine.md",
                    "readme.md",
                    "_supplement.md",
                    "supplement.md",
                    "review_scope.md",
                    "_master_plan.md",
                    "master_plan.md",
                )
            )
        )
        if len(md_files) > 1:
            # Check if candidates are byte-identical aliases
            unique_contents = {f.read_bytes(): f for f in md_files}
            if len(unique_contents) == 1:
                md_files = [min(md_files, key=lambda f: len(f.name))]
            else:
                raise ValueError(
                    "Ambiguous monograph; pass its exact Markdown path: "
                    + ", ".join(f.name for f in md_files)
                )
        if md_files:
            monograph = md_files[0]
        else:
            monograph = paper_dir / f"{paper_dir.name}.md"
    else:
        raise FileNotFoundError(f"Paper path does not exist: {p}")
    return paper_dir, monograph


def extract_paper_metadata(monograph: pathlib.Path) -> Dict[str, str]:
    meta: Dict[str, str] = {}
    if not monograph.exists():
        return meta
    text = monograph.read_text(encoding="utf-8", errors="replace")
    m_id = re.search(r'paper_id:\s*["\']?([^"\'\n]+)["\']?', text)
    if m_id:
        meta["paper_id"] = m_id.group(1).strip()
    m_ver = re.search(r'version:\s*["\']?([^"\'\n]+)["\']?', text)
    if m_ver:
        meta["version"] = m_ver.group(1).strip()
    return meta


def find_repo_root(start_path: pathlib.Path) -> pathlib.Path:
    cur = start_path.resolve()
    while cur.parent != cur:
        if (cur / ".git").exists() or (cur / "Cargo.toml").exists():
            return cur
        cur = cur.parent
    return start_path.resolve()
