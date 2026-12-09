"""Scaffolding and alignment engine for research paper packages.

AuthorityEffect: None.
"""

from __future__ import annotations

import datetime
import re
import shutil
from pathlib import Path
from typing import Dict, List, Optional

TEMPLATE_ROOT = (
    Path(__file__).resolve().parents[3]
    / "omega_engine_atlas"
    / "_kits"
    / "paper_template"
)


def scaffold_paper_package(
    dest_dir: Path,
    slug: str,
    title: str,
    layer: str = "FOC",
    subtitle: Optional[str] = None,
    publication_date: Optional[str] = None,
) -> List[str]:
    """Scaffold a brand new research paper package from the canonical template."""
    dest_dir = dest_dir.resolve()
    if dest_dir.exists() and any(dest_dir.iterdir()):
        raise ValueError(f"Destination directory already exists and is non-empty: {dest_dir}")

    dest_dir.mkdir(parents=True, exist_ok=True)
    date_str = publication_date or datetime.date.today().isoformat()
    sub = subtitle or f"Finite Obstruction Calculus and Operational Retraction under CODA-{layer}"

    replacements: Dict[str, str] = {
        "{{PAPER_SLUG}}": slug,
        "{{PAPER_TITLE}}": title,
        "{{LAYER}}": layer.upper(),
        "{{PAPER_SUBTITLE}}": sub,
        "{{PUBLICATION_DATE}}": date_str,
        "{{PAPER_ABSTRACT}}": (
            f"This monograph formalizes operational retraction and finite obstruction bounds for {title} (CODA-{layer}). "
            "We construct exact rational certificates and evaluate boundary morphisms without ungrounded authority claims."
        ),
        "{{PAPER_IMPACT}}": (
            "Provides reproducible exact obstruction certificates separating local linear repairs from global authority."
        ),
        "{{PAPER_DESCRIPTION_HTML}}": (
            f"Preprint and mechanized formal proofs for {title} (CODA-{layer}), authored by Jeremy H. Carroll."
        ),
    }

    created_files: List[str] = []

    for src_path in TEMPLATE_ROOT.rglob("*"):
        if src_path.is_dir():
            continue
        rel = src_path.relative_to(TEMPLATE_ROOT)
        rel_str = rel.as_posix()

        # Target naming transforms
        if rel_str == "_template_monograph.md":
            target_rel = f"{slug}_monograph.md"
        elif rel_str == "_template_change_log.md":
            target_rel = f"{slug}_change_log.md"
        elif rel_str == "_template_claim_ledger.md":
            target_rel = f"{slug}_claim_ledger.md"
        elif rel_str == "code/_template_core.py":
            target_rel = f"code/{slug}_core.py"
        elif rel_str == "code/tests/test_template.py":
            target_rel = f"code/tests/test_{slug}.py"
        elif rel_str == "jupyter_notebooks/000_template_walkthrough.ipynb":
            target_rel = f"jupyter_notebooks/000_{slug}_walkthrough.ipynb"
        else:
            target_rel = rel_str

        target_path = dest_dir / target_rel
        target_path.parent.mkdir(parents=True, exist_ok=True)

        try:
            content = src_path.read_text(encoding="utf-8")
            for placeholder, value in replacements.items():
                content = content.replace(placeholder, value)
            target_path.write_text(content, encoding="utf-8", newline="\n")
        except UnicodeDecodeError:
            shutil.copy2(src_path, target_path)

        created_files.append(target_rel)

    return sorted(created_files)


def align_paper_package(paper_dir: Path) -> List[str]:
    """Add missing canonical assets without replacing package-specific code."""
    paper_dir = paper_dir.resolve()
    if not paper_dir.is_dir():
        raise FileNotFoundError(f"Paper directory not found: {paper_dir}")

    synced: List[str] = []
    canonical_assets = [
        "code/deposit_paths.py",
        "code/generate_figures.py",
        "scripts/regen_sha256sums.py",
        "scripts/build_deposit_zip.py",
        "tools/rebuild_release.py",
        "tools/replay_lean_axiom_census.py",
        "verify_deposit.py",
        "LICENSE",
        "LICENSE-CODE",
    ]

    for asset in canonical_assets:
        src = TEMPLATE_ROOT / asset
        dst = paper_dir / asset
        if src.is_file():
            dst.parent.mkdir(parents=True, exist_ok=True)
            if not dst.exists():
                shutil.copy2(src, dst)
                synced.append(f"Added {asset}")

    # Discover paper title for template-templated docs
    title = paper_dir.name
    try:
        from ..paper_review.cli import resolve_paper_paths
        _, m = resolve_paper_paths(str(paper_dir))
        candidates = [m]
    except Exception:
        candidates = [paper_dir / "paper.md", *paper_dir.glob("*.md")]

    for m in candidates:
        if m.is_file():
            text = m.read_text(encoding="utf-8", errors="replace")
            m_title = re.search(r'(?m)^title:\s*["\']?([^"\'\n]+)["\']?', text)
            if m_title:
                title = m_title.group(1).strip()
                break
            for line in text.splitlines():
                if line.startswith("# "):
                    title = line[2:].strip()
                    break
            if title != paper_dir.name:
                break

    doc_assets = [
        "zenodo_metadata.json",
        "docs/descriptions.md",
        "docs/references.md",
    ]
    for asset in doc_assets:
        dst = paper_dir / asset
        if not dst.exists():
            src = TEMPLATE_ROOT / asset
            if src.is_file():
                dst.parent.mkdir(parents=True, exist_ok=True)
                content = src.read_text(encoding="utf-8", errors="replace")
                content = content.replace("{{PAPER_TITLE}}", title)
                content = content.replace("{{LAYER}}", "FOC")
                content = content.replace("{{PAPER_DESCRIPTION_HTML}}", f"Preprint and mechanized formal proofs for {title}.")
                dst.write_text(content, encoding="utf-8", newline="\n")
                synced.append(f"Added {asset}")

    return synced
