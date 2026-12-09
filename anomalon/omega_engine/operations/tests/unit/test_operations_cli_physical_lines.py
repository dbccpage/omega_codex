"""Physical line pin for Python files directly in frontend/cli.

The 50-line presentation ceiling is not met by the current files.
The tuple counts those files, including the ones over 50 lines. Adding,
removing, or changing the length of a direct .py file fails the pin.
Lines are not deleted here to meet the ceiling.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

# (file name, physical lines) from Path.read_bytes().splitlines().
PINNED_CLI_PHYSICAL_LINES: tuple[tuple[str, int], ...] = (
    ("__init__.py", 29),
    ("autop_learning_cli.py", 68),
    ("claim_hygiene_cli.py", 43),
    ("claim_id_bijection_cli.py", 106),
    ("ddc_operad_cli.py", 117),
    ("harvest_cli.py", 185),
    ("local_ci_cli.py", 215),
    ("metabolism_cli.py", 275),
    ("pfp_ci_dashboard_cli.py", 294),
    ("python_dev_cli.py", 69),
    ("rc_receipt_cli.py", 107),
    ("research_swarm_cli.py", 112),
    ("woland_bout_cli.py", 12),
    ("woland_retinue_cli.py", 357),
)

_CLI = Path("anomalon/omega_engine/operations/frontend/cli")


def _git_roots(start: Path) -> tuple[Path, ...]:
    found: list[Path] = []
    for candidate in (start, *start.parents):
        marker = candidate / ".git"
        if marker.is_file() or marker.is_dir():
            found.append(candidate)
    if not found:
        raise AssertionError(f"no .git file or directory above {start}")
    return tuple(found)


def _cli_directory() -> Path:
    here = Path(__file__).resolve()
    for root in _git_roots(here):
        candidate = root / _CLI
        if candidate.is_dir():
            return candidate
    raise AssertionError(f"no {_CLI} under a .git root above {here}")


def test_operations_cli_physical_lines_match_measured_pin() -> None:
    """The 50-line presentation ceiling is not met by the current files."""
    directory = _cli_directory()
    # Direct children only. A recursive walk would count a different set.
    measured = tuple(
        (path.name, len(path.read_bytes().splitlines()))
        for path in sorted(directory.iterdir(), key=lambda item: item.name)
        if path.is_file() and path.suffix == ".py"
    )
    assert measured == PINNED_CLI_PHYSICAL_LINES
    assert any(count > 50 for _, count in measured)
