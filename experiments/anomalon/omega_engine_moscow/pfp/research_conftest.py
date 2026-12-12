"""Make the ops packages importable from the rest of this tree.

EIS and the operad tests import ``operating_system``, ``operations``, and
``governance`` as top-level packages. Those packages live in ``ops/``.
"""
from __future__ import annotations

import importlib.machinery
import sys
from pathlib import Path

_HERE = Path(__file__).resolve().parent
_OPS = _HERE / "ops"
if _OPS.is_dir():
    ops_path = str(_OPS)
    if ops_path not in sys.path:
        sys.path.insert(0, ops_path)

def _paper_root() -> Path | None:
    for parent in _HERE.parents:
        candidate = parent / "atlas" / "papers" / "008_proposal_fidelity_protocol"
        if candidate.is_dir():
            return candidate
    return None


_PAPER = _paper_root()
_CODE_DIRS = []
if _PAPER is not None:
    _CODE_DIRS.extend(
        [
            _PAPER / "pfp" / "001_pfp_discrete_cochain_retraction_and_toy_involutions" / "code",
            _PAPER / "pfp" / "002_pfp_signed_presentations_and_search_frontier" / "code",
            _PAPER / "pfp" / "003_pfp_host_admitted_failure_detectors" / "code",
            _PAPER / "pfp" / "004_pfp_native_verification_and_evidence_custody" / "code",
            _PAPER / "pfp" / "005_pfp_practitioners_field_manual" / "code",
            _PAPER / "non_pfp" / "001_l1_native_cohomology" / "code",
            _PAPER / "non_pfp" / "003_degree_wise_dsl" / "code",
        ]
    )
_CODE_DIRS.append(_HERE / "workflows" / "tasks" / "certified_challenges")
# frontier_search and sign_graph live one directory under the paper-002 code root.
if _PAPER is not None:
    _CODE_DIRS.append(
        _PAPER
        / "pfp"
        / "002_pfp_signed_presentations_and_search_frontier"
        / "code"
        / "genesis_alpha"
    )
for _directory in _CODE_DIRS:
    if _directory.is_dir():
        _entry = str(_directory)
        if _entry not in sys.path:
            sys.path.append(_entry)

# `import pfp` is the live package. Append, so this tree does not shadow stdlib.
_PFP_ROOT = str(_HERE)
if _PFP_ROOT not in sys.path:
    sys.path.append(_PFP_ROOT)


def _pilot_search_paths() -> list[str]:
    """Directories that hold the pilots previously imported as ``omega_engine_adversary.tests.pilots``."""
    workflows = _HERE / "workflows"
    found: list[Path] = []
    if workflows.is_dir():
        found.extend(path for path in workflows.rglob("pilots") if path.is_dir())
    # certified_challenges copies ship __init__.py without the matrix runners, and a
    # regular package there would hide the wf11 pilots that still have those modules.
    for extra in (workflows / "library" / "pilot_estate",):
        if extra.is_dir():
            found.append(extra)
    # Pilot trees win over the later certified-challenge copies of the same names.
    found.sort(key=lambda path: (path.name != "pilots", str(path)))
    return [str(path) for path in found]


class _NamespaceLoader:
    def __init__(self, paths: list[str]) -> None:
        self.paths = paths

    def create_module(self, spec):  # noqa: ANN001
        return None

    def exec_module(self, module) -> None:  # noqa: ANN001
        module.__path__ = list(self.paths)


class _LegacyPackageFinder:
    """Resolve renamed packages onto modules that already exist.

    ``omega_engine_pfp`` is the live ``pfp`` tree. ``omega_engine_adversary.domain``
    is ``ops/adversary``. Pilot imports resolve through the workflow trees.
    A name with no on-disk target is left missing.
    """

    def __init__(self) -> None:
        self._pilots: list[str] | None = None

    def _paths(self) -> list[str]:
        if self._pilots is None:
            self._pilots = _pilot_search_paths()
        return self._pilots

    def find_spec(self, fullname, path, target=None):  # noqa: ANN001
        if fullname == "omega_engine_pfp":
            return self._namespace(fullname, [str(_HERE / "pfp")])
        if fullname == "omega_engine_adversary":
            return self._namespace(fullname, [str(_OPS / "adversary")])
        if fullname in {"omega_engine_adversary.tests.pilots", "adversary.tests.pilots"}:
            return self._namespace(fullname, self._paths())
        # The live tree is ``operads``. Receipt imports still name the old package.
        if fullname == "workflows_agents_skills":
            return self._namespace(fullname, [str(_HERE / "operads")])
        return None

    @staticmethod
    def _namespace(fullname: str, paths: list[str]):
        if not any(Path(item).is_dir() for item in paths):
            return None
        spec = importlib.machinery.ModuleSpec(fullname, _NamespaceLoader(paths), is_package=True)
        spec.submodule_search_locations = list(paths)
        return spec


sys.meta_path.insert(0, _LegacyPackageFinder())
