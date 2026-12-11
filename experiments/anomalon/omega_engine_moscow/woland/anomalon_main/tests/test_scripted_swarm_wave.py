import ast
from pathlib import Path

import pytest

from omega_engine_woland.use_cases.scripted_swarm_wave import (
    WaveRefusal,
    peak_inflight,
    run_wave,
)


def test_fake_transport_overlaps_without_a_socket():
    seen = []

    def transport(calls):
        seen.append(calls)
        return "scripted message"

    intervals = ((1, 5), (2, 4))
    result = run_wave(intervals, transport)
    assert result.peak_inflight == 2
    assert result.message == "scripted message"
    assert result.authority_effect is None
    assert seen == [intervals]


def test_missing_transport_refuses_and_touching_intervals_do_not_overlap():
    assert run_wave(((1, 2),), None) == WaveRefusal("transport_required")
    assert peak_inflight(((1, 2), (2, 3))) == 1
    assert peak_inflight(()) == 0


@pytest.mark.parametrize("calls", [((2, 2),), ((3, 1),), ((True, 3),), ((1, 2.5),)])
def test_invalid_intervals_are_rejected_before_dispatch(calls):
    seen = []
    with pytest.raises(ValueError):
        run_wave(calls, lambda batch: seen.append(batch))
    assert seen == []


def test_wave_module_has_no_http_or_environment_access():
    path = Path(__file__).resolve().parents[1] / "use_cases/scripted_swarm_wave.py"
    tree = ast.parse(path.read_text(encoding="utf-8"))
    names = {node.id for node in ast.walk(tree) if isinstance(node, ast.Name)}
    imports = {alias.name.split(".")[0] for node in ast.walk(tree) if isinstance(node, ast.Import) for alias in node.names}
    imports |= {node.module.split(".")[0] for node in ast.walk(tree) if isinstance(node, ast.ImportFrom) and node.module}
    assert not {"urllib", "requests", "httpx", "os"} & (names | imports)
    assert "OPENROUTER_API_KEY" not in path.read_text(encoding="utf-8")
