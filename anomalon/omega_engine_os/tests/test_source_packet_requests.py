"""Source custody and the canonical live packet adapter; no Python mathematics."""

from __future__ import annotations

import copy
import hashlib
import os
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
from omega_engine_operating_system.adapters.rust_host.source_packet import SourcePacketHost
from omega_engine_operating_system.adapters.rust_host.source_packet_requests import (
    gaussian_matrix,
    hodge_packet_payload,
    rational_matrix,
    source_binding,
    source_binding_from_file,
    weighted_kraus_packet_payload,
)
from omega_engine_operations.domain.rop.result import Err, Ok


def test_source_bytes_and_real_file_mutation_refuse_stale_pin(tmp_path: Path) -> None:
    original = b"finite source fixture\n"
    digest = hashlib.sha256(original).hexdigest()
    accepted = source_binding("test/source", original, expected_sha256=digest)
    assert isinstance(accepted, Ok)
    assert accepted.value["bytes"] == list(original)
    path = tmp_path / "source.bin"
    path.write_bytes(original)
    file_binding = source_binding_from_file(
        "source.bin", expected_sha256=digest, repository_root=tmp_path
    )
    if os.open not in os.supports_dir_fd or not hasattr(os, "O_NOFOLLOW"):
        assert isinstance(file_binding, Err)
        return
    assert isinstance(file_binding, Ok)
    path.write_bytes(b"changed fixture\n")
    stale = source_binding_from_file("source.bin", expected_sha256=digest, repository_root=tmp_path)
    assert isinstance(stale, Err)
    assert stale.error.code == "WDP_PACKET_SOURCE_DIGEST"


def test_pinned_file_reader_refuses_traversal_globs_and_symlinks(tmp_path: Path) -> None:
    raw = b"finite"
    digest = hashlib.sha256(raw).hexdigest()
    path = tmp_path / "source.bin"
    path.write_bytes(raw)
    for rejected in [
        "../source.bin",
        str(path),
        "./source.bin",
        "*.bin",
        "a/../source.bin",
        "a\\source.bin",
    ]:
        result = source_binding_from_file(
            rejected, expected_sha256=digest, repository_root=tmp_path
        )
        assert isinstance(result, Err)
        assert result.error.code == "WDP_PACKET_SOURCE_PATH"
    if hasattr(os, "O_NOFOLLOW") and os.open in os.supports_dir_fd:
        link = tmp_path / "link.bin"
        link.symlink_to(path)
        result = source_binding_from_file(
            "link.bin", expected_sha256=digest, repository_root=tmp_path
        )
        assert isinstance(result, Err)
        assert result.error.code == "WDP_PACKET_SOURCE_PATH"
        directory_link = tmp_path / "directory"
        directory_link.symlink_to(tmp_path, target_is_directory=True)
        result = source_binding_from_file(
            "directory/source.bin", expected_sha256=digest, repository_root=tmp_path
        )
        assert isinstance(result, Err)
        assert result.error.code == "WDP_PACKET_SOURCE_PATH"


def test_exact_packet_builders_preserve_rational_string_wire() -> None:
    with pytest.raises(TypeError):
        rational_matrix(1, 1, [1.0])
    with pytest.raises(TypeError):
        gaussian_matrix(1, 1, [(True, 0)])
    with pytest.raises(ValueError):
        rational_matrix(1, 1, ["2/2"])
    assert rational_matrix(0, 3, []) == {"rows": 0, "cols": 3, "entries": []}
    assert gaussian_matrix(1, 1, [("3/5", "4/5")])["entries"] == [{"re": "3/5", "im": "4/5"}]


def test_named_source_packet_host_evaluates_and_replays_current_native_binary(
    tmp_path: Path,
) -> None:
    # The runner pins the binary just built for this branch. Absence is a failure,
    # rather than passing a stale release binary or silently skipping this flow.
    binary_path = os.environ.get("OMEGA_SYMBOL_GAME_HOST")
    assert binary_path, "set OMEGA_SYMBOL_GAME_HOST to the current built binary"
    binary = Path(binary_path)
    assert binary.is_file(), "the pinned current binary must exist"
    adapter = SourcePacketHost(RustSymbolGameHost(binary=binary, timeout_seconds=20))
    raw = b"finite input for native packet caller\n"
    digest = hashlib.sha256(raw).hexdigest()
    binding = source_binding("fixture/source.bin", raw, expected_sha256=digest)
    assert isinstance(binding, Ok)
    hodge = hodge_packet_payload(
        binding.value,
        rational_matrix(3, 3, [-1, 1, 0, 0, -1, 1, 1, 0, -1]),
        rational_matrix(0, 3, []),
        [1, 2, 3],
    )
    assert isinstance(hodge, Ok)
    channel = weighted_kraus_packet_payload(
        binding.value,
        dim_in=2,
        dim_out=2,
        terms=[("1", gaussian_matrix(2, 2, [(1, 0), (0, 0), (0, 0), (0, 1)]))],
        state_factor=gaussian_matrix(2, 1, [("3/5", 0), ("4/5", 0)]),
    )
    assert isinstance(channel, Ok)
    for request in [hodge.value, channel.value]:
        result = adapter.evaluate(request)
        assert isinstance(result, Ok), result
        assert result.value["success"] is True, result.value
        receipt = result.value["result"]
        assert receipt["authority_effect"] == "None"
        replay = adapter.replay(request, receipt)
        assert isinstance(replay, Ok), replay
        assert replay.value["success"] is True, replay.value
        assert replay.value["result"]["result_digest"] == receipt["result_digest"]
        # A valid new mathematical input needs its own receipt even when the
        # source bytes and semantic header are unchanged.
        changed_task = copy.deepcopy(request)
        if changed_task["operation"]["kind"] == "hodge":
            changed_task["operation"]["flow"][0] = "4"
        else:
            changed_task["operation"]["state_factor"]["entries"] = [
                {"re": "0", "im": "0"}, {"re": "1", "im": "0"},
            ]
        changed_result = adapter.evaluate(changed_task)
        assert isinstance(changed_result, Ok), changed_result
        assert changed_result.value["success"] is True, changed_result.value
        stale = adapter.replay(changed_task, receipt)
        assert isinstance(stale, Ok), stale
        assert stale.value["success"] is False
        assert stale.value["error"].startswith("WDP_PACKET_REQUEST_BINDING:")
    mutated = copy.deepcopy(hodge.value)
    path = tmp_path / "source.bin"
    path.write_bytes(b"changed native input fixture\n")
    mutated["source"]["bytes"] = list(path.read_bytes())
    refused = adapter.evaluate(mutated)
    assert isinstance(refused, Ok)
    assert refused.value["success"] is False
    assert refused.value["error"].startswith("WDP_PACKET_SOURCE_DIGEST:")
    mutated = copy.deepcopy(hodge.value)
    mutated["header"]["positivity_model"] = "claimed"
    refused = adapter.evaluate(mutated)
    assert isinstance(refused, Ok)
    assert refused.value["error"].startswith("WDP_PACKET_POSITIVITY_MODEL:")
