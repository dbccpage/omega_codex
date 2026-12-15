from __future__ import annotations

from omega_engine_governance.infrastructure.swarm_control.worktree_teardown import (
    teardown,
)


def test_dirty_blocked():
    r = teardown(is_dirty=True)
    assert r.removed is False
    assert r.residual == "DIRTY_WORKTREE_BLOCKED"
    assert r.used_force is False


def test_clean_removed():
    r = teardown(is_dirty=False)
    assert r.removed is True
    assert r.used_force is False
