"""An explicit resumed checker wrapper cannot replace the original obligation."""
import hashlib

import pytest

from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run
from omega_engine_woland.use_cases import teamwork


def _run():
    original = teamwork.HostAcceptanceRequirement(source_id='a' * 64,
        checker_id='finite.v1', operation=('python', 'original.py'),
        check_source_paths={'original.py': 'b' * 64})
    return create_teamwork_run('Preserve the original task', acceptance_check=original,
        historical_v3=True)


def _point(original, **updates):
    successor = original.model_copy(update={'source_id': 'c' * 64,
        'operation': ('python', 'continued.py'),
        'check_source_paths': {**original.check_source_paths, 'parent.json': 'd' * 64}})
    successor = successor.model_copy(update=updates)
    return teamwork.TeamworkContinuation(after_observations=0, reason='new explicit wrapper',
        parent_state_path='parent.json', parent_state_sha256='d' * 64,
        acceptance_successor=successor)


def test_absent_successor_keeps_historical_wire():
    point = teamwork.TeamworkContinuation(after_observations=0, reason='resume',
        parent_state_path='parent.json', parent_state_sha256='d' * 64)
    assert 'acceptance_successor' not in point.model_dump(mode='json')


def test_successor_selects_wrapper_not_root_acceptance_or_episode():
    run = _run()
    point = _point(run.acceptance_check)
    continued = run.model_copy(update={'continuations': (point,)})
    selected = teamwork.effective_acceptance(continued)
    assert selected == point.acceptance_successor
    assert continued.acceptance_check == run.acceptance_check
    assert continued.episode_binding == run.episode_binding


@pytest.mark.parametrize('updates', [
    {'checker_id': 'different.v1'},
    {'check_source_paths': {'parent.json': 'd' * 64}},
    {'check_source_paths': {'original.py': 'e' * 64, 'parent.json': 'd' * 64}},
    {'check_source_paths': {'original.py': 'b' * 64, 'parent.json': 'e' * 64}},
])
def test_successor_cannot_drop_sources_change_checker_or_parent(updates):
    run = _run()
    continued = run.model_copy(update={'continuations': (_point(run.acceptance_check, **updates),)})
    with pytest.raises(ValueError, match='CONTINUATION_ACCEPTANCE'):
        teamwork.effective_acceptance(continued)


@pytest.mark.parametrize('changed', ['objective', 'max_evaluations', 'episode_binding'])
def test_successor_readback_cannot_borrow_another_parent_scope(tmp_path, changed):
    from omega_engine_woland.infrastructure.teamwork_intelligence_host import validate_continuation_parents

    run = _run()
    parent = tmp_path / 'parent.json'
    raw = run.model_dump_json().encode()
    parent.write_bytes(raw)
    point = _point(run.acceptance_check).model_copy(update={
        'parent_state_path': str(parent), 'parent_state_sha256': hashlib.sha256(raw).hexdigest()})
    valid = run.model_copy(update={'continuations': (point,)})
    validate_continuation_parents(valid)
    replacements = {'objective': 'another task', 'max_evaluations': 9,
        'episode_binding': {'path': 'new-budget.db'}}
    with pytest.raises(ValueError, match='CONTINUATION_PARENT_SCOPE_MISMATCH'):
        validate_continuation_parents(valid.model_copy(update={changed: replacements[changed]}))
    assert parent.read_bytes() == raw
