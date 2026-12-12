"""Current routes resolve real packages; labels never prove invocation."""

from pathlib import Path

from omega_engine_woland.use_cases.base_swarm.specializations import WORKLOAD_PROFILES_V01
from omega_engine_woland.domain.research.stage_spec import RIP_PAPERS_STAGE_PIPELINE, CODE_STAGE_PIPELINE


ROOT = Path(__file__).resolve().parents[3]


def test_workload_profiles_name_existing_skills():
    for profile in WORKLOAD_PROFILES_V01.values():
        for name in profile.required_skills:
            assert (ROOT / '.agents/skills' / name.removeprefix('/') / 'SKILL.md').is_file(), name


def test_every_declared_research_route_resolves_current_source():
    from omega_engine_woland.infrastructure.research.skill_resolution import resolve_skill_source
    for stage in (*RIP_PAPERS_STAGE_PIPELINE, *CODE_STAGE_PIPELINE):
        record = resolve_skill_source(stage.skill_id)
        assert record['requested_skill_id'] == stage.skill_id
        assert len(record['source_sha256']) == 64
        assert (ROOT / record['source_path']).is_file()
        assert record['executed'] is False
