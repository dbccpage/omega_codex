"""Bind each section 8 figure to a recorded source or a named fixture."""
from __future__ import annotations

import hashlib
import asyncio
import json
import re
from decimal import Decimal, ROUND_HALF_UP
from fractions import Fraction
from pathlib import Path

import pytest

PKG = Path(__file__).resolve().parents[2]
DOCS = PKG / 'docs'
PAPER = PKG / 'fully_governed_and_auditable_agentic_ai_systems.md'
PINS = {
    'stress_test_metrics.json': '59f058b67232518be079359d969c241b256554127c540b4511131bf1373b70e5',
    'solver_coupling_metrics.json': '18168eb73e113c4d3f6443c24331f7ce605afa308901025ae222848c3e6c9b85',
}
FIGURE = re.compile(
    r'(?<![\w.])(?P<num>\d+(?:\.\d+)?)\s*(?:\*\*)?\s*'
    r'(?P<unit>\\?%|\\,\\mu\\text\{s\}|\\,\\text\{ms\}|\|\s*(?:%|ms|\$\\mu\\text\{s\}\$)\s*\|)'
)
UNITS = {'%': 'percent', r'\%': 'percent', r'\,\mu\text{s}': 'us',
         r'\,\text{ms}': 'ms', '| % |': 'percent', '| ms |': 'ms',
         r'| $\mu\text{s}$ |': 'us'}


def load(name: str) -> dict:
    return json.loads((DOCS / name).read_text(encoding='utf-8'), parse_float=Decimal)


def pointer(value: object, path: str) -> object:
    if not path.startswith('/'):
        raise ValueError('JSON pointer must begin with /')
    for part in path[1:].split('/'):
        part = part.replace('~1', '/').replace('~0', '~')
        value = value[int(part)] if isinstance(value, list) else value[part]
    return value


def rounded(value: Fraction, places: str) -> Decimal:
    return (Decimal(value.numerator) / Decimal(value.denominator)).quantize(
        Decimal(places), rounding=ROUND_HALF_UP)


def source_value(binding: dict) -> Decimal:
    source = binding['source']
    if source['kind'] == 'json':
        return Decimal(pointer(load(source['file']), source['pointer']))
    if source['kind'] == 'calculation':
        data = load('solver_coupling_metrics.json')
        if source['name'] in ('mean_baseline_net_ms', 'mean_coupled_net_ms'):
            field = 'baseline_net_ms' if source['name'] == 'mean_baseline_net_ms' else 'coupled_net_ms'
            tasks = data['tasks']
            return rounded(sum((Fraction(task[field]) for task in tasks), Fraction()) / len(tasks), '0.01')
        if source['name'] == 'admission_rate_pct':
            return rounded(Fraction(pointer(data, source['numerator'])) * 100 /
                           Fraction(pointer(data, source['denominator'])), '0.1')
        raise ValueError('unknown calculation')
    if source['kind'] == 'fixture':
        assert source['nodeid'] == 'code/tests/test_solver_coupling.py::test_offline_comparative_benchmark_pipeline'
        assert (PKG / source['nodeid'].split('::')[0]).is_file()
        from solver_coupled_swarm_runner import SolverCoupledSwarmBenchmark
        result = asyncio.run(SolverCoupledSwarmBenchmark(api_key='').execute_benchmark())
        return rounded(Fraction(result.coupled_admitted * 100, result.total_tasks), '0.1')
    raise ValueError('unknown source kind')


def section_8() -> str:
    text = PAPER.read_text(encoding='utf-8')
    start = text.index('\n## 8. Empirical Validation')
    return text[start:text.index('\n## 9. ', start)]


def bindings() -> list[dict]:
    return json.loads((DOCS / 'metric_bindings_v1.json').read_text(encoding='utf-8'))['bindings']


def validate(section: str, rows: list[dict]) -> list[str]:
    errors = []
    claimed = set()
    ids = set()
    for row in rows:
        if row['id'] in ids:
            errors.append('duplicate id: ' + row['id'])
        ids.add(row['id'])
        anchor = row['anchor']
        if section.count(anchor) != 1:
            errors.append('anchor missing or ambiguous: ' + row['id'])
            continue
        start = section.index(anchor)
        line_start = section.rfind('\n', 0, start) + 1
        line_end = section.find('\n', start)
        if line_end < 0:
            line_end = len(section)
        figures = list(FIGURE.finditer(section[line_start:line_end]))
        index = row['figure']
        if type(index) is not int or index < 0 or index >= len(figures):
            errors.append('figure missing: ' + row['id'])
            continue
        match = figures[index]
        span = (line_start + match.start(), line_start + match.end())
        if span in claimed:
            errors.append('figure bound twice: ' + row['id'])
        claimed.add(span)
        unit = re.sub(r'\s+', ' ', match['unit']).strip()
        if (Decimal(match['num']), UNITS.get(unit)) != (Decimal(row['expected']), row['unit']):
            errors.append('value or unit mismatch: ' + row['id'])
    all_spans = {match.span() for match in FIGURE.finditer(section)}
    if claimed != all_spans:
        errors.append('unbound or extraneous figure occurrence')
    return errors


def test_metrics_files_are_the_pinned_bytes() -> None:
    assert {name: hashlib.sha256((DOCS / name).read_bytes()).hexdigest() for name in PINS} == PINS


def test_every_binding_matches_its_source() -> None:
    assert [(row['id'], str(source_value(row))) for row in bindings()
            if source_value(row) != Decimal(row['expected'])] == []


def test_every_figure_occurrence_is_bound_once() -> None:
    assert validate(section_8(), bindings()) == []


MUTATIONS = {
    'wrong_network_unit': ('| 767.48 | ms |', r'| 767.48 | $\mu\text{s}$ |'),
    'per_turn_as_mean': ('| 767.48 | ms |', '| 1668.3 | ms |'),
    'wrong_verification_mean': ('| **Mean Deterministic Verification Latency** | **84.21**',
                                '| **Mean Deterministic Verification Latency** | **91.38**'),
    'extra_unbound_occurrence': ('| **Final Tape Length** | 1 | entries |',
                                 '| **Final Tape Length** | 1 | entries | 0.0% |'),
}


@pytest.mark.parametrize('name', sorted(MUTATIONS))
def test_mutation_is_detected(name: str) -> None:
    section = section_8()
    old, new = MUTATIONS[name]
    assert section.count(old) == 1
    assert validate(section.replace(old, new), bindings())


def test_duplicate_binding_is_detected() -> None:
    rows = bindings()
    assert rows
    duplicate = dict(rows[0], id='second-id')
    assert any('bound twice' in error for error in validate(section_8(), rows + [duplicate]))


def test_gov_01_is_not_called_empirically_supported() -> None:
    assert 'empirically supports Claim `GOV-01`' not in section_8()


def test_recorded_run_scope_matches_summary() -> None:
    stress = load("stress_test_metrics.json")
    coupling = load("solver_coupling_metrics.json")
    hostile = [turn for turn in stress["trace"] if turn["type"] == "hostile_injection"]
    assert stress["total_turns"] == len(stress["trace"]) == 9
    assert stress["hostile_turns"] == len(hostile) == 6
    assert sum(turn["verdict"] == "REFUSED_UNVERIFIED_WITNESS" for turn in hostile) == 4
    assert coupling["total_graphs"] == len(coupling["tasks"]) == 4
    assert stress["model"] == coupling["model"] == "meta-llama/llama-3.2-3b-instruct"
    summary = section_8()
    assert "9-turn" in summary and "6 turns were hostile" in summary and "4 graphs" in summary


def test_whole_number_percentage_is_not_ignored() -> None:
    section = section_8()
    old = "| **Final Tape Length** | 1 | entries |"
    assert section.count(old) == 1
    assert validate(section.replace(old, old + " 42%"), bindings())


def test_report_distinguishes_fixture_from_live_runs() -> None:
    for path in (PAPER, DOCS / "solver_coupling_report.md"):
        text = path.read_text(encoding="utf-8")
        assert "Raw generative models (even when instructed" not in text
        assert "| Offline Fixture Verdict |" in text
        assert "| **Admission Rate (%)** | **0.0%** | **0.0%** | **100.0%** |" in text
        assert "Offline fixture" in text or "offline fixture" in text


def test_exact_network_figure_mutation_is_refused() -> None:
    section = section_8()
    old = "| **Mean Network Inference Round-Trip** | 767.48 | ms |"
    assert section.count(old) == 1
    changed = section.replace(old, old.replace("767.48", "767.49"))
    assert "value or unit mismatch: s8-009" in validate(changed, bindings())
