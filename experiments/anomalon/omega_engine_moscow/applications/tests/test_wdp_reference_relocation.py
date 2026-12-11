"""Regression checks for application ownership after removing the WDP paper."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys

from omega_engine_applications.wdp_products.reference.certified_progress.checker import check_certificate

ROOT = Path(__file__).resolve().parents[2]
REFERENCE = ROOT / "omega_engine_applications/wdp_products/reference"


def test_pfp_import_works_from_an_unrelated_directory_without_path_mutation(tmp_path):
    command = """
import sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
before = tuple(sys.path)
from omega_engine_pfp.infrastructure.wdp_abstention_governor_adapter import WdpAbstentionGovernorAdapter
from omega_engine_applications.wdp_products.reference.certified_progress import model, producer, checker
assert tuple(sys.path) == before
assert 'certified_progress' not in sys.modules
assert Path(model.__file__).is_relative_to(Path(sys.argv[1]) / 'omega_engine_applications')
arena = model.graph_model({'s': [('go', '3/2', ['t'])], 't': []}, targets=('t',))
certificate = producer.solve_progress(arena)['certificate']
assert checker.check_certificate(arena, certificate)['initial_value'] == '3/2'
certificate['model_digest'] = 'tampered'
assert not checker.check_certificate(arena, certificate)['accepted']
assert WdpAbstentionGovernorAdapter()
"""
    subprocess.run([sys.executable, '-E', '-P', '-B', '-c', command, str(ROOT)], cwd=tmp_path, check=True, capture_output=True, text=True)


def test_all_retained_reference_certificates_still_replay():
    records = json.loads((REFERENCE / 'certified_progress/evidence/records.json').read_bytes())['records']
    assert len(records) == 15
    for record in records:
        result = check_certificate(record['model'], record['certificate'])
        assert result['accepted'] is record['expected_acceptance']


def test_relocated_source_bytes_match_the_provenance_register():
    provenance = json.loads((REFERENCE / 'source_provenance.json').read_bytes())
    assert len(provenance['files']) >= 190
    skipped = []
    for record in provenance['files']:
        destination = record['destination']
        if destination.startswith('omega_engine_research_papers/'):
            skipped.append(destination)
            continue
        file = ROOT / destination
        assert file.is_relative_to(ROOT)
        assert hashlib.sha256(file.read_bytes()).hexdigest() == record['sha256'], destination
    assert skipped
    assert all(path.startswith('omega_engine_research_papers/') for path in skipped)
    assert hashlib.sha256((REFERENCE / 'source_excerpts.md').read_bytes()).hexdigest() == provenance['source_excerpts_sha256']
