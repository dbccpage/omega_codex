"""Exact checks on the finite refinement instance of Section 7.4."""
import hashlib
import shutil
import subprocess
import sys
from fractions import Fraction as Q
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CODE))
import refinement_extension as m


@pytest.mark.parametrize("record,pattern", [("C", m.ALIGNED), ("D", m.OPPOSED)])
def test_each_refinement_forgets_to_the_root_and_obeys_chsh(record, pattern):
    tables, root = m.refined_tables(record, pattern), m.root_tables()
    for pair in m.PAIRS:
        full = tables[(*pair, record)]
        assert sum(full.values()) == 1 and min(full.values()) >= 0
        assert m.marginal(full, (0, 1)) == root[pair]
    for sign in m.SIGNS:
        given = {pair: {(a, b): 2 * w for (a, b, s), w in tables[(*pair, record)].items() if s == sign}
                 for pair in m.PAIRS}
        assert max(m.chsh_scores(given)) <= 2
    assert set(m.chsh_scores(root)) == {0}


def test_conflicting_refinements_are_separately_but_not_jointly_feasible():
    result = {k: v[0] for k, v in m.instance(m.OPPOSED).items()}
    assert result == {"root": "FEASIBLE", "C": "FEASIBLE", "D": "FEASIBLE", "joint": "INFEASIBLE"}


def test_control_has_an_explicit_coherent_family():
    result = m.instance(m.ALIGNED)
    assert {v[0] for v in result.values()} == {"FEASIBLE"}
    measure = result["joint"][1]
    assert sum(measure.values()) == 1
    for record, position in (("C", 4), ("D", 5)):
        for pair in m.PAIRS:
            index = [m.ROOT.index(v) for v in pair] + [position]
            expected = {k: w for k, w in m.refined_tables(record, m.ALIGNED)[(*pair, record)].items() if w}
            assert m.marginal(measure, index) == expected


def test_hand_certificate_separates_without_the_solver():
    smallest, value = m.hand_certificate()
    assert smallest >= 0 and value < 0


def test_a_single_refinement_never_obstructs():
    """Averaging any refined measure over its record already yields a root measure."""
    status, measure = m.decide((*m.ROOT, "D"), m.refined_tables("D", m.OPPOSED))
    assert status == "FEASIBLE"
    for pair in m.PAIRS:
        index = [m.ROOT.index(v) for v in pair]
        assert m.marginal(measure, index) == m.root_tables()[pair]


def test_the_included_checker_is_the_pinned_copy():
    included = (CODE / "contextuality_lp.py").read_bytes()
    assert hashlib.sha256(included).hexdigest() == m.CHECKER_SHA256
    original = CODE.parents[1] / "001_contextual_prediction_and_self_certification/code/contextuality_lp.py"
    if original.is_file():
        assert original.read_bytes() == included


def test_the_certificate_replays_from_an_isolated_package(tmp_path):
    package = tmp_path / "package/code"
    package.mkdir(parents=True)
    for name in ("refinement_extension.py", "contextuality_lp.py"):
        shutil.copyfile(CODE / name, package / name)
    run = subprocess.run([sys.executable, "-E", "-s", str(package / "refinement_extension.py")],
                         cwd=tmp_path, capture_output=True, text=True)
    assert run.returncode == 0, run.stderr
    assert "INFEASIBLE" in run.stdout


def test_tampered_table_is_caught():
    broken = m.refined_tables("C", m.ALIGNED)
    key = next(iter(broken))
    broken[key][(1, 1, 1)] += Q(1, 8)
    assert m.decide((*m.ROOT, "C"), broken)[0] == "INFEASIBLE"
