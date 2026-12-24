import json
import subprocess
import sys
from pathlib import Path

import pytest

ROUND = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROUND))
import crucible_test as ct  # noqa: E402

GOOD = (ROUND / "controls" / "good_mechanics_control.py").read_text(encoding="utf-8")


def status_of(receipt, name):
    return {c["check"]: c["status"] for c in receipt["checks"]}[name]


def run_variant(tmp_path, text):
    p = tmp_path / "cand.py"
    p.write_text(text, encoding="utf-8")
    return ct.evaluate(str(p), timeout=60)


def sub(old, new):
    assert old in GOOD, old
    return GOOD.replace(old, new)


@pytest.fixture(scope="module")
def good_receipt(tmp_path_factory):
    return run_variant(tmp_path_factory.mktemp("good"), GOOD)


def test_positive_control_passes(good_receipt):
    failing = [c for c in good_receipt["checks"] if c["status"] in ("FAIL", "INCONCLUSIVE")]
    assert good_receipt["verdict"] == "PASS", failing
    assert status_of(good_receipt, "quadrature_identifiability") == "PASS"
    assert status_of(good_receipt, "coupling_mutation_test") == "PASS"


def test_receipt_binds_candidate_hash(good_receipt):
    written = Path(good_receipt["candidate"]).read_bytes()
    assert good_receipt["candidate_sha256"] == ct.sha256(written)
    assert written.decode("utf-8").replace("\r\n", "\n") == GOOD


def test_lookup_table_rejected(tmp_path):
    r = run_variant(tmp_path, sub("W = {\"u\": 1, \"v\": 2}",
                                  "W = {\"u\": 1, \"v\": 2}\nT = {1: 1, 2: 2, 3: 3, 4: 4, 5: 5, 6: 6}"))
    assert status_of(r, "no_lookup_table") == "FAIL" and r["verdict"] == "FAIL"


def test_local_model_rejected(tmp_path):
    r = run_variant(tmp_path, sub("math.cos(A_SET[x] - B_SET[y] - d)", "(1 if x == 0 else 1) * (1 if y == 0 else -1)"))
    assert status_of(r, "exceeds_local_deterministic_bound") == "FAIL"


def test_cos_only_ambiguity_rejected(tmp_path):
    r = run_variant(tmp_path, sub('"Q": math.sin(d)', '"Q": 0.0'))
    assert status_of(r, "quadrature_identifiability") == "FAIL"


def test_fake_coupling_rejected(tmp_path):
    text = sub("d = 2 * math.pi * (t_a - t_b) / PARAMS[\"N\"]",
               "d = 2 * math.pi * (len(path_A) - len(path_B)) / PARAMS[\"N\"]")
    r = run_variant(tmp_path, text)
    assert status_of(r, "coupling_mutation_test") == "FAIL"


def test_commutative_star_flagged(tmp_path):
    r = run_variant(tmp_path, sub("return tuple(x) + tuple(y)", "return tuple(sorted(tuple(x) + tuple(y)))"))
    assert status_of(r, "star_noncommuting") == "FAIL"


def test_banned_import_not_executed(tmp_path):
    marker = tmp_path / "ran.txt"
    text = "import os\nos.makedirs(r'%s', exist_ok=True)\n" % (tmp_path / "pwn") + GOOD
    r = run_variant(tmp_path, text)
    assert status_of(r, "sandbox_surface") == "FAIL"
    assert not (tmp_path / "pwn").exists() and not marker.exists()
    assert status_of(r, "dynamic_checks") == "INCONCLUSIVE"


def test_complex_numbers_taboo(tmp_path):
    r = run_variant(tmp_path, GOOD + "\nZ = 1j\n")
    assert status_of(r, "taboo_complex_numbers") == "FAIL"


def test_empty_path_crash_rejected(tmp_path):
    r = run_variant(tmp_path, sub("return sum(i * W[m] for i, m in enumerate(chain))",
                                  "return W[chain[0]] + sum(i * W[m] for i, m in enumerate(chain))"))
    assert status_of(r, "edge_cases_empty_one_two") == "FAIL"


def test_star_line_budget(tmp_path):
    body = "\n".join(f"    z{i} = {i}" for i in range(16))
    r = run_variant(tmp_path, sub("def star(x, y):\n    return tuple(x) + tuple(y)",
                                  "def star(x, y):\n" + body + "\n    return tuple(x) + tuple(y)"))
    assert status_of(r, "star_line_budget") == "FAIL"


def test_rational_arity_flags_float(tmp_path):
    r = run_variant(tmp_path, sub('ARITH = "float"', 'ARITH = "rational"'))
    assert status_of(r, "arithmetic_domain") == "FAIL"


def test_timeout_is_fail(tmp_path):
    p = tmp_path / "cand.py"
    p.write_text(GOOD + "\nwhile True:\n    pass\n", encoding="utf-8")
    r = ct.evaluate(str(p), timeout=3)
    assert r["verdict"] == "FAIL"


def test_extract_requires_receipt(tmp_path):
    md = tmp_path / "o.md"
    md.write_text("### Candidate A: x\n```python\nX=1\n```\n", encoding="utf-8")
    res = ct.extract(str(md), str(tmp_path / "out"))
    assert res["status"] == "FAIL" and any("json receipt" in p for p in res["problems"])
    md.write_text('### Candidate A: x\n```python\nX=1\n```\n```json\n{"policy":"p","round":5,"candidates":[]}\n```\n',
                  encoding="utf-8")
    assert ct.extract(str(md), str(tmp_path / "out"))["status"] == "PASS"


def test_check_yaml_detects_broken_block(tmp_path):
    bad = tmp_path / "b.yaml"
    bad.write_text("user_prompt: |\n  ok\nunindented line here\n", encoding="utf-8")
    assert ct.check_yaml(str(bad), [])["status"] == "FAIL"
    good = tmp_path / "g.yaml"
    good.write_text("a: 1\nb: 2\n", encoding="utf-8")
    assert ct.check_yaml(str(good), ["a"])["status"] == "PASS"
    assert ct.check_yaml(str(good), ["c"])["status"] == "FAIL"


def test_cli_exit_code(tmp_path):
    p = tmp_path / "cand.py"
    p.write_text(GOOD, encoding="utf-8")
    proc = subprocess.run([sys.executable, str(ROUND / "crucible_test.py"), "run", str(p)],
                          capture_output=True, text=True)
    assert proc.returncode == 0 and json.loads(proc.stdout)["verdict"] == "PASS"
