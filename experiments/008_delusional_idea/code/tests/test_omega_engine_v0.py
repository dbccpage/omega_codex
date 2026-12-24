import json
import sys
from pathlib import Path

import pytest
import yaml

CODE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CODE))
import omega_engine_v0 as eng  # noqa: E402

GOOD_CODE = (CODE.parent / "round_005" / "controls" / "good_mechanics_control.py").read_text(encoding="utf-8")
SEED = yaml.safe_load(eng.SEED_STATE.read_text(encoding="utf-8"))


def constructor_reply(n=3):
    parts = []
    for cid in "ABC"[:n]:
        parts.append(f"### Candidate {cid}: control\ndefinitions\n```python\n{GOOD_CODE}```\n**Falsifiable bet:** x\n")
    parts.append('```json\n{"policy": "SPK-002-GEN", "round": 6, "candidates": []}\n```')
    return "\n".join(parts)


CRITIC = 'attack\n```json\n{"policy": "SPK-002-CRIT", "verdict": "MUTATE"}\n```'


def state_reply(round_no, mutate=None):
    st = yaml.safe_load(yaml.safe_dump(SEED))
    st["round"] = round_no
    st["taboos"][0]["active"] = False
    st["decisions"] = [{"action": "lift", "target": "T1", "reason": "test"}]
    if mutate:
        mutate(st)
    return "notes\n```yaml\n" + yaml.safe_dump(st, sort_keys=False) + "```\n"


@pytest.fixture
def world(tmp_path, monkeypatch):
    root = tmp_path / "exp"
    root.mkdir()
    (root / "round_005").mkdir()
    models, seats = eng.load_roster()
    return root, models, seats


def run(world, provider, **kw):
    root, models, seats = world
    return eng.run_round(eng.SEED_STATE, provider, models, seats, root=root, **kw)


def provider(cons=None, crit=None, state=None):
    return eng.FakeProvider({"constructor": [cons or constructor_reply()],
                             "opposer": [crit or CRITIC],
                             "consolidator": state or [state_reply(7)]})


def test_round_complete_and_files_land_in_numbered_folder(world):
    root = world[0]
    rec = run(world, provider())
    d = root / "round_006"
    assert rec["terminal"] == "COMPLETE" and d.is_dir()
    for f in ("01_constructor_prompt.md", "01_constructor_reply.md", "03_critic_A_reply.md",
              "04_consolidator_prompt.md", "04_consolidator_reply.md", "next_round.yaml", "round_receipt.json"):
        assert (d / f).is_file(), f
    assert rec["harness"] == {"A": "PASS", "B": "PASS", "C": "PASS"}
    assert yaml.safe_load((d / "next_round.yaml").read_text(encoding="utf-8"))["round"] == 7


def test_constructor_prompt_has_no_antibodies_and_critic_prompt_has_them(world):
    root = world[0]
    p = provider()
    run(world, p)
    d = root / "round_006"
    gen = (d / "01_constructor_prompt.md").read_text(encoding="utf-8")
    assert "Structural reintroduction" not in gen and "Hidden-memory classical surrogate" not in gen
    crit = (d / "03_critic_A_prompt.md").read_text(encoding="utf-8")
    assert "Hidden-memory classical surrogate" in crit and "Extracted code" in crit


def test_lifted_taboo_absent_from_next_constructor_prompt(world):
    root = world[0]
    run(world, provider())
    nxt = root / "round_006" / "next_round.yaml"
    models, seats = world[1], world[2]
    eng.run_round(nxt, provider(state=[state_reply(8)]), models, seats, root=root)
    gen = (root / "round_007" / "01_constructor_prompt.md").read_text(encoding="utf-8")
    assert "Minkowski" not in gen and "Not allowed as outputs" in gen


def test_raw_reply_bytes_preserved(world):
    root = world[0]
    text = constructor_reply()
    run(world, provider(cons=text))
    assert (root / "round_006" / "01_constructor_reply.md").read_bytes() == text.encode("utf-8")


def test_repair_turn_then_complete(world):
    root = world[0]
    p = provider(state=["```yaml\nround: 7\n```", state_reply(7)])
    rec = run(world, p)
    assert rec["terminal"] == "COMPLETE"
    assert [c["tag"] for c in rec["calls"]][-2:] == ["04_consolidator", "04_consolidator_repair1"]
    assert "HOST FEEDBACK" in (root / "round_006" / "04_consolidator_repair1_prompt.md").read_text(encoding="utf-8")


def test_consolidator_refused_after_repairs(world):
    root = world[0]
    rec = run(world, provider(state=["not yaml at all"]))
    assert rec["terminal"] == "REFUSED_CONSOLIDATOR_INVALID"
    assert not (root / "round_006" / "next_round.yaml").exists()
    assert sum(c["seat"] == "consolidator" for c in rec["calls"]) == 3


def test_constructor_without_candidates_still_reaches_consolidator(world):
    p = provider(cons="no code here")
    rec = run(world, p)
    assert rec["terminal"] == "COMPLETE" and rec["harness"] == {}
    assert not any(c["seat"] == "opposer" for c in rec["calls"])


def test_failing_candidate_is_recorded_not_hidden(world):
    bad = constructor_reply(1).replace("RULE_COUNT = 2", "RULE_COUNT = 9")
    rec = run(world, provider(cons=bad))
    assert rec["harness"]["A"] == "FAIL"


def test_paid_seat_refused_before_any_call(world):
    root, models, seats = world
    seats = {**seats, "constructor": ["or-deepseek"]}
    p = provider()
    with pytest.raises(eng.Refusal) as e:
        eng.run_round(eng.SEED_STATE, p, models, seats, root=root)
    assert e.value.code == "NO_PERMITTED_MODEL" and p.calls == 0
    assert not (root / "round_006").exists()


def test_paid_allowed_with_flag(world):
    root, models, seats = world
    seats = {**seats, "constructor": ["or-deepseek"]}
    rec = eng.run_round(eng.SEED_STATE, provider(), models, seats, allow_paid=True, root=root)
    assert rec["terminal"] == "COMPLETE"


def test_dry_run_sends_nothing(world):
    root = world[0]
    p = provider()
    rec = run(world, p, dry_run=True)
    assert rec["terminal"] == "DRY_RUN" and p.calls == 0
    assert (root / "round_006" / "01_constructor_prompt.md").is_file()


def test_harness_checked_operon_needs_a_pass(world):
    def add_operon(st):
        st["operons"].append({"id": "O9", "text": "a lemma", "scope": "s", "status": "harness_checked", "evidence": "e"})
    errs = eng.validate_state(yaml.safe_load(state_reply(7, add_operon).split("```yaml\n")[1].split("```")[0]),
                              7, SEED, harness_passed=False)
    assert any("harness_checked" in e for e in errs)
    ok = eng.validate_state(yaml.safe_load(state_reply(7, add_operon).split("```yaml\n")[1].split("```")[0]),
                            7, SEED, harness_passed=True)
    assert ok == []


def test_validator_rejects_bare_ids_and_too_many_antibodies():
    st = yaml.safe_load(yaml.safe_dump(SEED))
    st["round"] = 7
    st["antibodies"][0]["text"] = "AB027"
    assert any("bare identifier" in e for e in eng.validate_state(st, 7, SEED, False))
    st = yaml.safe_load(yaml.safe_dump(SEED))
    st["round"] = 7
    st["antibodies"] += [{"id": f"X{i}", "active": True, "text": f"full sentence check number {i}"} for i in range(3)]
    assert any("active antibodies" in e for e in eng.validate_state(st, 7, SEED, False))


def test_validator_rejects_missing_keys_and_wrong_round():
    assert eng.validate_state({"round": 7}, 7, SEED, False)
    st = yaml.safe_load(yaml.safe_dump(SEED))
    assert any("round must be" in e for e in eng.validate_state(st, 9, SEED, False))


def test_unfilled_placeholder_refused():
    with pytest.raises(eng.Refusal):
        eng.fill("hello {{MISSING}}", {})


def test_fill_does_not_resubstitute_inserted_text():
    assert eng.fill("{{A}}", {"A": "{{B}}", "B": "x"}) == "{{B}}"


def test_round_numbering_skips_existing(tmp_path):
    for n in (3, 5):
        (tmp_path / f"round_{n:03d}").mkdir()
    assert eng.next_round_number(tmp_path) == 6


def test_chain_two_rounds_uses_previous_next_round(world):
    root, models, seats = world
    p = provider(state=[state_reply(7)])
    r1 = eng.run_round(eng.SEED_STATE, p, models, seats, root=root)
    p2 = provider(state=[state_reply(8)])
    r2 = eng.run_round(root / "round_006" / "next_round.yaml", p2, models, seats, root=root)
    assert (r1["round"], r2["round"]) == (6, 7) and r2["terminal"] == "COMPLETE"
    assert eng.latest_state(root) == root / "round_007" / "next_round.yaml"


def test_roster_names_and_seats_resolve():
    models, seats = eng.load_roster()
    assert models["or-flint"].model == "recursive/flint-v1.1:free"
    assert all(models[k].cost == "free" for s in seats.values() for k in s)
    assert models["cohere-plus"].cost == "paid"


def test_receipt_hashes_match_files(world):
    root = world[0]
    rec = run(world, provider())
    d = root / "round_006"
    first = rec["calls"][0]
    assert first["reply_sha256"] == eng.sha256((d / "01_constructor_reply.md").read_bytes())
    assert json.loads((d / "round_receipt.json").read_text(encoding="utf-8"))["terminal"] == "COMPLETE"
