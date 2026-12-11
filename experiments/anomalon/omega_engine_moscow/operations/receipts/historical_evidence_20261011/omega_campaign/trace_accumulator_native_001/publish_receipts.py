"""Retain exact-source state admission, trace-distance and bypass evidence."""
import hashlib
import json
import sys
from pathlib import Path

CONFIG = json.loads(r'''{"native":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/state-accumulator-4ff77c-native-001","python":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/state-accumulator-4ff77c-python-001","binding":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/state-accumulator-4ff77c-binding-001","mutations":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/state-accumulator-mutations-4ff77c-001","journal":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/state-accumulator-mutations-4ff77c-001/journal.json","native_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/state-accumulator-4ff77c-driver.py","binding_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/binding-4ff77c-driver.py","native_mutation_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/state-accumulator-native-mutation-4ff77c.py"}''')
SOURCE, TREE = "4ff77c231d3b98987e39717a4f224cf883d2e3e9", "88c3a711c22d7d86236be2dedc0aeeb19e62d2d1"
ROOT, DEST = Path.cwd().resolve(), Path(sys.argv[1]).resolve()
if DEST.exists() or DEST != ROOT / "omega_engine_operations/evidence/omega_campaign/trace_accumulator_native_001":
    raise SystemExit("NEW_SCOPED_CAPSULE_REQUIRED")
prepared, runs = {}, []


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def copy(path, relative):
    name = Path(relative).as_posix()
    assert name not in prepared and (DEST / name).resolve().is_relative_to(DEST)
    prepared[name] = Path(path).read_bytes()


def retain(directory, prefix, driver=None):
    directory = Path(directory)
    receipt = read(directory / "receipt.json")
    assert receipt["source_commit"] == SOURCE and receipt["source_tree"] == TREE
    assert receipt["authority_effect"] == "None"
    if driver:
        assert receipt["runner_sha256"] == sha(Path(CONFIG[driver]).read_bytes())
    runs.append({"path": prefix, "source_commit": SOURCE, "source_tree": TREE,
                 "driver": driver + ".py" if driver else None, "status": receipt["status"]})
    copy(directory / "receipt.json", prefix + "/receipt.json")
    for command in receipt["commands"]:
        assert command["failure"] is None
        for stream in ("stdout", "stderr"):
            name = command["name"] + "." + stream + ".log"
            assert sha((directory / name).read_bytes()) == command[stream + "_sha256"]
            copy(directory / name, prefix + "/" + name)
    for name in ("pytest.junit.xml", "pytest.session.json"):
        if (directory / name).is_file():
            copy(directory / name, prefix + "/" + name)


native = read(Path(CONFIG["native"]) / "receipt.json")
assert native["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
assert sum(p["executed"] for p in native["populations"]) == 346
assert sum(p["passed"] for p in native["populations"]) == 345
assert [n for p in native["populations"] for n in p["failing_tests"]] == ["every_canonical_omega_functional_contract_is_registered"]
retain(CONFIG["native"], "native", "native_driver")
python = read(Path(CONFIG["python"]) / "receipt.json")
assert python["status"] == "PASS" and python["pytest"]["counts"]["executed"] == 11
retain(CONFIG["python"], "python")
retain(CONFIG["binding"], "binding", "binding_driver")
for driver in ("native_driver", "binding_driver", "native_mutation_driver"):
    copy(CONFIG[driver], driver + ".py")

binding = Path(CONFIG["binding"])
audit, inventory = read(binding / "audit/receipt.json"), read(binding / "audit/inventory.json")
outcome = read(binding / "audit/native.stdout.log")
assert audit["status"] == "STATIC_INCOMPLETE"
assert outcome["audit"]["supplied_sources"] == 1423 and outcome["audit"]["supplied_bindings"] == 29
assert audit["finding_counts"]["UNBOUND_SOURCE"] == 1394
owned = {row[k] for row in outcome["audit"]["checked_bindings"] for k in ("document", "source")}
assert not [f for f in outcome["audit"]["findings"] if f["path"] in owned]
for stream in ("stdout", "stderr"):
    assert sha((binding / ("audit/native." + stream + ".log")).read_bytes()) == audit[stream + "_sha256"]
for name in ("receipt.json", "inventory.json", "native.stdout.log", "native.stderr.log"):
    copy(binding / "audit" / name, "binding/audit/" + name)
excluded_raw = (binding / "audit/native.stdin.json").read_bytes()
assert sha(excluded_raw) == audit["input_sha256"] == inventory["input_sha256"]
excluded = [{"path": "binding/audit/native.stdin.json", "bytes": len(excluded_raw), "sha256": sha(excluded_raw),
             "disposition": "RECONSTRUCT_FROM_PINNED_GIT_OBJECTS_AND_RETAINED_INVENTORY"}]

journal = read(Path(CONFIG["journal"]))
assert journal["status"] == "BYTE_IDENTICAL_RESTORATION_PASSED"
assert len(journal["cases"]) == 10
assert len({case["name"] for case in journal["cases"]}) == 10
assert journal["setup_failures"] == [] and journal["restoration_failures"] == []
mutations = Path(CONFIG["mutations"])
for case in journal["cases"]:
    assert case["restored_clean"] and case["restored_sha256"] == journal["original_sha256"]
    assert case["receipt_status"] == "EXPECTED_BYPASS_REJECTED" and case["producer_exit_code"] == 0
    receipt = read(mutations / case["name"] / "receipt.json")
    assert receipt["status"] == "EXPECTED_BYPASS_REJECTED"
    assert receipt["populations"][0]["executed"] == receipt["populations"][0]["failed"] == 1
    retain(mutations / case["name"], "mutations/" + case["name"], "native_mutation_driver")
for case in ("baseline", "restored"):
    receipt = read(mutations / case / "receipt.json")
    assert receipt["status"] == ("UNMODIFIED_BASELINE_PASSED" if case == "baseline" else "BYTE_IDENTICAL_RESTORATION_PASSED")
    assert receipt["populations"][0]["passed"] == receipt["populations"][0]["executed"] == 285
    retain(mutations / case, "mutations/" + case, "native_mutation_driver")
copy(CONFIG["journal"], "mutations/journal.json")
# Scope proof: admission and result construction remain byte-identical.
# The same arithmetic body moved into a private helper, with one input rename.
import subprocess, textwrap
source_path = "omega_engine/crates_rs/omega_functional/src/distinguishability.rs"
old_source = subprocess.check_output(["git", "cat-file", "blob", "47384592e5039935d4de1e764cc45d26d4a42335:" + source_path], cwd=ROOT).decode("utf-8")
new_source = subprocess.check_output(["git", "cat-file", "blob", SOURCE + ":" + source_path], cwd=ROOT).decode("utf-8")
old_start = old_source.index("        let mut contributions = Vec::with_capacity(difference.eigenvalues().len());")
old_end = old_source.index("        Ok(TraceDistanceDiagnostic {", old_start)
new_start = new_source.index("        let (contributions, sum) = checked_trace_contributions(difference.eigenvalues())?;")
new_end = new_source.index("        Ok(TraceDistanceDiagnostic {", new_start)
assert old_source[:old_start] == new_source[:new_start]
old_tail = old_source[old_end:old_source.index("#[cfg(test)]")].rstrip()
new_tail = new_source[new_end:new_source.index("// This private arithmetic kernel")].rstrip()
assert old_tail == new_tail
helper_start = new_source.index("fn checked_trace_contributions(")
helper_body = new_source.index("\n", helper_start) + 1
helper_end = new_source.index("    Ok((contributions, sum))", helper_body)
expected_body = textwrap.dedent(old_source[old_start:old_end]).replace("difference.eigenvalues()", "values")
assert expected_body == textwrap.dedent(new_source[helper_body:helper_end])
proof = {
    "schema": "omega.trace-accumulator.extraction-scope.v1", "authority_effect": "None",
    "baseline_commit": "47384592e5039935d4de1e764cc45d26d4a42335", "source_commit": SOURCE,
    "path": source_path, "baseline_source_sha256": sha(old_source.encode()),
    "source_sha256": sha(new_source.encode()), "unchanged_admission_prefix_sha256": sha(old_source[:old_start].encode()),
    "unchanged_result_construction_sha256": sha(old_tail.encode()),
    "normalized_arithmetic_body_sha256": sha(expected_body.encode()),
    "input_rename": ["difference.eigenvalues()", "values"],
    "new_dispatch": new_source[new_start:new_end],
    "nonclaim": "Textual extraction scope, not complete semantic verification or relabelling of earlier mutation receipts."
}
prepared["extraction_scope.json"] = (json.dumps(proof, indent=2, sort_keys=True) + "\n").encode()
copy(Path(__file__), "publish_receipts.py")
prepared["report.md"] = "# Checked trace-distance accumulator follow-up\n\nAuthorityEffect: None. Windows-only, offline, affected verification.\n\nTested source: 4ff77c231d3b98987e39717a4f224cf883d2e3e9.\nTree: 88c3a711c22d7d86236be2dedc0aeeb19e62d2d1.\nThis follow-up closes the previously unexercised DistanceArithmetic guard by\nextracting the actual calculation into a private helper. It does not forge a\ndensity admission or a spectral certificate to force a public API path.\n\nThree finite f64::MAX values overflow the sum of their half-absolute values.\nNonfinite inputs are also refused. A separate positive arithmetic fixture\nretains three quarter-ULP contributions that naive addition rounds away;\nthe compensated total is the next f64 above one. Python Fraction independently\nderives that rounded expectation. These helper inputs are not claimed to be\nvalid density-matrix differences.\n\nThe complete owning-package run executed 346 cases: 345 passed. All 285 library\ncases, 18 documentation witnesses, 11 Python migration/custody cases and\nall-target Clippy passed. The transport declaration remains the sole registry\nfailure. No prior test source is relabelled as the follow-up.\n\nTen affected native mutations each failed one completed named test, including\nthe arithmetic guard, compensation, real dispatcher, all contributions,\nhalf/absolute factors, underflow and unclamped output. The isolated baseline\nand byte-identical restoration each passed 285 library tests. Producer commands,\ntool/binary identities, raw bytes and original/applied/restored hashes are retained.\n\nextraction_scope.json proves byte-identical admission and result-construction\nblocks and the exact moved arithmetic body, apart from indentation and its input\nname. It does not assert general equivalence or grant new credit to the earlier\n31 mutation receipts, which remain at source 88078c00be1efaf92d34c6cb1767dd1d02d311eb.\n\nThe full-input audit still has 1,423 Rust sources, 29 reviewed bindings and\n1,394 unbound sources, with no findings on reviewed pairs. Overall status\nremains STATIC_INCOMPLETE. The 78 reviewed / 253 unreconciled projection corpus\nis unchanged. Other ownership, schema, council, measurement and migration\ndefects remain explicit.\n\nNext: reconcile and implement real finite transport behavior and replace its\nvacuous tests, then continue all M1-M5 native integration and migration work.\nNo campaign-completion, exact rounding enclosure, physical-state, primary-score,\nactor, workload, arbitrary-code sandbox, Linux or live-provider claim.\n".encode()

index = {"schema": "omega.trace-accumulator-native.custody.v1", "authority_effect": "None",
         "sources": [{"commit": SOURCE, "tree": TREE}], "runs": runs, "excluded_inputs": excluded,
         "files": [{"path": k, "bytes": len(v), "sha256": sha(v)} for k, v in sorted(prepared.items())]}
DEST.mkdir(parents=True)
for name, raw in prepared.items():
    destination = DEST / name
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(raw)
(DEST / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"files": len(prepared), "bytes": sum(map(len, prepared.values()))}))
