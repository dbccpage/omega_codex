"""Retain exact-source finite Hermitian spectrum and bypass evidence."""
import hashlib
import json
import sys
from pathlib import Path

CONFIG = json.loads(r'''{"native":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/spectrum-bcc9fc-native-001","python":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/spectrum-bcc9fc-python-001","binding":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/binding-bcc9fc-001","mutations":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/spectrum-mutations-bcc9fc-001","journal":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/spectrum-mutation-journal-bcc9fc.json","native_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/spectrum-bcc9fc-driver.py","binding_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/binding-bcc9fc-driver.py","native_mutation_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/spectrum-native-mutation-bcc9fc.py"}''')
SOURCE, TREE = "bcc9fcc58ded1b48c2d320236e7c20e50537b4d8", "60eeee3df63e241b209dcf1c99ba3a25e9a34e68"
ROOT, DEST = Path.cwd().resolve(), Path(sys.argv[1]).resolve()
if DEST.exists() or DEST != ROOT / "omega_engine_operations/evidence/omega_campaign/finite_spectrum_native_001":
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
assert sum(p["executed"] for p in native["populations"]) == 320
assert sum(p["passed"] for p in native["populations"]) == 319
assert [n for p in native["populations"] for n in p["failing_tests"]] == ["every_canonical_omega_functional_contract_is_registered"]
retain(CONFIG["native"], "native", "native_driver")
python = read(Path(CONFIG["python"]) / "receipt.json")
assert python["status"] == "PASS" and python["pytest"]["counts"]["executed"] == 15
retain(CONFIG["python"], "python")
retain(CONFIG["binding"], "binding", "binding_driver")
for driver in ("native_driver", "binding_driver", "native_mutation_driver"):
    copy(CONFIG[driver], driver + ".py")

binding = Path(CONFIG["binding"])
audit, inventory = read(binding / "audit/receipt.json"), read(binding / "audit/inventory.json")
outcome = read(binding / "audit/native.stdout.log")
assert audit["status"] == "STATIC_INCOMPLETE"
assert outcome["audit"]["supplied_sources"] == 1422 and outcome["audit"]["supplied_bindings"] == 28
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
assert journal["state"] == "BYTE_IDENTICAL_RESTORATION_PASSED"
assert journal["native_killed"] == len(journal["cases"]) == 28
assert journal["survived"] == [] and set(journal["completed"]) == set(journal["cases"])
mutations = Path(CONFIG["mutations"])
for case in journal["cases"]:
    receipt = read(mutations / case / "receipt.json")
    assert receipt["status"] == "EXPECTED_BYPASS_REJECTED"
    assert receipt["populations"][0]["executed"] == receipt["populations"][0]["failed"] == 1
    retain(mutations / case, "mutations/" + case, "native_mutation_driver")
for case in ("baseline", "restored"):
    receipt = read(mutations / case / "receipt.json")
    assert receipt["status"] == ("UNMODIFIED_BASELINE_PASSED" if case == "baseline" else "BYTE_IDENTICAL_RESTORATION_PASSED")
    assert receipt["populations"][0]["passed"] == receipt["populations"][0]["executed"] == 262
    retain(mutations / case, "mutations/" + case, "native_mutation_driver")
copy(CONFIG["journal"], "mutations/journal.json")
copy(Path(__file__), "publish_receipts.py")
prepared["report.md"] = "# Bounded finite Hermitian spectrum checkpoint\n\nAuthorityEffect: None. Windows-only and offline.\n\nSource: bcc9fcc58ded1b48c2d320236e7c20e50537b4d8; tree 60eeee3df63e241b209dcf1c99ba3a25e9a34e68.\n\nThe complete owning-package run executed 320 cases: 319 passed. The remaining\ndistinguishability and transport declarations fail the sole registry gate.\nAll 262 library tests, 15 documentation witnesses, 15 Python cases and\nall-target Clippy passed. An earlier 36150f3d458311fa227176f3c887563eb5f7d0e5\ncheckpoint had 319 cases; it is not relabelled as this revised source.\nThe follow-up separates nonfinite solver input from residual/orthonormality\narithmetic failure and adds a decisive numerical-stage witness.\n\nTwenty-eight native bypasses failed completed named tests. The isolated\nworktree baseline and byte-identical restoration passed all 262 library cases.\nProducer exit codes, binaries, commands, exact source anchors and output bytes\nare retained. Setup failures, skips and zero-test runs receive no credit.\n\nThe evaluator requires an explicit bounded dimension/iteration/tolerance policy\nand finite exactly Hermitian input in its floating representation. It checks\nboth triangles, scaled eigenpair residuals and pairwise orthonormality; retains\nthe original matrix, policy, sorted eigenvectors/levels and all adjacent spacings;\nand refuses nonconvergence, scaling loss or unrepresentable output. A singleton\nhas no spacing. Degeneracy is retained rather than skipped to claim a positive\ngap. Six fixtures have independent exact characteristic-polynomial/diagonal\noracles. These diagnostics are not exact root or rounding-error certificates,\nphysical-state admission, primary scores or workload verdicts.\n\nThe two existing mathematical declarations remain unchanged ShapeOnly inputs.\nThe complete-input audit counts 1,422 Rust sources: 28 reviewed pairs, no findings\non those pairs, and 1,394 unbound sources. Overall status is STATIC_INCOMPLETE.\nThe large input is digest-bound and reconstructible rather than duplicated.\nThe former flag-style binding-driver invocation was rejected before creating\noutput; the retained successful observer uses its required positional arguments.\n\nThe legacy operation-order diagnostic is not spectral spacing and remains\nunchanged, as does its separate transport-amplitude API. The functional-boundary\ncorpus still differs in lifecycle, doctrine and dependency closure; all 254\nunreconciled projections remain explicit. Full M1-M5 implementation, actor/council\nenforcement, native acceptance workloads and migration remain required.\nNo Linux, live-provider, arbitrary-code-sandbox or campaign-completion claim.\n".encode()
index = {"schema": "omega.finite-spectrum-native.custody.v1", "authority_effect": "None",
         "sources": [{"commit": SOURCE, "tree": TREE}], "runs": runs, "excluded_inputs": excluded,
         "files": [{"path": k, "bytes": len(v), "sha256": sha(v)} for k, v in sorted(prepared.items())]}
DEST.mkdir(parents=True)
for name, raw in prepared.items():
    destination = DEST / name
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(raw)
(DEST / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"files": len(prepared), "bytes": sum(map(len, prepared.values()))}))
