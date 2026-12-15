from hashlib import sha256
from pathlib import Path
import subprocess
import unittest

from . import check_dual_home_parity as parity


class StandalonePackages(unittest.TestCase):
    def test_registered_packages_match(self):
        self.assertGreaterEqual(parity.check(), 20)

    def test_crlf_checkout_preserves_replay_bytes(self):
        audit_axioms = (
            parity.HERE / "lean4/Ref_AuditMub6Axioms.lean"
            if parity.is_lean_flattened()
            else parity.HERE / "lean4/reference/MUB/AuditMub6Axioms.lean"
        )
        paths = [
            parity.HERE / "documentation/mub6/artifacts/quadratic_lift_coefficients_20261011.jsonl",
            parity.CODE / "rust/dita_witness.rs",
            parity.CODE / "tests/fixtures/cube_fibers_lean.tsv",
            audit_axioms,
            parity.HERE / "archive/source_manifest.tsv",
            parity.ROOT / "atlas/papers/006_quantum_mechanics_and_gravity/006_mub/documentation/mub6_classification/evidence/balls.tsv",
        ]
        for path in paths:
            relative = path.relative_to(parity.ROOT).as_posix()
            with self.subTest(path=relative):
                tracked = subprocess.run(
                    ["git", "ls-files", "--error-unmatch", relative],
                    cwd=parity.ROOT,
                    capture_output=True,
                )
                if tracked.returncode != 0:
                    self.assertTrue(path.is_file(), f"missing file: {relative}")
                    self.assertNotIn(b"\r\n", path.read_bytes())
                    continue
                index_entry = f":{relative}"
                stored = subprocess.check_output(["git", "cat-file", "blob", index_entry], cwd=parity.ROOT)
                checkout = subprocess.check_output(
                    ["git", "-c", "core.autocrlf=true", "cat-file", "--filters", index_entry],
                    cwd=parity.ROOT,
                )
                self.assertEqual(sha256(checkout).hexdigest(), sha256(stored).hexdigest())

    def test_pairing_uses_the_registered_compatibility_module(self):
        if parity.is_lean_flattened():
            modules = parity.lean_modules(["TwoCirculant"])
            self.assertIn("SzollosiLaurentPairing", modules)
            self.assertEqual(
                modules["SzollosiLaurentPairing"].relative_to(parity.LEAN),
                Path("Math/MUB/SzollosiLaurentPairing.lean"),
            )
        else:
            modules = parity.lean_modules(["MUB.TwoCirculant"])
            self.assertIn("MUB.SzollosiLaurentPairing", modules)
            self.assertEqual(
                modules["Tfqm.SzollosiLaurentPairing"].relative_to(parity.LEAN),
                Path("Compatibility/Tfqm/SzollosiLaurentPairing.lean"),
            )

    def test_all_crates_must_belong_to_the_default_test_run(self):
        project = parity.CODE
        names = ["omega_mub_math"]
        packages = [dict(name=name, id=name, license="Apache-2.0", source=None,
                         manifest_path=str(project / "Cargo.toml")) for name in names]
        graph = dict(packages=packages, workspace_members=names, workspace_default_members=names)
        self.assertEqual(parity.check_dependencies(graph, project), 1)
        for field in ("workspace_members", "workspace_default_members"):
            changed = {**graph, field: []}
            with self.assertRaisesRegex(ValueError, field):
                parity.check_dependencies(changed, project)

    def test_external_path_dependency_is_refused(self):
        project = parity.CODE
        foreign = dict(name="external", source=None, license="Apache-2.0",
                       manifest_path=str(parity.ROOT / "code/rust/Cargo.toml"))
        with self.assertRaisesRegex(ValueError, "invalid local dependency"):
            parity.check_dependencies({"packages": [foreign]}, project)

    def test_anti_stray_guard_rejects_unregistered_lean_files(self):
        if parity.is_lean_flattened():
            stray_paths = [
                parity.LEAN / "Math/MUB/__tmp_stray_guard_test__.lean",
                parity.HERE / "lean4/__tmp_stray_guard_test__.lean",
            ]
        else:
            stray_paths = [
                parity.LEAN / "Math/MUB/__tmp_stray_guard_test__.lean",
                parity.LEAN / "Math/MUB/reference/MUB/__tmp_stray_guard_test__.lean",
                parity.HERE / "lean4/MUB/__tmp_stray_guard_test__.lean",
            ]
        for stray in stray_paths:
            with self.subTest(stray=stray.relative_to(parity.ROOT).as_posix()):
                try:
                    stray.write_text("-- temporary stray guard test\n", encoding="utf-8")
                    with self.assertRaisesRegex(ValueError, "unregistered"):
                        parity.check()
                finally:
                    stray.unlink(missing_ok=True)
