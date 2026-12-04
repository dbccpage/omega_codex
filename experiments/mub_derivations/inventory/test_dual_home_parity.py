from pathlib import Path
import unittest

from . import check_dual_home_parity as parity


class StandalonePackages(unittest.TestCase):
    def test_registered_packages_match(self):
        self.assertGreaterEqual(parity.check(), 20)

    def test_pairing_uses_the_registered_compatibility_module(self):
        modules = parity.lean_modules(["MUB.TwoCirculant"])
        self.assertIn("MUB.SzollosiLaurentPairing", modules)
        self.assertEqual(modules["Tfqm.SzollosiLaurentPairing"].relative_to(parity.LEAN),
                         Path("Compatibility/Tfqm/SzollosiLaurentPairing.lean"))

    def test_all_crates_must_belong_to_the_default_test_run(self):
        project = parity.HERE / "code/rust"
        names = ["mub_math", "mub_n6_cover", "omega-comparison"]
        packages = [dict(name=name, id=name, license="Apache-2.0", source=None,
                         manifest_path=str(project / name / "Cargo.toml")) for name in names]
        graph = dict(packages=packages, workspace_members=names, workspace_default_members=names)
        self.assertEqual(parity.check_dependencies(graph, project), 3)
        for field in ("workspace_members", "workspace_default_members"):
            for missing in names:
                with self.subTest(field=field, missing=missing):
                    changed = {**graph, field: [name for name in names if name != missing]}
                    with self.assertRaisesRegex(ValueError, field):
                        parity.check_dependencies(changed, project)

    def test_external_path_dependency_is_refused(self):
        project = parity.HERE / "code/rust"
        foreign = dict(name="external", source=None, license="Apache-2.0",
                       manifest_path=str(parity.ROOT / "code/rust/Cargo.toml"))
        with self.assertRaisesRegex(ValueError, "invalid local dependency"):
            parity.check_dependencies({"packages": [foreign]}, project)
