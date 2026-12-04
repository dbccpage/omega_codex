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


    def test_external_path_dependency_is_refused(self):
        project = parity.HERE / "code/rust"
        foreign = dict(name="external", source=None, license="Apache-2.0",
                       manifest_path=str(parity.ROOT / "code/rust/Cargo.toml"))
        with self.assertRaisesRegex(ValueError, "invalid local dependency"):
            parity.check_dependencies({"packages": [foreign]}, project)
