"""Regression checks for the tracked derivation layout contract."""

import unittest

from anomalon.omega_engine_operations.operations.dag.derivation_layout import LEGACY_REVISION, catalogue


BASE = {
    "01_pregenesis/README.md",
    "01_pregenesis/legacy/Old Packet.json",
    "08_spine/README.md",
    "08_succession/README.md",
}
REGISTRY = {
    "version": 1,
    "scope": "dag/derivations",
    "legacy_revision": LEGACY_REVISION,
    "folders": {
        "01_pregenesis": {"role": "stage", "title": "Pre-Genesis"},
        "08_spine": {"role": "stage", "title": "Spine"},
        "08_succession": {"role": "stage", "title": "Succession"},
    },
}


class DerivationLayoutTest(unittest.TestCase):
    def test_legacy_path_and_stage_families_count(self):
        layout = catalogue(BASE, BASE, REGISTRY)
        self.assertEqual(layout["top_level_folders"], 3)
        self.assertEqual(layout["totals"]["folders"], 4)
        self.assertEqual(layout["totals"]["file_types"], {"prose": 3, "record": 1})

    def test_equal_file_count_cannot_hide_a_rename(self):
        prior = BASE | {"01_pregenesis/der_01_primitive_difference.md"}
        current = BASE | {"01_pregenesis/der_01_local_refusal.md"}
        baseline = catalogue(prior, BASE, REGISTRY)
        actual = catalogue(current, BASE, baseline)
        self.assertEqual(actual["totals"]["files"], baseline["totals"]["files"])
        self.assertNotEqual(actual["totals"]["paths_sha256"], baseline["totals"]["paths_sha256"])

    def test_new_folder_must_be_declared_and_new_number_unused(self):
        paths = BASE | {"08_second_spine/README.md"}
        with self.assertRaisesRegex(ValueError, "Declare additions"):
            catalogue(paths, BASE, REGISTRY)
        folders = {**REGISTRY["folders"], "08_second_spine": {"role": "stage", "title": "New"}}
        with self.assertRaisesRegex(ValueError, "unused two-digit number"):
            catalogue(paths, BASE, {**REGISTRY, "folders": folders})

    def test_legacy_names_do_not_authorize_new_exceptions(self):
        for path in ("01_pregenesis/Mixed Case.md", "01_pregenesis/check.exe",
                     "01_pregenesis/con.md", "01_pregenesis/der_unknown.md",
                     "01_pregenesis/evidence/Unexpected.lean",
                     "01_pregenesis/evidence/new_lemma.lean"):
            with self.subTest(path=path), self.assertRaises(ValueError):
                catalogue(BASE | {path}, BASE, REGISTRY)
        with self.assertRaisesRegex(ValueError, "reviewed Git edition"):
            catalogue(BASE, BASE, {**REGISTRY, "legacy_revision": "HEAD"})

    def test_python_package_files_have_only_the_two_standard_exceptions(self):
        paths = BASE | {"01_pregenesis/coordinator/__init__.py",
                        "01_pregenesis/coordinator/__main__.py"}
        self.assertEqual(catalogue(paths, BASE, REGISTRY)["totals"]["files"], len(paths))
        for name in ("__other__.py", "__init__.exe", "__INIT__.py"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                catalogue(BASE | {"01_pregenesis/coordinator/" + name}, BASE, REGISTRY)
        with self.assertRaises(ValueError):
            catalogue(BASE | {"__init__.py"}, BASE, REGISTRY)

    def test_case_collision_in_a_retained_edition_fails(self):
        colliding = BASE | {"01_pregenesis/readme.md"}
        with self.assertRaisesRegex(ValueError, "path collision"):
            catalogue(colliding, colliding, REGISTRY)


if __name__ == "__main__":
    unittest.main()
