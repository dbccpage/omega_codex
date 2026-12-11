"""Regression controls for audit claims about the Cosmos Lean package."""
import csv
import hashlib
import json
import os
import re
import subprocess
import tempfile
import tomllib
import unittest
from pathlib import Path
from unittest.mock import patch

from audit_lean_sources import (
    PACKAGE,
    FLAT_MATH_DUPLICATE_ROOTS,
    IMPORT,
    MATH_DUPLICATE_HOME_ROOTS,
    before_quantum_placement,
    normalized_math_body_sha256,
    check_lake_roots,
    check_mub_source_map,
    check_nested_sources,
    check_research_spine,
    check_review_inputs,
    check_source_walk,
    checkpoint_sources,
    current_checkpoint_path,
    lake_builds_module,
    lake_glob_matches,
    lake_sources,
    module_name,
    scoped_sources,
    verify_upstream,
    without_comments,
)


class CosmosAuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.manifest = json.loads((PACKAGE / "flat_sources.json").read_bytes())
        cls.graph_path = PACKAGE / cls.manifest["graph"]

    def test_quantum_library_preserves_the_public_gleason_module(self):
        module = "GleasonRationalPlane"
        former = module + ".lean"
        relative = "Sciences/Physics/Quantum/" + former
        location = PACKAGE / relative
        config = (PACKAGE / "lakefile.toml").read_bytes()
        libraries = tomllib.loads(config.decode())["lean_lib"]
        owners = [lib for lib in libraries if lake_builds_module(lib, module)]
        self.assertEqual([lib["name"] for lib in owners], ["QuantumPhysics"])
        self.assertEqual(lake_sources(PACKAGE, owners)[module], location)
        self.assertEqual(module_name(relative), module)
        self.assertEqual(current_checkpoint_path(former), relative)
        binding = self.manifest["files"]["spine/sources/lean4/Tfqm/" + former]
        self.assertEqual(hashlib.sha256(location.read_bytes()).hexdigest(), binding["flat_sha256"])
        self.assertFalse((PACKAGE / former).exists())

    def test_spine_aggregate_still_builds_every_recorded_root(self):
        config = (PACKAGE / "lakefile.toml").read_bytes()
        libraries = tomllib.loads(config.decode())["lean_lib"]
        aggregate = next(lib for lib in libraries if lib["name"] == "SpineReferences")
        self.assertEqual(aggregate["defaultFacets"], ["extraDep"])
        self.assertEqual(aggregate["needs"], ["SpineReferenceModules", "+GleasonRationalPlane", "GleasonSpheres", "GleasonContinuum"])
        old = tomllib.loads(before_quantum_placement(config).decode())["lean_lib"]
        old_spine = next(lib for lib in old if lib["name"] == "SpineReferences")
        new_spine = next(lib for lib in libraries if lib["name"] == "SpineReferenceModules")
        spheres = next(lib for lib in libraries if lib["name"] == "GleasonSpheres")
        continuum = next(lib for lib in libraries if lib["name"] == "GleasonContinuum")
        self.assertEqual(len(old_spine["roots"]), 437)
        self.assertEqual(set(old_spine["roots"]), {
            *new_spine["roots"], "GleasonRationalPlane", *spheres["roots"], *continuum["roots"],
            *FLAT_MATH_DUPLICATE_ROOTS,
        })
        with self.assertRaisesRegex(ValueError, "SpineReferences"):
            before_quantum_placement(config.replace(
                b'"SpineReferenceModules", "+GleasonRationalPlane"', b'"SpineReferenceModules"'
            ))

    def test_mathlib_gleason_imports_resolve_to_one_original_proof_in_both_packages(self):
        repository = PACKAGE.parents[1]
        readout = repository / "lean4/TfqmBornReadout"
        homes = {
            "GleasonRealSphere": ("GleasonSpheres", "Math/QuantumInfo"),
            "GleasonComplexSphere": ("GleasonSpheres", "Math/QuantumInfo"),
            "GleasonContinuumShadow": ("GleasonContinuum", "Sciences/Physics/Quantum"),
            "GleasonContinuumDevelopment": ("GleasonContinuum", "Sciences/Physics/Quantum"),
        }
        for project in (PACKAGE, readout):
            config = tomllib.loads((project / "lakefile.toml").read_text())
            for module, (library, source_root) in homes.items():
                with self.subTest(project=project, module=module):
                    filename = module + ".lean"
                    physical = source_root + "/" + filename
                    owners = [lib for lib in config["lean_lib"] if lake_builds_module(lib, module)]
                    self.assertEqual([lib["name"] for lib in owners], [library])
                    location = lake_sources(project, owners)[module].resolve()
                    self.assertEqual(location, PACKAGE / physical)
                    self.assertEqual(module_name(physical), module)
                    self.assertEqual(current_checkpoint_path(filename), physical)
                    self.assertEqual(current_checkpoint_path("fm/lean/" + filename), "fm/lean/" + physical)
                    binding = self.manifest["files"]["spine/sources/lean4/" + filename]
                    digest = hashlib.sha256(location.read_bytes()).hexdigest()
                    self.assertEqual(digest, binding["original_sha256"])
                    self.assertEqual(digest, binding["flat_sha256"])
                    self.assertFalse((PACKAGE / filename).exists())
                    self.assertFalse((repository / "lean4" / filename).exists())

    def test_born_readout_reaches_all_reviewed_sources(self):
        repository = PACKAGE.parents[1]
        project = repository / "lean4/TfqmBornReadout"
        config = tomllib.loads((project / "lakefile.toml").read_text())
        libraries = {lib["name"]: lib for lib in config["lean_lib"]}
        default_roots = {root for name in config["defaultTargets"] for root in libraries[name]["roots"]}
        historical = "lean4/TfqmBornReadout/lakefile.toml#TFQMBornReadout"
        with (PACKAGE / "SourceTaxonomy.tsv").open(encoding="utf-8", newline="") as source:
            reviewed = {Path(row["source"]).stem for row in csv.DictReader(source, delimiter="\t")
                        if historical in row["source_lake_targets"].split(",")}
        self.assertLessEqual(reviewed, default_roots)
        named_roots = set(libraries["TFQMBornReadout"]["roots"])
        self.assertEqual(reviewed - named_roots, {"GleasonRealSphere", "GleasonComplexSphere"})
        self.assertIn("GleasonGaussianBridge", named_roots)
        owners = lake_sources(project, config["lean_lib"])
        for module, dependency in (("GleasonGaussianBridge", "GleasonComplexSphere"),
                                   ("GleasonComplexSphere", "GleasonRealSphere")):
            self.assertIn("import " + dependency, without_comments(owners[module].read_text()).splitlines())

    def test_continuum_imports_use_the_pinned_born_readout_project(self):
        repository = PACKAGE.parents[1]
        project = repository / "lean4/TfqmBornReadout"
        config = tomllib.loads((project / "lakefile.toml").read_text())
        self.assertNotIn("GleasonContinuum", config["defaultTargets"])
        self.assertEqual(scoped_sources(PACKAGE, ["QuantumPhysics"]),
                         {"fm/lean/Sciences/Physics/Quantum/GleasonRationalPlane.lean"})
        owners = lake_sources(project, config["lean_lib"])
        expected = scoped_sources(project, config["defaultTargets"])
        for module in ("GleasonContinuumShadow", "GleasonContinuumDevelopment"):
            source = owners[module].resolve().relative_to(repository).as_posix()
            self.assertNotIn(source, expected)
            expected.add(source)
            self.assertEqual(scoped_sources(project, ["+" + module]), expected)
        self.assertEqual(scoped_sources(project, ["GleasonContinuum"]), expected)

    def test_standalone_math_keeps_its_quantum_info_module_names(self):
        math = PACKAGE / "Math"
        config = (math / "lakefile.lean").read_text()
        library = config.split("lean_lib quantum_info where", 1)[1].split("lean_lib ", 1)[0]
        globs = re.findall(r"`(QuantumInfo(?:\.(?:\w+|\+|\*))*)", library)
        spheres = {"QuantumInfo.GleasonRealSphere", "QuantumInfo.GleasonComplexSphere"}
        for source in (math / "QuantumInfo").rglob("*.lean"):
            module = ".".join(source.relative_to(math).with_suffix("").parts)
            with self.subTest(module=module):
                self.assertEqual(any(lake_glob_matches(glob, module) for glob in globs), module not in spheres)

    def test_checkpoint_rejects_a_second_flat_measurement_source(self):
        former = "GleasonRationalPlane.lean"
        with tempfile.TemporaryDirectory() as tmp:
            package = Path(tmp)
            source = package / current_checkpoint_path(former)
            source.parent.mkdir(parents=True)
            source.write_text("theorem main : True := trivial\n")
            (package / "lakefile.toml").write_text(
                '[[lean_lib]]\nname = "QuantumPhysics"\nsrcDir = "Sciences/Physics/Quantum"\n'
                'roots = ["GleasonRationalPlane"]\n'
            )
            recorded = {source.relative_to(package).as_posix(): former}
            self.assertEqual(checkpoint_sources(package, recorded), {former: source})
            for shadow in (source.read_text(), "theorem divergent : True := trivial\n"):
                (package / former).write_text(shadow)
                with self.assertRaisesRegex(ValueError, "Multiple FM sources for GleasonRationalPlane"):
                    checkpoint_sources(package, recorded)

    def test_root_and_checkpoint_share_the_reviewed_cayley_sources(self):
        root = PACKAGE.parents[1]
        moves = json.loads((root / "dag/derivations/lean_receipt_relocations.json").read_bytes())
        for name, checkpoint_path in (("CayleyStep", "CayleyStep.lean"),
                                      ("QiMatrixCayley", "PhaseKernels/QiMatrixCayley.lean")):
            module = "PhaseKernels." + name
            old_root = "lean4/PhaseKernels/" + name + ".lean"
            canonical = "fm/lean/Math/PhaseKernels/" + name + ".lean"
            with self.subTest(module=module):
                for old in (old_root, "fm/lean/" + checkpoint_path):
                    self.assertEqual(moves[old], canonical)
                    self.assertFalse((root / old).exists(), old)
                if name == "QiMatrixCayley":
                    self.assertEqual(moves["fm/lean/QiMatrixCayley.lean"], canonical)
                    self.assertFalse((PACKAGE / "QiMatrixCayley.lean").exists())
                    self.assertFalse((PACKAGE / "ImportAliases" / checkpoint_path).exists())
                for package in (root, PACKAGE):
                    libs = tomllib.loads((package / "lakefile.toml").read_text())["lean_lib"]
                    owners = [lib for lib in libs if lake_builds_module(lib, module)]
                    self.assertEqual(len(owners), 1)
                    self.assertEqual(lake_sources(package, owners)[module], root / canonical)

    def test_u1_target_builds_every_registered_proof(self):
        config = (PACKAGE / "lakefile.toml").read_text(encoding="utf-8")
        target = 'name = "U1ContactChecks"'
        with tempfile.TemporaryDirectory() as tmp:
            package = Path(tmp)
            for field, error in [('globs = ["ContactHandoff"]', "globs in U1ContactChecks omit"),
                                 ('defaultFacets = []', "must include leanArts")]:
                with self.subTest(field=field):
                    (package / "lakefile.toml").write_text(config.replace(target, target + "\n" + field))
                    with self.assertRaisesRegex(ValueError, error):
                        check_lake_roots(package, self.manifest)

    def test_foundation_imports_resolve_beside_the_entry_point(self):
        entry = PACKAGE / "U1/RelationFoundations.lean"
        imports = [line.split()[1] for line in entry.read_text(encoding="utf-8").splitlines()
                   if line.startswith("import ")]
        self.assertCountEqual(imports, ["PrimDiff", "PrimitiveCore", "DerivationBasic", "DiffInterface"])
        config = (PACKAGE / "lakefile.toml").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            package = Path(tmp)
            misplaced = config.replace('  "PrimDiff", "PrimitiveCore",', '  "PrimitiveCore",')
            misplaced = misplaced.replace('  "AttestationControls",', '  "AttestationControls", "PrimDiff",')
            (package / "lakefile.toml").write_text(misplaced, encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "U1 foundation|U1 package roots"):
                check_lake_roots(package, self.manifest)

    def test_standalone_targets_build_their_published_imports(self):
        aliases = self.manifest["u1_import_aliases"]
        sources = {name: f"fm/lean/U1/{name}.lean" for name in aliases}
        prototype = {sources["GenesisPrototype"]}
        foundations = scoped_sources(PACKAGE, ["GenesisFoundations"])
        prototype_sources = scoped_sources(PACKAGE, ["GenesisPrototype"])
        for name in ("ComputationDescent", "EncounterAlignment", "EncounterCollision",
                     "PartialObservation", "ReciprocalHandoff"):
            self.assertIn(f"fm/lean/U1/{name}.lean", foundations)
        self.assertEqual(foundations.intersection(sources.values()), set(sources.values()) - prototype)
        self.assertEqual(prototype_sources.intersection(sources.values()), prototype)
        self.assertIn("fm/lean/U1/FourStartingPoints.lean", prototype_sources)
        self.assertEqual(scoped_sources(PACKAGE, ["LegacyU1Imports"]), foundations | prototype_sources)

        config = (PACKAGE / "lakefile.toml").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            package = Path(tmp)
            for old, new in [('defaultFacets = ["extraDep"]', 'defaultFacets = ["leanArts"]'),
                             ('needs = ["GenesisFoundations", "GenesisPrototype"]', 'needs = ["GenesisFoundations"]')]:
                with self.subTest(old=old):
                    (package / "lakefile.toml").write_text(config.replace(old, new), encoding="utf-8")
                    with self.assertRaisesRegex(ValueError, "must build both published libraries"):
                        check_lake_roots(package, self.manifest)

    def test_u0_inventory_requires_its_registered_sources(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            package = repo / "fm" / "lean"
            study = package / "U0" / "Study.lean"
            study.parent.mkdir(parents=True)
            lakefile = repo / "lakefile.toml"
            config = '[[lean_lib]]\nname = "U0Studies"\nsrcDir = "fm/lean/U0"\nroots = ["Study"]\n'
            lakefile.write_text(config)
            with self.assertRaisesRegex(ValueError, "Study.lean"):
                check_nested_sources(package)
            study.touch()
            check_nested_sources(package)
            for extra, error in (
                ('globs = []\n', "U0Studies cannot build its public import Study"),
                ('[[lean_lib]]\nname = "Shadow"\nroots = ["Study"]\n', "Multiple Lake registrations for Study"),
                ('[[lean_lib]]\nname = "U0Studies"\nroots = []\n', "Multiple Lake libraries named U0Studies"),
            ):
                with self.subTest(extra=extra):
                    lakefile.write_text(config + extra)
                    with self.assertRaisesRegex(ValueError, error):
                        check_nested_sources(package)
            lakefile.write_text(config)
            study.with_name("Unregistered.lean").touch()
            with self.assertRaisesRegex(ValueError, "Unregistered.lean"):
                check_nested_sources(package)

    def test_only_registered_mub_modules_may_be_nested(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            package = repo / "fm" / "lean"
            source = package / "Math" / "MUB" / "Example.lean"
            source.parent.mkdir(parents=True)
            (repo / "lakefile.toml").write_text(
                '[[lean_lib]]\nname = "MUB"\nsrcDir = "fm/lean/Math"\nroots = ["MUB.Example"]\n'
            )
            with self.assertRaisesRegex(ValueError, "Example.lean"):
                check_nested_sources(package)
            source.touch()
            check_nested_sources(package)
            for path in (source.with_name("Unregistered.lean"), package / "stray" / source.name):
                with self.subTest(path=path):
                    path.parent.mkdir(exist_ok=True)
                    path.touch()
                    with self.assertRaisesRegex(ValueError, "Unexpected nested source"):
                        check_nested_sources(package)
                    path.unlink()

    def test_mub_full_bridge_uses_its_own_root_and_the_registered_shared_source(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            package = repo / "fm/lean"
            shared = package / "Math/MUB/Example.lean"
            shared.parent.mkdir(parents=True)
            shared.touch()
            (repo / "lakefile.toml").write_text(
                '[[lean_lib]]\nname = "MUB"\nsrcDir = "fm/lean/Math"\nroots = ["MUB.Example"]\n'
            )
            bridge = package / "Math/MUB"
            local = bridge / "MubBridge.lean"
            local.parent.mkdir(parents=True, exist_ok=True)
            local.touch()
            manifest = bridge / "lakefile.toml"
            config = ('[[lean_lib]]\nname = "MUBFullBridge"\nroots = ["MubBridge"]\n'
                      '[[lean_lib]]\nname = "MUBCore"\nsrcDir = ".."\nroots = ["MUB.Example"]\n')
            manifest.write_text(config)
            check_nested_sources(package)
            manifest.write_text(config.replace('srcDir = ".."', 'srcDir = "."'))
            with self.assertRaisesRegex(ValueError, "must reuse the registered source for MUB.Example"):
                check_nested_sources(package)
            manifest.write_text(config)
            local.with_name("Unregistered.lean").touch()
            with self.assertRaisesRegex(ValueError, "Unexpected nested source"):
                check_nested_sources(package)

    def test_isolated_mub_sources_must_match_their_own_lake_roots(self):
        with tempfile.TemporaryDirectory() as tmp:
            package = Path(tmp) / "fm/lean"
            isolated = package / "Math/MUB"
            isolated.mkdir(parents=True)
            (isolated / "lakefile.toml").write_text('[[lean_lib]]\nname = "Example"\n')
            with self.assertRaisesRegex(ValueError, "Example.lean"):
                check_nested_sources(package)
            (isolated / "Example.lean").touch()
            check_nested_sources(package)
            extra = isolated / "Extra.lean"
            extra.touch()
            with self.assertRaisesRegex(ValueError, "Extra.lean"):
                check_nested_sources(package)
            extra.unlink()
            stray = package / "MUBN6Full" / "Example.lean"
            stray.parent.mkdir(parents=True)
            stray.touch()
            with self.assertRaisesRegex(ValueError, "MUBN6Full/Example.lean"):
                check_nested_sources(package)

    def test_isolated_root_must_be_buildable_in_its_own_library(self):
        with tempfile.TemporaryDirectory() as tmp:
            package = Path(tmp) / "fm/lean"
            isolated = package / "Math/MUB"
            isolated.mkdir(parents=True)
            (isolated / "Example.lean").touch()
            manifest = isolated / "lakefile.toml"
            manifest.write_text('[[lean_lib]]\nname = "Example"\nglobs = []\n')
            with self.assertRaisesRegex(ValueError, "cannot build its declared root Example"):
                check_nested_sources(package)
            manifest.write_text('[[lean_lib]]\nname = "Example"\n')
            check_nested_sources(package)
            manifest.write_text('srcDir = "Sources"\n[[lean_lib]]\nname = "Example"\n')
            with self.assertRaisesRegex(ValueError, "misplaced Mathlib MUB source"):
                check_nested_sources(package)
            (isolated / "Sources").mkdir()
            (isolated / "Example.lean").rename(isolated / "Sources/Example.lean")
            with self.assertRaisesRegex(ValueError, "misplaced Mathlib MUB source"):
                check_nested_sources(package)

    def test_core_library_globs_cannot_claim_a_nested_mathlib_source(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            package = root / "fm/lean"
            isolated = package / "Math/MUB"
            isolated.mkdir(parents=True)
            (isolated / "Smoke.lean").touch()
            (isolated / "lakefile.toml").write_text('[[lean_lib]]\nname = "Smoke"\n')
            for manifest, directory in [(root / "lakefile.toml", "fm/lean"), (package / "lakefile.toml", ".")]:
                with self.subTest(manifest=manifest):
                    library = f'[[lean_lib]]\nname = "Shadow"\nsrcDir = "{directory}"\nroots = []\n'
                    manifest.write_text(library + 'globs = ["MUB.*"]\n')
                    with self.assertRaisesRegex(ValueError, r"Shadow claims isolated source .* as MUB\.Smoke"):
                        check_nested_sources(package)
                    # The same wildcard under a different source directory owns a different file.
                    manifest.write_text(library.replace(f'srcDir = "{directory}"', 'srcDir = "Elsewhere"')
                                        + 'globs = ["MUB.*"]\n')
                    check_nested_sources(package)
                    manifest.unlink()

    def test_flat_mub_pairing_matches_its_published_import(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            package = repo / "fm/lean"
            flat = package / "Math/MUB/SzollosiLaurentPairing.lean"
            flat.parent.mkdir(parents=True)
            flat.write_text("def pairing := 1")
            published = package / "Compatibility/Tfqm/SzollosiLaurentPairing.lean"
            published.parent.mkdir(parents=True)
            published.write_text("def pairing := 2")
            (repo / "lakefile.toml").write_text(
                '[[lean_lib]]\nname = "MUBPairingImplementation"\nsrcDir = "fm/lean/Math"\nroots = ["MUB.SzollosiLaurentPairing"]\n\n[[lean_lib]]\nname = "MUBPairingSource"\nsrcDir = "fm/lean/Compatibility"\nroots = ["Tfqm.SzollosiLaurentPairing"]\n'
            )
            with self.assertRaisesRegex(ValueError, "Published pairing import differs"):
                check_nested_sources(package)
            published.write_text("import MUB.SzollosiLaurentPairing\n")
            manifest = repo / "lakefile.toml"
            pairing = manifest.read_text()
            for claim in ('roots = ["Tfqm.SzollosiLaurentPairing"]', 'roots = ["Tfqm"]', 'globs = "Tfqm.+"'):
                with self.subTest(claim=claim):
                    manifest.write_text(pairing + '[[lean_lib]]\nname = "Shadow"\n' + claim + '\n')
                    with self.assertRaisesRegex(ValueError, r"Multiple Lake registrations for Tfqm\.SzollosiLaurentPairing"):
                        check_nested_sources(package)
            manifest.write_text(pairing + 'globs = []\n')
            with self.assertRaisesRegex(ValueError, "MUBPairingSource cannot build its public import"):
                check_nested_sources(package)
            (repo / "lakefile.toml").write_text("")
            with self.assertRaisesRegex(ValueError, "Published pairing import differs"):
                check_nested_sources(package)

    def test_mub_public_import_requires_its_namespace_even_at_the_same_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            package = repo / "fm/lean"
            source = package / "Math/MUB/CubeFibers.lean"
            source.parent.mkdir(parents=True)
            source.touch()
            (repo / "lakefile.toml").write_text(
                '[[lean_lib]]\nname = "MUB"\nsrcDir = "fm/lean/Math/MUB"\nroots = ["CubeFibers"]\n'
            )
            with self.assertRaisesRegex(ValueError, r"Expected public MUB import MUB\.CubeFibers"):
                check_nested_sources(package)

    def test_only_public_mub_imports_require_unique_root_library_owners(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            package = repo / "fm/lean"
            source = package / "Math/MUB/CubeFibers.lean"
            source.parent.mkdir(parents=True)
            source.touch()
            manifest = repo / "lakefile.toml"
            public = '[[lean_lib]]\nname = "MUB"\nsrcDir = "fm/lean/Math"\nroots = ["MUB.CubeFibers"]\n'
            unrelated = '[[lean_lib]]\nname = "A"\nroots = ["Other.Module"]\n[[lean_lib]]\nname = "Other.Module"\n'
            manifest.write_text(public + unrelated)
            check_nested_sources(package)
            shadow = '[[lean_lib]]\nname = "Shadow"\nroots = ["MUB"]\n'
            manifest.write_text(public + shadow + 'globs = ["Elsewhere"]\n')
            check_nested_sources(package)
            manifest.write_text(public + shadow)
            with self.assertRaisesRegex(ValueError, r"Multiple Lake registrations for MUB\.CubeFibers"):
                check_nested_sources(package)
            manifest.write_text(public + unrelated + '[[lean_lib]]\nname = "MUB.CubeFibers"\nsrcDir = "lean4"\n')
            with self.assertRaisesRegex(ValueError, r"Multiple Lake registrations for MUB\.CubeFibers"):
                check_nested_sources(package)
            manifest.write_text(public + '[[lean_lib]]\nname = "MUB"\nroots = []\n')
            with self.assertRaisesRegex(ValueError, "Multiple Lake libraries named MUB"):
                check_nested_sources(package)
            manifest.write_text(public + 'globs = []\n' + shadow)
            with self.assertRaisesRegex(ValueError, r"MUB cannot build its public import MUB\.CubeFibers"):
                check_nested_sources(package)
            manifest.write_text('srcDir = "elsewhere"\n' + public)
            with self.assertRaisesRegex(ValueError, "Lake MUB source outside its package"):
                check_nested_sources(package)

    def test_buildable_lake_globs_match_modules_and_governed_roots(self):
        module = "MUB.CubeFibers"
        cases = [
            (["OnlyOther"], [module], True),
            (["OnlyOther"], module, True),
            (["OnlyOther"], "MUB.+", True),
            (["OnlyOther"], module + ".*", True),
            (["OnlyOther"], module + ".+", False),
            (["OnlyOther"], "MUB.Cube.*", False),
            (["OnlyOther"], "MUB.CubeFibersExtra", False),
            (["MUB"], "MUB", True),
            (["MUB"], "Elsewhere", False),
            (["MUB"], [], False),
        ]
        for roots, globs, expected in cases:
            with self.subTest(roots=roots, globs=globs):
                self.assertEqual(lake_builds_module({"name": "Shadow", "roots": roots, "globs": globs}, module), expected)

    def test_mapped_public_mub_source_needs_its_lake_root(self):
        load_config = tomllib.loads

        def without_cube_fibers(text):
            config = load_config(text)
            for lib in config["lean_lib"]:
                if lib["name"] == "MUB":
                    lib["roots"].remove("MUB.CubeFibers")
            return config

        with patch("audit_lean_sources.tomllib.loads", side_effect=without_cube_fibers):
            with self.assertRaisesRegex(ValueError, "Active MUB sources differ.*CubeFibers"):
                check_nested_sources(PACKAGE)

    def test_mub_map_rejects_duplicate_paths_and_incomplete_dita_registrations(self):
        with (PACKAGE / "Math/MUB/source_map.tsv").open(encoding="utf-8", newline="") as stream:
            rows = list(csv.DictReader(stream, delimiter="\t"))
        core = next(row for row in rows if row["current_path"] == "fm/lean/Math/MUB/CubeFibers.lean")
        historical = next(row for row in rows if row["current_path"].startswith("experiments/"))
        dita = next(row for row in rows if row["original_path"] == "lean4/DitaTorus/Algebra.lean")
        other = next(row for row in rows if row["original_path"] == "lean4/DitaTorus/Arithmetic.lean")
        switched = {dita["original_path"]: other["original_path"], other["original_path"]: dita["original_path"]}
        swapped = [dict(row, original_path=switched.get(row["original_path"], row["original_path"])) for row in rows]
        cases = [
            ([dict(row, current_path="fm/lean/Math/mub/CubeFibers.lean") if row is core else row for row in rows],
             "Unexpected case for current MUB source"),
            (rows + [dict(historical, original_path="other/Historical.lean", current_path="fm/lean/math/Example.lean")],
             "Unexpected case for current Math source"),
            (rows + [dict(historical, current_path="history/Other.lean")], "Duplicate MUB original_path"),
            (rows + [dict(historical, original_path="other/Historical.lean")], "Duplicate MUB current_path"),
            (rows + [dict(historical, original_path="other/Historical.lean",
                          current_path=historical["current_path"].replace("experiments/", "Experiments/", 1))],
             "Duplicate MUB current_path"),
            ([dict(row, sha256="0" * 64) if row is historical else row for row in rows],
             "Duplicate MUB current_path"),
            ([row for row in rows if row is not dita], "Missing shared Dita source registrations"),
            (swapped, "Shared Dita source registration differs"),
            ([dict(row, sha256="0" * 64) if row is dita else row for row in rows],
             "Shared Dita source registration differs"),
        ]
        for module in [core, *(row for row in rows if row["role"] == "MUB conformance test")]:
            cases.append((rows + [dict(module, role="historical source")], "Duplicate MUB original_path"))
            cases.append((rows + [dict(module, original_path="lean4/Other.lean")], "Duplicate MUB current_path"))
        with tempfile.TemporaryDirectory() as tmp:
            mapping = Path(tmp) / "source_map.tsv"
            for changed, error in cases:
                with self.subTest(error=error):
                    with mapping.open("w", encoding="utf-8", newline="") as stream:
                        writer = csv.DictWriter(stream, fieldnames=rows[0].keys(), delimiter="\t")
                        writer.writeheader()
                        writer.writerows(changed)
                    with self.assertRaisesRegex(ValueError, error):
                        check_mub_source_map(PACKAGE, mapping)

    def test_checkpoint_imports_resolve_from_the_registered_math_root(self):
        with tempfile.TemporaryDirectory() as tmp:
            package = Path(tmp) / "fm" / "lean"
            proof = package / "Math" / "Computation" / "Example.lean"
            proof.parent.mkdir(parents=True)
            proof.write_text("import LocalInput\n")
            (package / "Checkpoint.lean").write_text("import Computation.Example\n")
            (package / "LocalInput.lean").touch()
            config = ('[[lean_lib]]\nname = "Core"\nroots = ["Checkpoint", "LocalInput"]\n'
                      '[[lean_lib]]\nname = "Math"\nsrcDir = "Math"\nroots = ["Computation.Example"]\n')
            lakefile = package / "lakefile.toml"
            lakefile.write_text(config)
            self.assertEqual(scoped_sources(package, ["+Checkpoint"]), {
                "fm/lean/Checkpoint.lean", "fm/lean/Math/Computation/Example.lean", "fm/lean/LocalInput.lean"
            })
            lakefile.write_text(config + '[[lean_lib]]\nname = "Other"\nroots = ["Computation.Example"]\n')
            with self.assertRaisesRegex(ValueError, "Multiple Lake registrations for Computation.Example"):
                scoped_sources(package, ["+Checkpoint"])

    def test_genesis_math_has_a_separate_package_boundary(self):
        with tempfile.TemporaryDirectory() as tmp:
            package = Path(tmp) / "fm" / "lean"
            math = package / "Math"
            math.mkdir(parents=True)
            (math / "Example.lean").touch()
            (math / "lakefile.lean").touch()
            with self.assertRaisesRegex(ValueError, "Unexpected nested source"):
                check_nested_sources(package)
            (math / "directory_moves.tsv").touch()
            check_nested_sources(package)
            stray = package / "other" / "math"
            stray.mkdir(parents=True)
            (stray / "Example.lean").touch()
            with self.assertRaisesRegex(ValueError, "other/math/Example.lean"):
                check_nested_sources(package)

    def test_replay_must_be_in_its_built_target(self):
        config = (PACKAGE / "lakefile.toml").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            package = Path(tmp)
            for old, new in [
                ('  "RegimeAndColon",', ''),
                ('name = "SpineReplays"', 'name = "SpineReplays"\nglobs = ["RegimeAndColon.+"]'),
            ]:
                with self.subTest(new=new):
                    (package / "lakefile.toml").write_text(config.replace(old, new), encoding="utf-8")
                    with self.assertRaisesRegex(ValueError, "SpineReplays.*RegimeAndColon"):
                        check_lake_roots(package, self.manifest)

    def test_default_libraries_build_lean_artifacts(self):
        config = (PACKAGE / "lakefile.toml").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            package = Path(tmp)
            for target in ("CosmosCheckpoint", "SpineReplays"):
                name = f'name = "{target}"'
                for facets in ("[]", '["leanArts"]'):
                    with self.subTest(target=target, facets=facets):
                        (package / "lakefile.toml").write_text(
                            config.replace(name, name + "\ndefaultFacets = " + facets), encoding="utf-8"
                        )
                        if facets == "[]":
                            with self.assertRaisesRegex(ValueError, f"{target}.*leanArts"):
                                check_lake_roots(package, self.manifest)
                        else:
                            check_lake_roots(package, self.manifest)

    def test_incoming_review_requires_its_source_member(self):
        graph = json.loads(self.graph_path.read_bytes())
        incoming = graph["nodes"][12]["reviewed_v1_incoming"]
        source = incoming.pop("source")
        for malformed in (incoming, {**incoming, "sourc": source}, [source], None):
            with self.subTest(malformed=malformed):
                graph["nodes"][12]["reviewed_v1_incoming"] = malformed
                with self.assertRaisesRegex(ValueError, r"nodes\[12\]\.reviewed_v1_incoming\.source"):
                    check_review_inputs(self.graph_path.parent, graph)

    def test_malformed_citation_reports_its_slot(self):
        graph = json.loads(self.graph_path.read_bytes())
        refs = graph["bridges"]["F2|D4|bridge_owed"]["prior_checks"]
        original = refs[0]
        for bad in [original.replace(".json#", ".jsn#"), original.split("#")[0], None]:
            with self.subTest(bad=bad):
                refs[0] = bad
                with self.assertRaisesRegex(ValueError, r"prior_checks\[0\]"):
                    check_review_inputs(self.graph_path.parent, graph)

    def test_counterexample_cannot_become_a_derived_progress_edge(self):
        graph = json.loads(json.dumps(self.manifest))
        edge = next(e for e in graph["research_spine"]["edges"] if e["from"] == "inert")
        edge["kind"] = "bridge"
        with self.assertRaisesRegex(ValueError, "Bridge lacks a result"):
            check_research_spine(PACKAGE, graph)

    def test_adapted_support_keeps_its_pinned_proof_and_ordered_imports(self):
        upstream = b"import Legacy.A Legacy.B\ntheorem exampleClaim : True := True.intro\n"
        revised = upstream.decode().replace("Legacy.A Legacy.B", "A B")
        blobs = {"pinned:support.lean": upstream, "pinned:README.md": b"readme"}
        walk = {
            "revision": "pinned", "roots": [], "root_import_mapping": {"Legacy.A": "A", "Legacy.B": "B"},
            "readme": {"path": "README.md", "source_sha256": hashlib.sha256(b"readme").hexdigest()},
            "sources": {"Support": {"file": "Support.lean", "path": "support.lean", "disposition": "adapted",
                                    "source_sha256": hashlib.sha256(upstream).hexdigest()}},
        }

        def read_git(args):
            return b"" if "ls-tree" in args else blobs[args[-1]]

        with tempfile.TemporaryDirectory() as tmp, patch("subprocess.check_output", side_effect=read_git):
            package = Path(tmp) / "fm" / "lean"
            package.mkdir(parents=True)
            support = package / "Support.lean"
            support.write_text(revised, encoding="utf-8")
            self.assertEqual(verify_upstream(package, {"source_walk": walk}), 2)
            for changed, error in [(revised.replace("A B", "B A"), "Ordered import"),
                                   (revised.replace("True.intro", "by trivial"), "Changed proof")]:
                with self.subTest(error=error):
                    support.write_text(changed, encoding="utf-8")
                    with self.assertRaisesRegex(ValueError, error):
                        verify_upstream(package, {"source_walk": walk})

    def test_shared_body_must_be_bound_to_the_original_digest(self):
        graph = json.loads(json.dumps(self.manifest))
        graph["source_walk"]["sources"]["OmegaCodex.Core"]["source_sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "Shared source hash mismatch"):
            check_source_walk(PACKAGE, graph)


class MathDuplicateRemovalTests(unittest.TestCase):
    """The loose-versus-Math duplicate table, checked through the shipped audit helpers."""

    TSV = Path(r"C:\Users\a343o\Downloads\lean-placement-764f4a46\loose-math-counterparts.tsv")
    SIGN_OFF = PACKAGE / "math_duplicate_signoff.json"
    ROLES = ("reviewer-a", "reviewer-b", "developer", "tester-opponent", "orchestrator")

    @classmethod
    def setUpClass(cls):
        with cls.TSV.open(encoding="utf-8", newline="") as handle:
            cls.rows = list(csv.DictReader(handle, delimiter="\t"))
        cls.by_comparison = {}
        for row in cls.rows:
            cls.by_comparison.setdefault(row["comparison"], []).append(row)
        cls.signoff = json.loads(cls.SIGN_OFF.read_bytes())
        cls.manifest = json.loads((PACKAGE / "flat_sources.json").read_bytes())
        cls.receipt = json.loads((PACKAGE / "checkpoint_verification.json").read_bytes())

    def test_table_counts_and_survivors(self):
        exact = self.by_comparison["byte_identical"]
        header = self.by_comparison["same_text_after_import_header"]
        divergent = self.by_comparison["differences_beyond_import_header"]
        self.assertEqual(len(self.rows), 214)
        self.assertEqual((len(exact), len(header), len(divergent)), (11, 199, 4))
        removed_header = 0
        deferred_header = 0
        repository = PACKAGE.parents[1]
        for row in exact:
            loose = repository / row["root_path"]
            nested = repository / row["nested_math_path"]
            digest = hashlib.sha256(nested.read_bytes()).hexdigest()
            self.assertFalse(loose.exists(), row["root_path"])
            self.assertEqual(digest, row["root_sha256"])
            self.assertEqual(digest, row["math_sha256"])
            self.assertNotIn(row["root_path"], self.signoff["deferrals"])
        for row in header:
            loose = repository / row["root_path"]
            nested = repository / row["nested_math_path"]
            body = normalized_math_body_sha256(nested.read_bytes())
            self.assertEqual(body, row["matching_normalized_body_sha256"], row["root_path"])
            self.assertEqual(hashlib.sha256(nested.read_bytes()).hexdigest(), row["math_sha256"])
            if loose.exists():
                deferred_header += 1
                deferral = self.signoff["deferrals"][row["root_path"]]
                self.assertEqual(deferral["comparison"], "same_text_after_import_header")
                self.assertTrue(deferral["unresolved_import"].strip())
                self._require_signatures(deferral)
                self.assertEqual(normalized_math_body_sha256(loose.read_bytes()), body)
            else:
                removed_header += 1
                self.assertNotIn(row["root_path"], self.signoff["deferrals"])
        self.assertEqual(deferred_header + removed_header, 199)
        factoring = {
            "ComponentTopology": "theorem isClosed_connectedComponentIn",
            "FinitelySuslinian": "isClosed_connectedComponentIn",
            "Nonseparation": "isClosed_connectedComponentIn",
            "Definitions": "private theorem operatorContinuousStar",
        }
        stems = {Path(row["root_path"]).stem for row in divergent}
        self.assertEqual(stems, set(factoring))
        for row in divergent:
            loose = repository / row["root_path"]
            nested = repository / row["nested_math_path"]
            stem = Path(row["root_path"]).stem
            self.assertTrue(loose.is_file(), row["root_path"])
            self.assertTrue(nested.is_file(), row["nested_math_path"])
            self.assertEqual(hashlib.sha256(nested.read_bytes()).hexdigest(), row["math_sha256"])
            text = loose.read_text(encoding="utf-8")
            self.assertIn(factoring[stem], text)
            if stem in {"FinitelySuslinian", "Nonseparation"}:
                self.assertNotIn("theorem isClosed_connectedComponentIn", text)
            if stem == "ComponentTopology":
                self.assertEqual(text.count("theorem isClosed_connectedComponentIn"), 1)
            deferral = self.signoff["deferrals"][row["root_path"]]
            self.assertEqual(deferral["comparison"], "differences_beyond_import_header")
            self.assertIn(factoring[stem], deferral["reason"])
            self._require_signatures(deferral)
        self.assertEqual(len(self.signoff["deferrals"]), deferred_header + len(divergent))
        print(f"counts {len(exact)} {len(header)} {len(divergent)} "
              f"removed_header {removed_header} deferred_header {deferred_header}")

    def test_removed_spellings_are_retargeted(self):
        removed = {Path(row["root_path"]).stem for row in self.rows
                   if not (PACKAGE.parents[1] / row["root_path"]).exists()}
        self.assertEqual(len(removed), 26)
        self.assertTrue(set(FLAT_MATH_DUPLICATE_ROOTS) <= removed)
        for path in PACKAGE.glob("*.lean"):
            tokens = []
            for line in without_comments(path.read_text(encoding="utf-8")).splitlines():
                if match := IMPORT.match(line):
                    tokens.extend(match[1].split())
            self.assertTrue(set(tokens).isdisjoint(removed), path.name)
        repository = PACKAGE.parents[1]
        for directory, subdirs, filenames in os.walk(repository / "lean4"):
            subdirs[:] = [name for name in subdirs if name != ".lake"]
            for filename in filenames:
                if not filename.endswith(".lean"):
                    continue
                source = Path(directory) / filename
                for line in source.read_text(encoding="utf-8", errors="replace").splitlines():
                    if match := IMPORT.match(line):
                        self.assertTrue(set(match[1].split()).isdisjoint(removed), source)
        libs = tomllib.loads((PACKAGE / "lakefile.toml").read_text(encoding="utf-8"))["lean_lib"]
        spine = next(lib for lib in libs if lib["name"] == "SpineReferenceModules")
        homes = next(lib for lib in libs if lib["name"] == "MathDuplicateHomes")
        self.assertTrue(set(FLAT_MATH_DUPLICATE_ROOTS).isdisjoint(spine["roots"]))
        self.assertEqual(homes["srcDir"], "Math")
        self.assertEqual(homes["roots"], list(MATH_DUPLICATE_HOME_ROOTS))
        located = lake_sources(PACKAGE, [homes])
        for module in MATH_DUPLICATE_HOME_ROOTS:
            self.assertEqual(module_name("Math/" + module.replace(".", "/") + ".lean"), module)
            self.assertTrue(located[module].is_file())
            self.assertTrue(lake_builds_module(homes, module), module)
        external = {"Init", "Lean", "Std", "Mathlib"}
        watched = list(located.values())
        for path in PACKAGE.glob("*.lean"):
            tokens = []
            for line in without_comments(path.read_text(encoding="utf-8")).splitlines():
                if match := IMPORT.match(line):
                    tokens.extend(match[1].split())
            if set(tokens) & set(MATH_DUPLICATE_HOME_ROOTS):
                watched.append(path)
        for path in watched:
            for line in without_comments(path.read_text(encoding="utf-8")).splitlines():
                if not (match := IMPORT.match(line)):
                    continue
                for token in match[1].split():
                    if token in {"all", "private", "public", "meta"} or token.split(".")[0] in external:
                        continue
                    self.assertTrue(
                        any(lake_builds_module(lib, token) for lib in libs),
                        f"{path} imports unregistered {token}",
                    )
        names = [row["file"] for row in self.manifest["files"].values()]
        homes_on_disk = {
            row["nested_math_path"].removeprefix("fm/lean/")
            for row in self.rows
            if not (repository / row["root_path"]).exists()
        }
        self.assertEqual(
            homes_on_disk,
            {"Math/" + module.replace(".", "/") + ".lean" for module in MATH_DUPLICATE_HOME_ROOTS},
        )
        self.assertEqual(len(homes_on_disk), 26)
        self.assertTrue(homes_on_disk <= set(names))
        recorded = {name: name for name in homes_on_disk}
        inventory = checkpoint_sources(PACKAGE, recorded)
        folded = {name.casefold() for name in homes_on_disk}
        self.assertEqual({key for key in inventory if key.casefold() in folded}, homes_on_disk)
        for name in homes_on_disk:
            self.assertEqual(inventory[name].resolve(), located[module_name(name)].resolve())
        self.assertTrue(set(FLAT_MATH_DUPLICATE_ROOTS).isdisjoint({Path(name).stem for name in names if "/" not in name}))
        for old, home in (
            ("CoherentFilters.lean", "Math/Probability/EntangledGames/CoherentFilters.lean"),
            ("SamplingStrategy.lean", "Math/Probability/EntangledGames/SamplingStrategy.lean"),
            ("RelativeEntropy.lean", "Math/Probability/EntangledGames/RelativeEntropy.lean"),
        ):
            self.assertNotIn(old, names)
            self.assertIn(home, names)
            self.assertIn(home, json.dumps(self.manifest["nodes"]))
        for name in removed:
            self.assertNotIn(name + ".lean", self.manifest["local_imports"])
            self.assertNotIn(name + ".lean", self.manifest["host_imports"])
        raw_map = (PACKAGE / "flat_sources.json").read_bytes()
        self.assertEqual(hashlib.sha256(raw_map).hexdigest(), self.receipt["layout_map_sha256"])
        census = self.receipt["source_walk_verification"]["flat_audit"]
        self.assertEqual(census["source_files"], len(names) + len(self.manifest["added"]))
        self.assertEqual(census["raw_duplicate_groups"], 0)
        head = subprocess.check_output(["git", "-C", str(repository), "show", "HEAD:fm/lean/lakefile.toml"])
        self.assertEqual(
            before_quantum_placement((PACKAGE / "lakefile.toml").read_bytes()),
            before_quantum_placement(head),
        )

    def test_signoff_covers_the_diff(self):
        repository = PACKAGE.parents[1]
        diff = subprocess.check_output(
            ["git", "-C", str(repository), "diff", "--name-status", "HEAD"], text=True)
        changed = {line.split("\t")[-1].replace("\\", "/") for line in diff.splitlines() if line.strip()}
        untracked = subprocess.check_output(
            ["git", "-C", str(repository), "ls-files", "--others", "--exclude-standard"], text=True)
        for line in untracked.splitlines():
            relative = line.replace("\\", "/")
            if relative != ".grok/workflows/integrate-paper.rhai":
                changed.add(relative)
        # Allowed edits are under fm/. Parallel manuscripts outside fm/, lean4/, and code/ stay put.
        paths = {path for path in changed if path.startswith("fm/")}
        outside = changed - paths
        self.assertEqual(paths, set(self.signoff["paths"]))
        self.assertTrue(all(not path.startswith(("fm/", "lean4/", "code/")) for path in outside))
        self.assertIn("fm/lean/math_duplicate_signoff.json", paths)
        for relative, record in self.signoff["paths"].items():
            self._require_signatures(record)
            target = repository / relative
            if record["action"] == "deleted":
                self.assertFalse(target.exists(), relative)
            else:
                self.assertTrue(target.is_file(), relative)
        actors = {role: set() for role in self.ROLES}
        for bucket in (self.signoff["paths"], self.signoff["deferrals"]):
            for record in bucket.values():
                for role, signature in record["signatures"].items():
                    actors[role].add(signature["actor"])
        self.assertTrue(all(len(names) == 1 for names in actors.values()))
        self.assertEqual(len({next(iter(names)) for names in actors.values()}), len(self.ROLES))

    def _require_signatures(self, record: dict) -> None:
        signatures = record["signatures"]
        self.assertEqual(set(signatures), set(self.ROLES))
        reviewers = [signatures["reviewer-a"]["actor"], signatures["reviewer-b"]["actor"]]
        self.assertNotEqual(*reviewers)
        actors = [signatures[role]["actor"] for role in self.ROLES]
        self.assertEqual(len(set(actors)), len(self.ROLES))
        for role in self.ROLES:
            self.assertTrue(signatures[role]["statement"].strip())
            self.assertEqual(signatures[role]["actor"], role)


if __name__ == "__main__":
    unittest.main()
