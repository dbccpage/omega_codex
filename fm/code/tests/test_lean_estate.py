import ast
import json
import tempfile
import unittest
from pathlib import Path

from lean_estate.domain.batch import declarations, distinctive_name
from lean_estate.domain.collections import Catalog
from lean_estate.domain.inventory import shard_key
from lean_estate.domain.processing import (
    ProcessingEntry,
    ProcessingRegister,
    ProcessingState,
)
from lean_estate.domain.values import Ok, Refusal
from lean_estate.entrypoints.cli import compose
from lean_estate.use_cases.build_inventory import InventoryBuilder
from lean_estate.use_cases.select_batch import select_batch

PACKAGE = Path(__file__).resolve().parents[1] / "lean_estate"
ALLOWED = {
    "domain": {"domain"},
    "use_cases": {"domain", "use_cases"},
    "infrastructure": {"domain", "use_cases", "infrastructure"},
}


def write(root, rel, text):
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")


def build(root):
    return InventoryBuilder(compose(root)).run()


def outputs(root):
    names = ["_lean_tree.json", "_lean_processing.json"]
    names += sorted(p.relative_to(root).as_posix() for p in (root / "_lean_tree").rglob("*.gz"))
    return {name: (root / name).read_bytes() for name in names}


class Tree(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name) / "lean"
        write(self.root, "Aleph/A.lean", "import Aleph.B\n\ndef a := 1\n")
        write(self.root, "Aleph/B.lean", "def b := 1\n")
        write(self.root, "Math/lakefile.lean", "package math\n")
        write(self.root, "Math/Algebra/C.lean", "import Mathlib.Order.Basic\nimport Algebra.D\n")
        write(self.root, "Math/Algebra/D.lean", "def same := 1\n")
        write(self.root, "External/repo-main/LICENSE", "license\n")
        write(self.root, "External/repo-main/E.lean", "def same := 1\n")

    def tearDown(self):
        self._tmp.cleanup()

    def records(self):
        store = compose(self.root).store
        return {r.path: r for key in store.previous_shard_keys() for r in store.iter_records(key)}


class InventoryTests(Tree):
    def test_every_lean_file_is_recorded_and_reconciled(self):
        summary = build(self.root)
        self.assertEqual(summary["counts"]["lean_files"], 6)
        self.assertTrue(summary["reconciliation"]["match"])
        record = self.records()["Math/Algebra/C.lean"]
        self.assertEqual((record.module, record.module_root), ("Algebra.C", "Math"))
        self.assertEqual(sorted(record.imports), ["Algebra.D", "Mathlib.Order.Basic"])

    def test_exact_duplicates_and_kinds(self):
        summary = build(self.root)
        self.assertEqual(summary["duplicates"]["groups"], 1)
        self.assertEqual(summary["duplicates"]["cross_collection_groups"], 1)
        self.assertEqual(set(summary["counts"]["by_kind"]), {"internal", "external", "undetermined"})

    def test_unchanged_tree_is_byte_identical_and_reuses_parses(self):
        build(self.root)
        first = outputs(self.root)
        summary = build(self.root)
        self.assertEqual(outputs(self.root), first)
        self.assertEqual(summary["run"]["files_parsed"], 0)
        self.assertEqual(summary["changes"]["unchanged"], 6)

    def test_add_modify_rename_delete(self):
        build(self.root)
        write(self.root, "Aleph/B.lean", "def b := 2\n")
        write(self.root, "Aleph/New.lean", "def n := 0\n")
        (self.root / "Math/Algebra/D.lean").rename(self.root / "Math/Algebra/Renamed.lean")
        (self.root / "External/repo-main/E.lean").unlink()
        changes = build(self.root)["changes"]
        self.assertEqual(
            [changes[k] for k in ("added", "modified", "renamed", "deleted", "unchanged")], [1, 1, 1, 1, 3])

    def test_emptied_shard_is_removed(self):
        build(self.root)
        (self.root / "External/repo-main/E.lean").unlink()
        build(self.root)
        self.assertNotIn("External/repo-main", compose(self.root).store.previous_shard_keys())

    def test_directory_symlinks_are_not_followed(self):
        try:
            (self.root / "Aleph" / "loop").symlink_to(self.root, target_is_directory=True)
        except OSError:
            self.skipTest("symlinks not permitted here")
        summary = build(self.root)
        self.assertEqual(summary["counts"]["lean_files"], 6)
        self.assertEqual(summary["reconciliation"]["skipped"]["symlinked_dirs"], ["Aleph/loop"])

    def test_non_utf8_is_refused_not_guessed(self):
        (self.root / "Aleph/Bad.lean").write_bytes(b"\xff\xfe")
        summary = build(self.root)
        self.assertEqual(summary["imports"]["refused"], 1)
        record = self.records()["Aleph/Bad.lean"]
        self.assertEqual(record.imports, "unknown")
        self.assertEqual(summary["processing"]["counts"]["UNPROCESSED"], 1)

    def test_register_entry_goes_stale_when_bytes_change(self):
        build(self.root)
        path = self.root / "_lean_processing.json"
        data = json.loads(path.read_text())
        data["entries"] = [{"path": "Aleph/B.lean", "sha256": self.records()["Aleph/B.lean"].sha256,
                            "state": "KERNEL_CHECKED", "evidence": "test"}]
        path.write_text(json.dumps(data))
        self.assertEqual(build(self.root)["processing"]["counts"]["KERNEL_CHECKED"], 1)
        write(self.root, "Aleph/B.lean", "def b := 3\n")
        summary = build(self.root)
        self.assertEqual(summary["processing"]["counts"]["KERNEL_CHECKED"], 0)
        self.assertEqual(json.loads(path.read_text())["stale"][0]["stale_reason"], "content_changed")


class BatchTests(Tree):
    def test_batch_has_closure_candidates_and_register_entries(self):
        statement = "(alpha beta gamma : Nat) : alpha + beta + gamma = gamma + beta + alpha := by omega\n"
        for i in range(50):
            write(self.root, f"External/repo-main/Algebra/F{i}.lean",
                  "import Base\n" + (f"theorem first_distinct_theorem_name {statement}" if i == 0 else f"def f{i} := {i}\n"))
        write(self.root, "External/repo-main/Base.lean", "def base := 0\n")
        write(self.root, "Aleph/Same.lean", f"theorem another_name {statement}")
        build(self.root)
        result = select_batch(compose(self.root), "T-1", ["External/repo-main/Algebra"])
        self.assertIsInstance(result, Ok)
        manifest = result.value
        self.assertEqual(manifest["provenance"]["collection"], "External/repo-main")
        self.assertEqual([d["path"] for d in manifest["dependency_closure"]], ["External/repo-main/Base.lean"])
        self.assertEqual(manifest["statement_candidates"][0]["elsewhere"][0]["path"], "Aleph/Same.lean")
        register = json.loads((self.root / "_lean_processing.json").read_text())
        self.assertEqual(sum(e["state"] == "BUILD_PENDING" for e in register["entries"]), 51)

    def test_batch_refusals(self):
        self.assertEqual(select_batch(compose(self.root), "T", ["Aleph"]).code, "no_inventory")
        build(self.root)
        self.assertEqual(select_batch(compose(self.root), "T", ["Aleph"]).code, "batch_size")
        for i in range(50):
            write(self.root, f"Aleph/Many/F{i}.lean", f"def f{i} := {i}\n")
        build(self.root)
        result = select_batch(compose(self.root), "T", ["Aleph/Many"])
        self.assertIsInstance(result, Refusal)
        self.assertEqual(result.code, "not_imported")

    def test_invalid_batch_id_is_refused_and_scratch_is_closed(self):
        deps = compose(self.root)
        result = select_batch(deps, "CON", ["External/repo-main"])
        self.assertEqual(result.code, "batch_id")
        self.assertFalse(Path(deps.scratch.path).exists())

    def test_batch_rejects_mixed_external_collections(self):
        for repo in ("repo-main", "other-main"):
            for i in range(25):
                write(self.root, f"External/{repo}/Algebra/F{i}.lean", f"def f{i} := {i}\n")
        build(self.root)
        result = select_batch(compose(self.root), "T", ["External"])
        self.assertEqual(result.code, "mixed_collections")

    def test_batch_refuses_changed_dependency_before_writing(self):
        for i in range(50):
            write(self.root, f"External/repo-main/Algebra/F{i}.lean", f"import Base\ndef f{i} := {i}\n")
        dependency = "External/repo-main/Base.lean"
        write(self.root, dependency, "def base := 0\n")
        build(self.root)
        register = self.root / "_lean_processing.json"
        previous = register.read_bytes()
        write(self.root, dependency, "def base := 1\n")
        result = select_batch(compose(self.root), "T", ["External/repo-main/Algebra"])
        self.assertEqual(result.code, "stale_inventory")
        self.assertFalse((self.root / "_lean_batches").exists())
        self.assertEqual(register.read_bytes(), previous)


class DomainTests(unittest.TestCase):
    def test_shard_keys(self):
        self.assertEqual(shard_key("lakefile.lean"), "_root")
        self.assertEqual(shard_key("Aleph/x/y.lean"), "Aleph")
        self.assertEqual(shard_key("Math/Algebra/y.lean"), "Math/Algebra")
        self.assertEqual(shard_key("Math/Gln/AbcConjecture/y.lean"), "Math/Gln/AbcConjecture")
        self.assertEqual(shard_key("Math/y.lean"), "Math/_root")

    def test_longest_collection_prefix_wins(self):
        catalog = Catalog()
        self.assertEqual(catalog.rule_for("Math/Gln/A.lean").kind, "external")
        self.assertEqual(catalog.rule_for("Math/Algebra/A.lean").kind, "undetermined")
        self.assertEqual(catalog.collection_of("External/x/A.lean")[0], "External/x")

    def test_register_counts_default_to_source_indexed(self):
        register = ProcessingRegister()
        register.set(ProcessingEntry("a", "s", ProcessingState.BLOCKED, "e"))
        self.assertEqual(register.counts(3)["SOURCE_INDEXED"], 2)

    def test_declaration_fingerprint_ignores_comments_and_layout(self):
        a = "theorem t (n : Nat) (m : Nat) (k : Nat) (long_hypothesis : n = m) :\n  n + k = m + k := by simp\n"
        b = "/- note -/\nlemma u (n : Nat) (m : Nat) (k : Nat) (long_hypothesis : n = m) : -- x\n n + k = m + k := rfl\n"
        self.assertEqual(next(iter(declarations(a)))[2], next(iter(declarations(b)))[2])
        self.assertFalse(distinctive_name("map_add"))


class LayerTests(unittest.TestCase):
    def test_dependencies_point_inward(self):
        for layer, allowed in ALLOWED.items():
            for path in (PACKAGE / layer).glob("*.py"):
                for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
                    names = [a.name for a in node.names] if isinstance(node, ast.Import) else (
                        [node.module] if isinstance(node, ast.ImportFrom) and node.level == 0 else [])
                    for name in names:
                        parts = name.split(".")
                        if parts[0] == "lean_estate":
                            self.assertIn(parts[1], allowed, f"{path.name} imports {name}")


if __name__ == "__main__":
    unittest.main()
