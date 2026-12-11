"""Controls for the math placement gate on a small Git checkout."""
import gzip
import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import audit_math_placements as placements


class PlacementTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.math = Path(self.temp.name)
        for directory in ["ComparatorChallenges", "Analysis/Example", "Placement"]:
            (self.math / directory).mkdir(parents=True)
        (self.math / ".gitattributes").write_text("*.lean -text\n")
        self.challenge = self.math / "ComparatorChallenges/Example.lean"
        self.challenge.write_bytes(b"-- comparator\r\n\r\ntheorem statement : True := by sorry\r\n")
        self.solution = self.math / "Analysis/Example/Main.lean"
        self.solution.write_bytes(b"-- solution\n\ntheorem statement : True := by trivial\n")
        (self.math / "lakefile.lean").touch()
        (self.math / "directory_moves.tsv").write_text(
            "kind\told_path\tnew_path\tnote\ndirectory\tAnalysis/Example\tanalysis/example\t\n")
        (self.math / "Placement/decisions.tsv").write_text(
            "file\tdecision\towner_or_candidate\trelated_topic\tsource_anchor\nExample.lean\tplace\t\t\t\n")
        for command in [["git", "init", "-q"], ["git", "add", "."]]:
            subprocess.run(command, cwd=self.math, check=True)
        digest = placements.git_id(self.challenge.read_bytes().replace(b"\r\n", b"\n"))
        catalog = {"Example.lean": ("OAI.Analysis.Example.Main", digest, ["statement"])}
        replacement = patch.object(placements, "comparator_catalog", return_value=catalog)
        replacement.start()
        self.addCleanup(replacement.stop)
        self.owners = {"OAI.Analysis.Example.Main": (
            "Analysis/Example/Main.lean", placements.git_id(self.solution.read_bytes()),
            placements.git_id(self.solution.read_bytes().replace(b"\r\n", b"\n")),
        )}
        owners = patch.object(placements, "reviewed_solutions", return_value=self.owners)
        owners.start()
        self.addCleanup(owners.stop)

    def test_placement_and_declared_solution(self):
        row, = placements.audit(self.math)
        self.assertEqual(row.solution_module_or_source_anchor, "Analysis/Example/Main.lean")
        self.assertEqual(row.current_source, "ComparatorChallenges/Example.lean")
        self.solution.unlink()
        with self.assertRaisesRegex(ValueError, "missing local solution"):
            placements.audit(self.math)

    def test_historical_snake_case_destination_cannot_redirect_a_solution(self):
        mapping = self.math / "directory_moves.tsv"
        mapping.write_bytes(mapping.read_bytes().replace(b"analysis/example", b"analysis/elsewhere"))
        row, = placements.audit(self.math)
        self.assertEqual(row.solution_module_or_source_anchor, "Analysis/Example/Main.lean")
        mapping.write_bytes(mapping.read_bytes().replace(b"Analysis/Example", b"Analysis/Elsewhere"))
        with self.assertRaisesRegex(ValueError, "no intake mapping"):
            placements.audit(self.math)

    def test_solution_imports_reproduce_the_upstream_blob(self):
        local = "import Mathlib.Data.Nat.Basic\nimport Analysis.Example.Lemma₁\n".encode() + self.solution.read_bytes()
        upstream = local.replace(b"import Analysis.", b"import OAI.Analysis.")
        module = "OAI.Analysis.Example.Main"
        path = "Analysis/Example/Main.lean"
        self.solution.write_bytes(local.replace(b"\n", b"\r\n"))
        self.owners[module] = (path, placements.git_id(upstream), placements.git_id(local))
        self.assertEqual(len(placements.audit(self.math)), 1)
        # Refreshing the local fingerprint must still leave the original source binding intact.
        for changed in [local.replace(b"Lemma", b"Other"), local.replace(b"trivial", b"True.intro")]:
            with self.subTest(changed=changed):
                self.solution.write_bytes(changed)
                self.owners[module] = (path, placements.git_id(upstream), placements.git_id(changed))
                with self.assertRaisesRegex(ValueError, "differs from its pinned upstream blob"):
                    placements.audit(self.math)

    def test_comparator_import_uses_the_original_module_case(self):
        body = self.challenge.read_bytes().replace(b"\r\n", b"\n")
        upstream = b"import OAI.Analysis.Example.Lemma\n" + body
        catalog = placements.comparator_catalog(self.math)
        module, _, theorems = catalog[self.challenge.name]
        catalog[self.challenge.name] = (module, placements.git_id(upstream), theorems)
        self.challenge.write_bytes(b"import Analysis.Example.Lemma\n" + body)
        self.assertEqual(len(placements.audit(self.math)), 1)
        for stale in [b"import analysis.example.Lemma\n" + body, upstream]:
            with self.subTest(stale=stale):
                self.challenge.write_bytes(stale)
                with self.assertRaisesRegex(ValueError, "differs from the pinned comparator"):
                    placements.audit(self.math)

    def test_exchanging_two_configured_solution_sources_fails(self):
        other = self.math / "Analysis/Other/Main.lean"
        other.parent.mkdir()
        original = self.solution.read_bytes()
        second = b"theorem another : True := True.intro\n"
        other.write_bytes(second)
        challenge = self.math / "Another.lean"
        challenge.write_bytes(b"theorem another : True := by sorry\n")
        with (self.math / "directory_moves.tsv").open("a") as stream:
            stream.write("directory\tAnalysis/Other\tanalysis/other\t\n")
        module = "OAI.Analysis.Other.Main"
        current = placements.comparator_catalog(self.math)
        current[challenge.name] = (module, placements.git_id(challenge.read_bytes()), ["another"])
        self.owners[module] = ("Analysis/Other/Main.lean", placements.git_id(second), placements.git_id(second))
        self.assertEqual(len(placements.audit(self.math)), 2)
        self.solution.write_bytes(second)
        other.write_bytes(original)
        with self.assertRaisesRegex(ValueError, "solution source differs from the reviewed translation"):
            placements.audit(self.math)

    def test_owner_accepts_crlf_or_sparse_index_bytes(self):
        self.solution.write_bytes(self.solution.read_bytes().replace(b"\r\n", b"\n").replace(b"\n", b"\r\n"))
        self.assertEqual(len(placements.audit(self.math)), 1)
        subprocess.run(["git", "update-index", "--skip-worktree", "Analysis/Example/Main.lean"],
                       cwd=self.math, check=True)
        self.solution.unlink()
        self.assertEqual(len(placements.audit(self.math)), 1)

    def test_sparse_index_does_not_hide_an_owner_directory(self):
        subprocess.run(["git", "update-index", "--skip-worktree", "Analysis/Example/Main.lean"],
                       cwd=self.math, check=True)
        self.solution.unlink()
        self.solution.mkdir()
        with self.assertRaisesRegex(ValueError, "regular Lean source|missing local solution"):
            placements.audit(self.math)

    def test_wrong_folder(self):
        self.challenge.rename(self.math / self.challenge.name)
        with self.assertRaisesRegex(ValueError, "expected a regular source"):
            placements.audit(self.math)

    def test_a_single_unstaged_comparator_move_is_not_a_copy(self):
        decisions = self.math / "Placement/decisions.tsv"
        placed = decisions.read_bytes()
        queued = self.math / self.challenge.name
        self.challenge.rename(queued)
        decisions.write_bytes(placed.replace(b"\tplace\t", b"\tqueue\t"))
        row, = placements.audit(self.math)
        self.assertEqual(row.current_source, "Example.lean")
        self.git("add", "-A")
        queued.rename(self.challenge)
        decisions.write_bytes(placed)
        row, = placements.audit(self.math)
        self.assertEqual(row.current_source, "ComparatorChallenges/Example.lean")

    def test_extra_copy_with_other_line_endings(self):
        (self.math / "Analysis/Elsewhere.lean").write_bytes(
            self.challenge.read_bytes().replace(b"\r\n", b"\n"))
        with self.assertRaisesRegex(ValueError, "duplicate source"):
            placements.audit(self.math)

    def test_solution_copy_with_other_line_endings(self):
        lf = self.solution.read_bytes()
        crlf = lf.replace(b"\n", b"\r\n")
        duplicate = self.math / "Analysis/Alternate.lean"
        for original, copy in [(lf, crlf), (crlf, lf)]:
            with self.subTest(original=original):
                self.solution.write_bytes(original)
                duplicate.write_bytes(copy)
                with self.assertRaisesRegex(ValueError, r"duplicate solution source.*Alternate\.lean"):
                    placements.audit(self.math)

    def test_sparse_solution_copy_uses_the_index_and_detects_crlf(self):
        original = self.solution.read_bytes()
        subprocess.run(["git", "update-index", "--skip-worktree", "Analysis/Example/Main.lean"],
                       cwd=self.math, check=True)
        self.solution.unlink()
        (self.math / "Analysis/Alternate.lean").write_bytes(original.replace(b"\n", b"\r\n"))
        with self.assertRaisesRegex(ValueError, r"duplicate solution source.*Alternate\.lean"):
            placements.audit(self.math)

    def test_staged_crlf_solution_copy_with_both_paths_sparse(self):
        owner = "Analysis/Example/Main.lean"
        copy = "Analysis/Elsewhere.lean"
        (self.math / copy).write_bytes(self.solution.read_bytes().replace(b"\n", b"\r\n"))
        for stage in (False, True):
            if stage:
                self.git("add", copy)
            with self.assertRaisesRegex(ValueError, "duplicate solution source.*Elsewhere"):
                placements.audit(self.math)
        self.git("update-index", "--skip-worktree", owner, copy)
        self.solution.unlink()
        (self.math / copy).unlink()
        with self.assertRaisesRegex(ValueError, "duplicate solution source.*Elsewhere"):
            placements.audit(self.math)

    def test_changed_and_untracked_paths_are_relative_to_the_math_directory(self):
        subdir = self.solution.parent
        edited = b"-- edited tracked file\n"
        added = b"-- new untracked file\n"
        self.solution.write_bytes(edited)
        (subdir / "New.lean").write_bytes(added)
        sources, copies = placements.source_index(subdir)
        self.assertEqual(sources, {"Main.lean": placements.git_id(edited), "New.lean": placements.git_id(added)})
        self.assertEqual(copies.changed_paths, {"Main.lean", "New.lean"})
        self.solution.unlink()
        sources, _ = placements.source_index(subdir)
        self.assertEqual(sources, {"New.lean": placements.git_id(added)})

    def test_sparse_evidence_and_mixed_index_blobs_share_one_batch(self):
        mixed = "Analysis/Mixed.lean"
        mixed_bytes = b"-- unrelated\r\n\n"
        (self.math / mixed).write_bytes(mixed_bytes)
        self.git("add", mixed)
        self.git("update-index", "--skip-worktree", mixed, "Analysis/Example/Main.lean",
                 "ComparatorChallenges/Example.lean")
        for path in [self.math / mixed, self.solution, self.challenge]:
            path.unlink()
        sources, copies = placements.source_index(self.math)
        self.assertEqual(sources[mixed], placements.git_id(mixed_bytes))
        self.assertEqual(copies.indexed_by_eol["lf", placements.git_id(b"-- unrelated\n\n")], {mixed})
        with patch.object(subprocess, "Popen", wraps=subprocess.Popen) as calls:
            self.assertEqual(len(placements.audit(self.math)), 1)
        readers = [call.args[0] for call in calls.call_args_list if "cat-file" in call.args[0]]
        self.assertEqual(len(readers), 1)
        self.assertIn("--batch", readers[0])

    def test_first_newline_only_copy_in_untracked_and_dirty_files(self):
        duplicate = self.math / "Analysis/Alternate.lean"
        for source, error in [(self.challenge, "duplicate source"), (self.solution, "duplicate solution source")]:
            with self.subTest(source=source):
                lf = source.read_bytes().replace(b"\r\n", b"\n")
                mixed = lf.replace(b"\n", b"\r\n", 1)
                duplicate.write_bytes(mixed)
                with self.assertRaisesRegex(ValueError, error + r".*Alternate\.lean"):
                    placements.audit(self.math)
                duplicate.write_bytes(b"-- separate module\n")
                self.git("add", "Analysis/Alternate.lean")
                duplicate.write_bytes(mixed)
                with self.assertRaisesRegex(ValueError, error + r".*Alternate\.lean"):
                    placements.audit(self.math)
                for flag in ["skip-worktree", "assume-unchanged"]:
                    self.git("update-index", "--" + flag, "Analysis/Alternate.lean")
                    with self.assertRaisesRegex(ValueError, error + r".*Alternate\.lean"):
                        placements.audit(self.math)
                    self.git("update-index", "--no-" + flag, "Analysis/Alternate.lean")
                # The second CR is content, even beside a line ending.
                duplicate.write_bytes(lf.replace(b"\n", b"\r\r\n", 1))
                self.assertEqual(len(placements.audit(self.math)), 1)
                self.git("update-index", "--force-remove", "Analysis/Alternate.lean")
                duplicate.unlink()

    def test_first_newline_only_copy_in_index_and_sparse_commit(self):
        duplicate = self.math / "Analysis/Alternate.lean"
        for source, error in [(self.challenge, "duplicate source"), (self.solution, "duplicate solution source")]:
            with self.subTest(source=source):
                lf = source.read_bytes().replace(b"\r\n", b"\n")
                duplicate.write_bytes(lf.replace(b"\n", b"\r\n", 1))
                self.git("add", "Analysis/Alternate.lean")
                duplicate.write_bytes(b"-- working tree can differ from the next commit\n")
                with self.assertRaisesRegex(ValueError, error + r".*Alternate\.lean"):
                    placements.audit(self.math)
                self.git("-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-qm", "mixed copy")
                self.git("update-index", "--skip-worktree", "Analysis/Alternate.lean")
                duplicate.unlink()
                with self.assertRaisesRegex(ValueError, error + r".*Alternate\.lean"):
                    placements.audit(self.math)
                self.git("update-index", "--force-remove", "Analysis/Alternate.lean")

    def test_binary_classification_preserves_lone_cr_in_reviewed_source(self):
        lf = b"-- embedded \r byte\n\ntheorem statement : True := by trivial\n"
        self.solution.write_bytes(lf)
        self.owners["OAI.Analysis.Example.Main"] = (
            "Analysis/Example/Main.lean", placements.git_id(lf), placements.git_id(lf))
        duplicate = self.math / "Analysis/Alternate.lean"
        duplicate.write_bytes(lf.replace(b"\n", b"\r\n", 1))
        self.git("add", "Analysis/Alternate.lean")
        self.git("update-index", "--skip-worktree", "Analysis/Alternate.lean")
        duplicate.unlink()
        with self.assertRaisesRegex(ValueError, r"duplicate solution source.*Alternate\.lean"):
            placements.audit(self.math)

    def git(self, *args):
        subprocess.run(["git", *args], cwd=self.math, check=True, capture_output=True)

    def test_changed_source_and_unreviewed_root(self):
        (self.math / "Unsorted.lean").touch()
        with self.assertRaisesRegex(ValueError, "Unexpected math root inventory"):
            placements.audit(self.math)
        self.challenge.write_text("theorem replacement : True := by sorry\n")
        with self.assertRaisesRegex(ValueError, "differs from the pinned comparator"):
            placements.audit(self.math)


class CatalogTests(unittest.TestCase):
    def test_reviewed_owner_table_rejects_a_reassigned_path(self):
        table = (placements.MATH / "Placement/solution_owners.tsv").read_bytes()
        original = b"Analysis/MutuallyUnbiased/Main.lean"
        self.assertIn(original, table)
        with tempfile.TemporaryDirectory() as tmp:
            altered = Path(tmp) / "solution_owners.tsv"
            altered.write_bytes(table.replace(original, b"Analysis/unrelated/Main.lean", 1))
            with self.assertRaisesRegex(ValueError, "reviewed digest"):
                placements.reviewed_solutions(altered)

    def test_pinned_catalog_rejects_a_different_solution(self):
        snapshot = placements.MATH / "Placement/openai_comparators.json.gz"
        entries = json.loads(gzip.decompress(snapshot.read_bytes()))
        entries["MUBSix.json"][1] = entries["MUBSix.json"][1].replace("MutuallyUnbiased", "Other")
        with tempfile.TemporaryDirectory() as tmp:
            altered = Path(tmp) / "altered.gz"
            altered.write_bytes(gzip.compress(json.dumps(entries).encode()))
            with self.assertRaisesRegex(ValueError, "pinned upstream Git tree"):
                placements.comparator_catalog(altered)
