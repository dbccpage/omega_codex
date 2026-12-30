"""Controls for refreshing the five math checkouts and copying Lean files into Math."""

import tempfile
import unittest
import unittest.mock
from pathlib import Path

import refresh_math_repos as refresh


def _repo(name, checkout, prefix="", sources=None):
    return refresh.Repo(
        name,
        "https://example.invalid/" + name + ".git",
        checkout,
        sources or (refresh.SourceRoot(".", ""),),
        prefix,
    )


class RefreshMathReposTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.repos = self.root / "repos"
        self.math = self.root / "Math"
        self.repos.mkdir()
        self.math.mkdir()

    def test_dirty_checkout_is_left_unchanged_and_not_copied(self):
        checkout = self.repos / "math-anthropic"
        checkout.mkdir()
        (checkout / ".git").mkdir()
        (checkout / "Example.lean").write_text("theorem fresh : True := trivial\n", encoding="utf-8", newline="\n")
        calls = []

        def git(args, cwd):
            calls.append(args)
            if args == ["status", "--porcelain"]:
                return 0, " M Example.lean\n", ""
            return 0, "", ""

        repo = _repo("math-anthropic", "math-anthropic")
        lines = refresh.refresh_and_sync(self.repos, self.math, git, repos=(repo,))
        self.assertEqual(lines, ["math-anthropic refresh=dirty sync=skipped"])
        self.assertFalse((self.math / "Example.lean").exists())
        self.assertNotIn(["fetch", "origin"], calls)
        self.assertFalse(any(args[:1] == ["merge"] for args in calls))

    def test_clean_checkout_fast_forwards_before_copying(self):
        checkout = self.repos / "math-todd866" / "nine-fourths"
        source = checkout / "lean" / "core"
        source.mkdir(parents=True)
        (checkout / ".git").mkdir()
        (source / "NineFourths.lean").write_text("theorem penalty : True := trivial\n", encoding="utf-8", newline="\n")
        calls = []

        def git(args, cwd):
            calls.append(args)
            if args == ["status", "--porcelain"]:
                return 0, "", ""
            if args == ["rev-parse", "--abbrev-ref", "origin/HEAD"]:
                return 0, "origin/main\n", ""
            if args == ["rev-parse", "--abbrev-ref", "HEAD"]:
                return 0, "main\n", ""
            if args == ["rev-parse", "HEAD"]:
                return 0, "aaa\n", ""
            if args == ["rev-parse", "refs/remotes/origin/main"]:
                return 0, "bbb\n", ""
            if args == ["merge", "--ff-only", "refs/remotes/origin/main"]:
                return 0, "", ""
            return 0, "", ""

        repo = _repo("math-todd866", "math-todd866/nine-fourths")
        lines = refresh.refresh_and_sync(self.repos, self.math, git, repos=(repo,))
        self.assertIn(["fetch", "origin"], calls)
        self.assertIn(["merge", "--ff-only", "refs/remotes/origin/main"], calls)
        self.assertIn("refresh=fast-forwarded", lines[0])
        self.assertIn("added=1", lines[0])
        self.assertEqual(
            (self.math / "lean" / "core" / "NineFourths.lean").read_text(encoding="utf-8"),
            "theorem penalty : True := trivial\n",
        )

    def test_refusing_a_fast_forward_does_not_copy(self):
        checkout = self.repos / "math-deepmind-qm" / "formal-quantum-computation"
        checkout.mkdir(parents=True)
        (checkout / ".git").mkdir()
        (checkout / "QuantumComputation.lean").write_text("theorem q : True := trivial\n", encoding="utf-8", newline="\n")

        def git(args, cwd):
            if args == ["status", "--porcelain"]:
                return 0, "", ""
            if args == ["rev-parse", "--abbrev-ref", "origin/HEAD"]:
                return 0, "origin/main\n", ""
            if args == ["rev-parse", "--abbrev-ref", "HEAD"]:
                return 0, "main\n", ""
            if args == ["rev-parse", "HEAD"]:
                return 0, "aaa\n", ""
            if args == ["rev-parse", "refs/remotes/origin/main"]:
                return 0, "bbb\n", ""
            if args[:1] == ["merge"]:
                return 1, "", "Not possible to fast-forward\n"
            return 0, "", ""

        repo = _repo("math-deepmind-qm", "math-deepmind-qm/formal-quantum-computation")
        lines = refresh.refresh_and_sync(self.repos, self.math, git, repos=(repo,))
        self.assertEqual(lines, ["math-deepmind-qm refresh=not-fast-forward sync=skipped"])
        self.assertFalse((self.math / "QuantumComputation.lean").exists())

    def test_missing_checkout_is_cloned_and_new_lean_files_are_added(self):
        def git(args, cwd):
            self.assertEqual(args[0], "clone")
            dest = Path(args[-1])
            (dest / ".git").mkdir(parents=True)
            (dest / "FormalConjectures").mkdir()
            (dest / "FormalConjectures" / "One.lean").write_text(
                "theorem one : True := trivial\n", encoding="utf-8", newline="\n"
            )
            return 0, "", ""

        repo = _repo("math-deepmind-non-qm", "math-deepmind-non-qm/formal-conjectures")
        lines = refresh.refresh_and_sync(self.repos, self.math, git, repos=(repo,))
        self.assertIn("refresh=cloned", lines[0])
        self.assertIn("added=1", lines[0])
        self.assertTrue((self.math / "FormalConjectures" / "One.lean").is_file())

    def test_openai_import_prefix_updates_a_match_and_adds_a_new_file(self):
        checkout = self.repos / "math-openai" / "math"
        source = checkout / "lean" / "OAI" / "Algebra"
        source.mkdir(parents=True)
        (checkout / ".git").mkdir()
        (source / "Frame.lean").write_text(
            "import OAI.Algebra.Model\n\ntheorem frame : True := trivial\n",
            encoding="utf-8",
            newline="\n",
        )
        (source / "Next.lean").write_text("theorem next : True := trivial\n", encoding="utf-8", newline="\n")
        existing = self.math / "Algebra" / "Frame.lean"
        existing.parent.mkdir(parents=True)
        existing.write_text("import Algebra.Model\n\ntheorem frame : True := sorry\n", encoding="utf-8", newline="\n")

        def git(args, cwd):
            if args == ["status", "--porcelain"]:
                return 0, "", ""
            if args == ["rev-parse", "--abbrev-ref", "origin/HEAD"]:
                return 0, "origin/main\n", ""
            if args == ["rev-parse", "--abbrev-ref", "HEAD"]:
                return 0, "main\n", ""
            if args == ["rev-parse", "HEAD"]:
                return 0, "same\n", ""
            if args == ["rev-parse", "refs/remotes/origin/main"]:
                return 0, "same\n", ""
            return 0, "", ""

        repo = _repo(
            "math-openai",
            "math-openai/math",
            prefix="OAI.",
            sources=(refresh.SourceRoot("lean/OAI", ""),),
        )
        lines = refresh.refresh_and_sync(self.repos, self.math, git, repos=(repo,))
        self.assertIn("refresh=current", lines[0])
        self.assertIn("updated=1", lines[0])
        self.assertIn("added=1", lines[0])
        self.assertEqual(
            existing.read_text(encoding="utf-8"),
            "import Algebra.Model\n\ntheorem frame : True := trivial\n",
        )
        self.assertTrue((self.math / "Algebra" / "Next.lean").is_file())

    def test_an_unchanged_openai_file_is_not_rewritten(self):
        checkout = self.repos / "math-openai" / "math" / "lean" / "OAI"
        checkout.mkdir(parents=True)
        (self.repos / "math-openai" / "math" / ".git").mkdir()
        (checkout / "Analysis.lean").write_text("import OAI.Analysis.Basic\n", encoding="utf-8", newline="\n")
        dest = self.math / "Analysis.lean"
        dest.write_text("import Analysis.Basic\n", encoding="utf-8", newline="\n")
        before = dest.read_bytes()

        def git(args, cwd):
            answers = {
                ("status", "--porcelain"): (0, "", ""),
                ("rev-parse", "--abbrev-ref", "origin/HEAD"): (0, "origin/main\n", ""),
                ("rev-parse", "--abbrev-ref", "HEAD"): (0, "main\n", ""),
                ("rev-parse", "HEAD"): (0, "same\n", ""),
                ("rev-parse", "refs/remotes/origin/main"): (0, "same\n", ""),
            }
            return answers.get(tuple(args), (0, "", ""))

        repo = _repo(
            "math-openai",
            "math-openai/math",
            prefix="OAI.",
            sources=(refresh.SourceRoot("lean/OAI", ""),),
        )
        lines = refresh.refresh_and_sync(self.repos, self.math, git, repos=(repo,))
        self.assertIn("unchanged=1", lines[0])
        self.assertIn("updated=0", lines[0])
        self.assertEqual(dest.read_bytes(), before)

    def test_a_later_checkout_does_not_overwrite_an_openai_path(self):
        openai = self.repos / "math-openai" / "math"
        (openai / "lean" / "OAI" / "Algebra").mkdir(parents=True)
        (openai / ".git").mkdir()
        (openai / "lean" / "OAI" / "Algebra" / "Frame.lean").write_text(
            "import OAI.Algebra.Model\n\ntheorem frame : True := trivial\n",
            encoding="utf-8",
            newline="\n",
        )
        other = self.repos / "math-anthropic"
        (other / "Algebra").mkdir(parents=True)
        (other / ".git").mkdir()
        (other / "Algebra" / "Frame.lean").write_text("theorem frame : False := trivial\n", encoding="utf-8", newline="\n")

        def git(args, cwd):
            if args == ["status", "--porcelain"]:
                return 0, "", ""
            if args == ["rev-parse", "--abbrev-ref", "origin/HEAD"]:
                return 0, "origin/main\n", ""
            if args == ["rev-parse", "--abbrev-ref", "HEAD"]:
                return 0, "main\n", ""
            if args[:2] == ["rev-parse", "HEAD"] or args[:2] == ["rev-parse", "refs/remotes/origin/main"]:
                return 0, "same\n", ""
            return 0, "", ""

        repos = (
            _repo("math-anthropic", "math-anthropic"),
            _repo(
                "math-openai",
                "math-openai/math",
                prefix="OAI.",
                sources=(refresh.SourceRoot("lean/OAI", ""),),
            ),
        )
        lines = refresh.refresh_and_sync(self.repos, self.math, git, repos=repos)
        by_name = {line.split()[0]: line for line in lines}
        self.assertIn("conflicts=1", by_name["math-anthropic"])
        self.assertEqual(
            (self.math / "Algebra" / "Frame.lean").read_text(encoding="utf-8"),
            "import Algebra.Model\n\ntheorem frame : True := trivial\n",
        )

    def test_dry_run_reports_an_addition_without_writing(self):
        checkout = self.repos / "math-anthropic"
        checkout.mkdir()
        (checkout / ".git").mkdir()
        (checkout / "New.lean").write_text("theorem new : True := trivial\n", encoding="utf-8", newline="\n")

        def git(args, cwd):
            if args == ["status", "--porcelain"]:
                return 0, "", ""
            if args == ["rev-parse", "--abbrev-ref", "origin/HEAD"]:
                return 0, "origin/main\n", ""
            if args == ["rev-parse", "--abbrev-ref", "HEAD"]:
                return 0, "main\n", ""
            if args[:1] == ["rev-parse"]:
                return 0, "same\n", ""
            return 0, "", ""

        repo = _repo("math-anthropic", "math-anthropic")
        lines = refresh.refresh_and_sync(self.repos, self.math, git, dry_run=True, repos=(repo,))
        self.assertIn("added=1", lines[0])
        self.assertFalse((self.math / "New.lean").exists())


def _clean_git(args, cwd):
    answers = {
        ("status", "--porcelain"): (0, "", ""),
        ("rev-parse", "--abbrev-ref", "origin/HEAD"): (0, "origin/main\n", ""),
        ("rev-parse", "--abbrev-ref", "HEAD"): (0, "main\n", ""),
        ("rev-parse", "HEAD"): (0, "c0ffee\n", ""),
        ("rev-parse", "refs/remotes/origin/main"): (0, "c0ffee\n", ""),
    }
    return answers.get(tuple(args), (0, "", ""))


class NamespaceAndHistoryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.repos = self.root / "repos"
        self.math = self.root / "Math"
        self.checkout = self.repos / "math-constantterm" / "gln"
        (self.checkout / ".git").mkdir(parents=True)
        (self.checkout / "Results").mkdir()
        self.math.mkdir()
        self.repo = refresh.Repo(
            "math-constantterm", "https://example.invalid/gln.git", "math-constantterm/gln",
            (refresh.SourceRoot(".", ""),), "", "Gln",
        )

    def _write(self, rel, text):
        path = self.checkout / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8", newline="\n")

    def _run(self, today):
        history = refresh.History.load(self.math / "history", ("Gln",))
        lines = refresh.refresh_and_sync(self.repos, self.math, _clean_git, repos=(self.repo,), history=history, today=today)
        history.save()
        return lines, refresh.History.load(self.math / "history", ("Gln",))

    def test_translate_namespaces_only_local_imports(self):
        text = "module\npublic import Mathlib\npublic import Results.Clauses\nimport all Challenge -- note\nimport Lean.Elab\n"
        out = refresh.translate(text, "", "Gln", frozenset({"Results", "Challenge"}))
        self.assertEqual(
            out,
            "module\npublic import Mathlib\npublic import Gln.Results.Clauses\nimport all Gln.Challenge -- note\nimport Lean.Elab\n",
        )

    def test_namespaced_source_lands_under_its_folder_with_rewritten_imports(self):
        self._write("Challenge.lean", "import Mathlib\n")
        self._write("Results/All.lean", "import Challenge\n")
        lines, _history = self._run("2026-12-30")
        self.assertIn("added=2", lines[0])
        self.assertEqual((self.math / "Gln" / "Results" / "All.lean").read_text(encoding="utf-8"), "import Gln.Challenge\n")
        self.assertFalse((self.math / "Challenge.lean").exists())

    def test_history_dates_move_only_when_bytes_change(self):
        self._write("Results/A.lean", "theorem a : True := trivial\n")
        self._write("Results/B.lean", "theorem b : True := trivial\n")
        _lines, history = self._run("2026-12-01")
        entry = history.files["Gln/Results/A.lean"]
        self.assertEqual(entry["first_seen_date"], "2026-12-01")
        self.assertEqual(entry["source"], "math-constantterm")
        self.assertEqual(entry["upstream_commit"], "c0ffee")
        self._write("Results/A.lean", "theorem a : 1 = 1 := rfl\n")
        lines, history = self._run("2026-12-30")
        self.assertIn("updated=1", lines[0])
        self.assertIn("unchanged=1", lines[0])
        self.assertEqual(history.files["Gln/Results/A.lean"]["last_updated_date"], "2026-12-30")
        self.assertEqual(history.files["Gln/Results/A.lean"]["first_seen_date"], "2026-12-01")
        self.assertEqual(history.files["Gln/Results/B.lean"]["last_updated_date"], "2026-12-01")
        self.assertEqual(history.changed_since("2026-12-15"), ["Gln/Results/A.lean"])
        self.assertTrue((self.math / "history" / "Gln" / "Results.json").is_file())

    def test_file_dropped_upstream_is_marked_and_kept(self):
        self._write("Results/A.lean", "theorem a : True := trivial\n")
        self._run("2026-12-01")
        (self.checkout / "Results" / "A.lean").unlink()
        self._write("Results/B.lean", "theorem b : True := trivial\n")
        lines, history = self._run("2026-12-30")
        self.assertIn("removed_upstream=1", lines[0])
        self.assertEqual(history.files["Gln/Results/A.lean"]["upstream_removed_date"], "2026-12-30")
        self.assertTrue((self.math / "Gln" / "Results" / "A.lean").is_file())

    def test_cli_switch_selects_one_source_and_scan_records_local_files(self):
        self._write("Results/A.lean", "theorem a : True := trivial\n")
        (self.math / "Local.lean").write_text("theorem l : True := trivial\n", encoding="utf-8", newline="\n")
        argv = ["-math-constantterm", "-scan", "-repos-root", str(self.repos), "-math-root", str(self.math), "-today", "2026-12-30"]
        original = refresh.REPOS
        refresh.REPOS = (self.repo,)
        try:
            self.assertEqual(refresh.main(argv, git=_clean_git), 0)
        finally:
            refresh.REPOS = original
        history = refresh.History.load(self.math / "history", ("Gln",))
        self.assertEqual(history.files["Local.lean"]["source"], refresh.LOCAL_SOURCE)
        self.assertEqual(history.files["Gln/Results/A.lean"]["source"], "math-constantterm")

    def test_cli_without_a_switch_prints_help_and_writes_nothing(self):
        with unittest.mock.patch("sys.stdout"):
            self.assertEqual(refresh.main(["-math-root", str(self.math)], git=_clean_git), 2)
        self.assertFalse((self.math / "history").exists())

    def test_lakefile_lean_is_never_copied_or_recorded(self):
        self._write("lakefile.lean", "import Lake\n")
        self._write("Results/A.lean", "theorem a : True := trivial\n")
        (self.math / "lakefile.lean").write_text("-- ours\n", encoding="utf-8", newline="\n")
        lines, history = self._run("2026-12-30")
        self.assertIn("added=1", lines[0])
        self.assertEqual((self.math / "lakefile.lean").read_text(encoding="utf-8"), "-- ours\n")
        refresh.scan_math(self.math, history, "2026-12-30")
        self.assertNotIn("lakefile.lean", history.files)
