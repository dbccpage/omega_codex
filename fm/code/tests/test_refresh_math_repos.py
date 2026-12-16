"""Controls for refreshing the five math checkouts and copying Lean files into Math."""

import tempfile
import unittest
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
