"""The diff parser feeding the cochain audit must not invent syntax errors.

The audit reported three `syntax_error` defects against PR #156 -- one of them
on a YAML file, which cannot have a Python syntax error -- and farmed three
antibodies from them. Every flagged file parsed cleanly. These tests pin the
two mechanisms that produced the phantom defects.
"""

from __future__ import annotations

import ast

from anomalon.omega_engine.operations.use_cases.symbol_game_runner.diff_post_image import (
    module_name_for,
    python_post_images,
)

# Two Python files and one YAML, in the shape git emits: the headers announcing
# each file follow the previous file's hunk. This is the pattern that produced
# the PR #156 findings.
MULTI_FILE_DIFF = """\
diff --git a/pkg/alpha.py b/pkg/alpha.py
new file mode 100644
index 0000000..1111111
--- /dev/null
+++ b/pkg/alpha.py
@@ -0,0 +1,3 @@
+def alpha() -> int:
+    return 1
+
diff --git a/pkg/data.yaml b/pkg/data.yaml
new file mode 100644
index 0000000..2222222
--- /dev/null
+++ b/pkg/data.yaml
@@ -0,0 +1,2 @@
+edges:
+  - source: a
diff --git a/pkg/beta.py b/pkg/beta.py
new file mode 100644
index 0000000..3333333
--- /dev/null
+++ b/pkg/beta.py
@@ -0,0 +1,2 @@
+def beta() -> int:
+    return 2
"""


def test_only_python_files_are_returned():
    """A YAML file handed to `ast.parse` is reported as a Python syntax error."""
    images = python_post_images(MULTI_FILE_DIFF)
    assert set(images) == {"pkg.alpha", "pkg.beta"}
    assert not any("yaml" in name for name in images)


def test_every_reconstructed_file_parses():
    """The bug that mattered: file N absorbed the headers introducing file N+1.

    `alpha.py` is followed by another file's `diff --git` and `index` lines. If
    those land in its reconstruction it stops being Python, and on a diff of k
    files that produced k-1 phantom defects.
    """
    for name, source in python_post_images(MULTI_FILE_DIFF).items():
        ast.parse(source, filename=name)


def test_reconstruction_is_exactly_the_added_lines():
    images = python_post_images(MULTI_FILE_DIFF)
    assert images["pkg.alpha"] == "def alpha() -> int:\n    return 1\n"
    assert images["pkg.beta"] == "def beta() -> int:\n    return 2"


def test_removed_lines_are_not_in_the_post_image():
    diff = """\
diff --git a/pkg/gamma.py b/pkg/gamma.py
index 4444444..5555555 100644
--- a/pkg/gamma.py
+++ b/pkg/gamma.py
@@ -1,3 +1,3 @@
 def gamma() -> int:
-    return "not an int"
+    return 3
"""
    source = python_post_images(diff)["pkg.gamma"]
    assert "not an int" not in source
    ast.parse(source)


def test_deleted_files_are_omitted():
    """A removed file has no post-image; a defect against it is unfixable."""
    diff = """\
diff --git a/pkg/old.py b/pkg/old.py
deleted file mode 100644
index 6666666..0000000
--- a/pkg/old.py
+++ /dev/null
@@ -1,2 +0,0 @@
-def old() -> None:
-    pass
"""
    assert python_post_images(diff) == {}


def test_hunkless_headers_produce_nothing():
    """A rename or mode change carries no hunk, so it carries no source."""
    diff = """\
diff --git a/pkg/a.py b/pkg/b.py
similarity index 100%
rename from pkg/a.py
rename to pkg/b.py
"""
    assert python_post_images(diff) == {}


def test_module_name_strips_the_extension_only_for_python():
    assert module_name_for("a/b/c.py") == "a.b.c"
    assert module_name_for("a/b/c.yaml") == "a.b.c.yaml"


def test_empty_diff_is_empty():
    assert python_post_images("") == {}


def test_audit_reports_no_defects_for_a_clean_multi_file_diff():
    """End to end: the exact shape that produced three phantom findings."""
    from anomalon.omega_engine.pfp.domain.ast_cochain.ast_source_parser import (
        PythonSourceParser,
    )

    parsed = PythonSourceParser().parse(python_post_images(MULTI_FILE_DIFF))
    syntax = [d for d in parsed.syntax_defects if d.defect_type == "syntax_error"]
    assert syntax == [], f"phantom syntax defects: {syntax}"

