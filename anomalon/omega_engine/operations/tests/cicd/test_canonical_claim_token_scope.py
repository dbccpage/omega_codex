"""Identifiers and bound labels are not prose; nearby claims stay visible."""

from __future__ import annotations

from pathlib import Path

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import challenge_harness_lints as lints

SCHEME = "RFC" + "8785"
LABEL = "rfc" + "8785"
CLASS_NAME = "Rfc" + "8785" + "Encoding"
FORMAT_CONSTANT = LABEL.upper() + "_FORMAT_NAME"


def _hits(tmp_path: Path, source: str, suffix: str = ".py") -> list:
    path = tmp_path / f"subject{suffix}"
    path.write_text(source, encoding="utf-8", newline="")
    return lints.lint_canonical_json_claim(tmp_path, [path.name])


@pytest.mark.parametrize(
    "source",
    [
        f"import {LABEL}\n",
        f"from pkg.{LABEL} import {LABEL}_canonicalize as encode\n",
        f"from pkg import (\n    {LABEL}_canonicalize,\n)\n",
        f"class {CLASS_NAME}:\n    pass\n",
        f"def {LABEL}_canonicalize(value):\n    return value\n",
        f"result = owner.{LABEL}_canonicalize(value)\n",
        f'{FORMAT_CONSTANT} = "{LABEL}"\n',
        f'format_name: str = "{LABEL}"\n',
        f'encoding = Result(format_name="{LABEL}")\n',
        f'__all__ = ["{LABEL}_canonicalize", "{CLASS_NAME}"]\n',
        f'__all__: tuple[str, ...] = ("{LABEL}_canonicalize",)\n',
    ],
)
def test_python_identifiers_and_exact_bound_labels_are_not_claims(tmp_path, source):
    assert _hits(tmp_path, source) == []


@pytest.mark.parametrize(
    "source",
    [
        f'"""Implements {SCHEME} canonical bytes."""\n',
        f"# canonical {SCHEME} bytes\n",
        f'banner = "{SCHEME} compliant"\n',
        f'banner = "{LABEL}"\n',
        f'raise TypeError("{LABEL} object keys must be strings")\n',
        f'class {CLASS_NAME}: pass  # implements {SCHEME}\n',
        f'format_name = "{LABEL}"; banner = "{SCHEME} compliant"\n',
        f'format_name = "{LABEL} compliant"\n',
        f'format_name = "{LABEL}" " compliant"\n',
        f'format_name: Literal["{SCHEME} compliant"] = "{LABEL}"\n',
        f'__all__ = ["{SCHEME} compliant"]\n',
        f'__all__ = "{SCHEME}"\n',
        f'owner.__all__ = ["{SCHEME}"]\n',
        f'def local():\n    __all__ = ["{SCHEME}"]\n',
        f'__all__ = [["{SCHEME}"]]\n',
        f'from importlib import import_module\nimport_module("pkg.{LABEL}")\n',
    ],
)
def test_other_text_and_same_line_claims_remain_blocking(tmp_path, source):
    assert _hits(tmp_path, source)


@pytest.mark.parametrize("newline", ["\n", "\r\n"])
def test_unicode_prefix_cannot_move_mask_over_a_neighboring_claim(tmp_path, newline):
    source = f'π = "雪"; format_name = "{LABEL}"; banner = "{SCHEME} compliant"{newline}'
    assert len(_hits(tmp_path, source)) == 1
    assert _hits(tmp_path, f'π = "雪"; format_name = "{LABEL}"{newline}') == []


@pytest.mark.parametrize("separator", ["\f", "\v", "\x85", "\u2028", "\u2029"])
def test_unicode_separators_are_not_python_physical_line_boundaries(tmp_path, separator):
    prefix = f'prefix = "a{separator}b"\n'
    assert _hits(tmp_path, prefix + f'class {CLASS_NAME}: pass\n') == []
    assert len(_hits(tmp_path, prefix + f'class {CLASS_NAME}: pass\n# {SCHEME} compliant\n')) == 1


@pytest.mark.parametrize("newline", ["\r", "\r\n", "\n"])
def test_direct_projection_supports_python_universal_newlines(newline):
    source = f'format_name = "{LABEL}"{newline}format_name = "{LABEL}"{newline}# {SCHEME} compliant{newline}'
    projected = lints._python_claim_lines(source)
    assert sum(bool(lints._CLAIM_RE.search(line)) for line in projected) == 1


@pytest.mark.parametrize(
    "source",
    [
        f'banner = f"implements {{{LABEL}}}"\n',
        f'banner = f"implements {{owner.{LABEL}}}"\n',
        f'banner = f"{{render(format_name=\'{LABEL}\')}}"\n',
        f'banner = f"{{f\'{{{LABEL}}}\'}} {{{LABEL}}}"\n',
    ],
)
def test_interpolated_text_keeps_scheme_tokens_visible(tmp_path, source):
    assert _hits(tmp_path, source)


def test_ast_recursion_failure_keeps_raw_findings(tmp_path):
    source = f"{LABEL} = " + "+" * 4000 + "1\n"
    assert _hits(tmp_path, source)


@pytest.mark.parametrize(
    "source",
    [
        f'class {CLASS_NAME}:\n    pass\ninvalid = (\n',
        f'format_name = "{LABEL}"\nunterminated = """\n',
        f'format_name = "{LABEL}"\n\x00\n',
    ],
)
def test_malformed_source_keeps_raw_findings(tmp_path, source):
    assert _hits(tmp_path, source)


@pytest.mark.parametrize("suffix", [".rs", ".md", ".yaml", ".tex"])
def test_non_python_behavior_is_unchanged(tmp_path, suffix):
    assert _hits(tmp_path, f'format_name = "{LABEL}"\n', suffix)
