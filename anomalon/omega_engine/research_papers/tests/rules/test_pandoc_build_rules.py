"""Tests for pandoc/XeLaTeX build-hygiene rules with mutation injection and recovery."""

from __future__ import annotations

import hashlib
from pathlib import Path
from typing import List, Tuple

import pytest

from anomalon.omega_engine.research_papers.domain.rules import ALL_RULES
from anomalon.omega_engine.research_papers.domain.rules.base_rule import PaperContext
from anomalon.omega_engine.research_papers.domain.rules.pandoc_build_rules import (
    CANONICAL_PANDOC_MARKDOWN_READER,
    MarkdownUnorderedListStyleRule,
    PandocSingleBackslashMathRule,
    ProseBackslashControlSequenceRule,
    TexLogMissingGlyphRule,
    describe_missing_glyphs,
    find_asterisk_list_items,
    find_glued_control_sequences,
    find_md004_suppressions,
    find_single_backslash_math,
    pandoc_reader_specs,
    parse_missing_glyphs,
)
from anomalon.omega_engine.research_papers.use_cases.paper_edition import rebuild

GOOD_SCRIPT = f'PANDOC_FROM = "{CANONICAL_PANDOC_MARKDOWN_READER}"\n'
BAD_SCRIPT = 'PANDOC_FROM = "markdown+tex_math_dollars+pipe_tables+raw_tex"\n'

# The two log formats XeTeX has used for dropped glyphs.
MISSING_LOG = (
    "This is XeTeX\n"
    "Missing character: There is no ∖ (U+2216) in font [lmroman10-regular]:mapping=tex-text;!\n"
    "Missing character: There is no ∖ (U+2216) in font [lmroman10-regular]:mapping=tex-text;!\n"
    "Missing character: There is no ₅ in font lmroman10-regular!\n"
    "Output written on paper.pdf (3 pages).\n"
)
CLEAN_LOG = "This is XeTeX\nOutput written on paper.pdf (3 pages).\n"


def _package(markdown: str, script: str = GOOD_SCRIPT) -> PaperContext:
    return PaperContext.from_dict({
        "paper.md": markdown,
        "paper.tex": "\\documentclass{article}\n",
        "scripts/build_paper_artifacts.py": script,
    })


# ---------------------------------------------------------------------------
# Single-backslash math reader
# ---------------------------------------------------------------------------

def test_single_backslash_math_detection_ignores_code_and_plain_parentheses() -> None:
    text = (
        "Let \\(\\mathbb{R}^n\\) be given.\n"
        "Code `\\(\\mathbb{Q}\\)` and an escaped \\(aside\\).\n"
        "```\n\\(\\frac{1}{2}\\)\n```\n"
        "Subscript \\(x_1\\).\n"
    )
    assert find_single_backslash_math(text) == [1, 6]


@pytest.mark.parametrize(
    ("script", "expected"),
    [
        (GOOD_SCRIPT, [True]),
        (BAD_SCRIPT, [False]),
        ('FROM = "markdown+tex_math_single_backslash-tex_math_single_backslash"\n', [False]),
        # Python implicit concatenation splits the spec across two literals.
        ('FROM = (\n    "markdown+tex_math_dollars+pipe_tables"\n    "+tex_math_single_backslash"\n)\n', [True]),
        ("pandoc --from=markdown+tex_math_dollars+tex_math_single_backslash+raw_tex \\\n", [True]),
        ('"""Builds the markdown manuscript."""\n', []),
    ],
)
def test_pandoc_reader_specs(script: str, expected: List[bool]) -> None:
    assert [enabled for _, enabled in pandoc_reader_specs(script)] == expected


def test_single_backslash_rule_mutation_and_recovery() -> None:
    rule = PandocSingleBackslashMathRule()
    markdown = "# Paper\n\nThe carrier \\(\\mathbb{Q}^2\\) is finite.\n"
    assert rule.evaluate(_package(markdown)).passed

    broken = _package(markdown, BAD_SCRIPT)
    res = rule.evaluate(broken)
    assert not res.passed
    assert res.findings[0].file_path == "scripts/build_paper_artifacts.py"
    assert "paper.md:L3" in res.findings[0].message

    recovered = broken.with_mutation("scripts/build_paper_artifacts.py", GOOD_SCRIPT)
    assert rule.evaluate(recovered).passed


def test_single_backslash_rule_needs_no_extension_without_such_math() -> None:
    res = PandocSingleBackslashMathRule().evaluate(_package("# Paper\n\nOnly $x$ math.\n", BAD_SCRIPT))
    assert res.passed
    assert res.details["single_backslash_math_spans"] == 0


# ---------------------------------------------------------------------------
# Backslash commands glued to prose
# ---------------------------------------------------------------------------

def test_glued_control_sequences_flags_set_differences_and_paths() -> None:
    text = (
        "The residual set W\\T is empty.\n"
        "Then L\\stall follows.\n"
        "Open C:\\Users\\me\\file.\n"
    )
    assert find_glued_control_sequences(text) == [(1, "T"), (2, "stall"), (3, "Users")]


def test_glued_control_sequences_ignores_math_code_and_raw_tex() -> None:
    text = (
        "Math $W\\setminus T$ and $a\n\\times b$ wrapped.\n"
        "Display $$A\\B$$ and \\(A\\setminus B\\) and \\[A\\setminus B\\].\n"
        "Code `W\\T`, link [x](a\\b), and a glyph W∖T.\n"
        "\\noindent\\textbf{Nonclaims:} text.\n"
        "A note\\footnote{here} and a break\\allowbreak point.\n"
        "\\begin{align}\nA\\B\n\\end{align}\n"
        "<!-- W\\T in a comment -->\n"
        "```\nW\\T\n```\n"
    )
    assert find_glued_control_sequences(text) == []


def test_glued_control_sequences_does_not_cross_blank_lines_into_math() -> None:
    # An unclosed $ must not swallow the next paragraph.
    text = "Cost is $5 per unit.\n\nThe set W\\T is empty, total $x$.\n"
    assert find_glued_control_sequences(text) == [(3, "T")]


def test_prose_backslash_rule_mutation_and_recovery() -> None:
    rule = ProseBackslashControlSequenceRule()
    clean = "# Paper\n\nThe residual W∖T is empty.\n"
    ctx = _package(clean)
    assert rule.evaluate(ctx).passed

    mutated = ctx.with_mutation("paper.md", clean.replace("W∖T", "W\\T"))
    res = rule.evaluate(mutated)
    assert not res.passed
    assert res.findings[0].line_number == 3
    assert "\\T" in res.findings[0].message

    assert rule.evaluate(mutated.with_mutation("paper.md", clean)).passed


# ---------------------------------------------------------------------------
# Missing glyphs in the XeLaTeX log
# ---------------------------------------------------------------------------

def test_parse_missing_glyphs_reads_both_log_formats() -> None:
    assert parse_missing_glyphs(MISSING_LOG) == {"∖": 2, "₅": 1}
    assert parse_missing_glyphs(CLEAN_LOG) == {}


def test_describe_missing_glyphs_suggests_preamble_mapping() -> None:
    summary = describe_missing_glyphs({"∖": 2, "☃": 1})
    assert "∖ (U+2216) x2 -> \\newunicodechar{∖}{\\um{\\setminus}}" in summary
    assert "☃ (U+2603) x1" in summary
    assert "☃ (U+2603) x1 ->" not in summary


def test_missing_glyph_rule_mutation_and_recovery() -> None:
    rule = TexLogMissingGlyphRule()
    ctx = _package("# Paper\n")
    absent = rule.evaluate(ctx)
    assert absent.passed
    assert absent.details["checked"] is False

    with_clean_log = ctx.with_mutation("paper.log", CLEAN_LOG)
    assert rule.evaluate(with_clean_log).passed

    broken = with_clean_log.with_mutation("paper.log", MISSING_LOG)
    res = rule.evaluate(broken)
    assert not res.passed
    assert res.details["missing_glyphs"] == {"∖": 2, "₅": 1}

    assert rule.evaluate(broken.with_mutation("paper.log", CLEAN_LOG)).passed


# ---------------------------------------------------------------------------
# Unordered list style: dash vs asterisk (MD004)
# ---------------------------------------------------------------------------

def test_find_asterisk_list_items() -> None:
    text = (
        "# Title\n\n"
        "- Clean dash item 1\n"
        "- Clean dash item 2\n"
        "  - Nested dash item\n"
        "* Asterisk item line 6\n"
        "  * Indented asterisk item line 7\n"
        "\t* Tab asterisk item line 8\n"
        "*italic text starting line*\n"
        "**bold text starting line**\n"
        "***bold italic text***\n"
        "***\n"
        "* * *\n"
        "****\n"
        "```markdown\n"
        "* Not a list item because in code block\n"
        "```\n"
        "$$\n"
        "* Not a list item because in display math\n"
        "$$\n"
        "$$ * inline display math $$\n"
        "End of document.\n"
    )
    hits = find_asterisk_list_items(text)
    assert len(hits) == 3
    assert hits[0][0] == 6
    assert hits[0][1] == "* Asterisk item line 6"
    assert hits[1][0] == 7
    assert hits[1][1] == "* Indented asterisk item line 7"
    assert hits[2][0] == 8
    assert hits[2][1] == "* Tab asterisk item line 8"


def test_complex_math_and_code_asterisks_do_not_produce_false_positives() -> None:
    """Verifies that mathematical convolution operators, dual spaces, and code spans with asterisks do not trigger false positives."""
    text = (
        "# Mathematical Manuscript\n\n"
        "## Section 1: Complex Math and Operators\n\n"
        "Let $(f * g)(t) = \\int_{-\\infty}^\\infty f(\\tau)g(t - \\tau)d\\tau$ denote the convolution.\n"
        "Consider the adjoint operator $T^* : Y^* \\to X^*$ on the dual space.\n"
        "The Hodge star operator $\\star$ and involution $a^*$ satisfy $(a^*)^* = a$.\n"
        "We denote by $\\mathcal{H}^*$ the continuous dual space.\n\n"
        "Display convolution equation:\n"
        "$$\n"
        "(f * g * h)(x) = \\int f(y)(g * h)(x - y) dy\n"
        "$$\n\n"
        "Single-line display equation:\n"
        "$$ A^* A = I $$\n\n"
        "## Section 2: Inline and Fenced Code\n\n"
        "Pass `*args` and `**kwargs` to the callback function.\n"
        "Use pointer dereference `*ptr = 42` and multiplication `x * y * z`.\n"
        "Glob pattern `*.py` or `**/*.md` matches recursively.\n\n"
        "```python\n"
        "def convolve(f, g):\n"
        "    *head, tail = f\n"
        "    return [x * y for x in head for y in g]\n"
        "```\n\n"
        "## Section 3: Headings, Emphasis, and Thematic Breaks\n\n"
        "**Theorem 1 (Adjoint Duality).** For all $x \\in X$ and $y^* \\in Y^*$, $\\langle Tx, y^* \\rangle = \\langle x, T^* y^* \\rangle$.\n"
        "*Proof sketch.* Follows directly from definition of dual pairing.\n"
        "***Note.*** Remark on convolution associativity.\n"
        "\\* This escaped asterisk is literal text.\n"
        "***\n"
        "* * *\n"
        "****\n"
        "  *  *  *  \n\n"
        "## Section 4: Valid Dash Lists with Embedded Asterisks\n\n"
        "- Item with convolution: $(f * g)(x)$\n"
        "- Item with dual operator: $T^*$\n"
        "- Item with code: `fn(*args, **kwargs)`\n"
        "- Item with italicized phrase: *crucial hypothesis*\n"
        "- Item with bold phrase: **strongly enforced**\n"
    )
    hits = find_asterisk_list_items(text)
    assert hits == [], f"Expected zero false positives, but got: {hits}"


def test_find_md004_suppressions() -> None:
    text = (
        "# Title\n"
        "<!-- markdownlint-disable MD004 -->\n"
        "- Item\n"
        "<!-- markdownlint-disable ul-style -->\n"
        "<!--\n"
        "markdownlint-disable MD004\n"
        "-->\n"
    )
    hits = find_md004_suppressions(text)
    assert len(hits) == 3
    assert hits[0][0] == 2
    assert hits[1][0] == 4
    assert hits[2][0] == 5


def test_markdown_unordered_list_rule_mutation_and_recovery() -> None:
    rule = MarkdownUnorderedListStyleRule()
    clean = "# Paper\n\n- Point one\n- Point two\n  - Subpoint\n"
    ctx = _package(clean)
    assert rule.evaluate(ctx).passed

    # Injected asterisk list
    mutated = ctx.with_mutation("paper.md", "# Paper\n\n* Broken asterisk item\n- Clean item\n")
    res = rule.evaluate(mutated)
    assert not res.passed
    assert res.findings[0].line_number == 3
    assert "* Broken asterisk item" in res.findings[0].message

    # Recovered
    assert rule.evaluate(mutated.with_mutation("paper.md", clean)).passed


def test_markdown_unordered_list_rule_flags_suppression() -> None:
    rule = MarkdownUnorderedListStyleRule()
    suppressed = "# Paper\n\n<!-- markdownlint-disable MD004 -->\n- Clean item\n"
    res = rule.evaluate(_package(suppressed))
    assert not res.passed
    assert "disabled or suppressed" in res.findings[0].message

    # Test config suppression
    clean_ctx = _package("# Paper\n\n- Clean item\n")
    with_bad_json = clean_ctx.with_mutation(".markdownlint.json", '{"MD004": false}')
    res_json = rule.evaluate(with_bad_json)
    assert not res_json.passed
    assert "MD004/ul-style disabled" in res_json.findings[0].message


def test_new_rules_are_registered() -> None:
    registered = set(ALL_RULES)
    assert {
        PandocSingleBackslashMathRule,
        ProseBackslashControlSequenceRule,
        TexLogMissingGlyphRule,
        MarkdownUnorderedListStyleRule,
    } <= registered


# ---------------------------------------------------------------------------
# Rebuild pipeline: a fresh build that drops glyphs fails closed
# ---------------------------------------------------------------------------

def _fake_tex_run(log_text: str):
    calls: List[Tuple[str, ...]] = []

    def fake_run(cmd: List[str], cwd: Path, timeout: int = 0) -> Tuple[int, str, str]:
        calls.append(tuple(cmd))
        if cmd[0] == "xelatex":
            out_dir = Path(next(a.split("=", 1)[1] for a in cmd if a.startswith("-output-directory=")))
            stem = Path(cmd[-1]).stem
            (out_dir / f"{stem}.log").write_text(log_text, encoding="utf-8")
            pdf_src = cwd / f"{stem}.pdf"
            if pdf_src.exists():
                (out_dir / f"{stem}.pdf").write_bytes(pdf_src.read_bytes())
            else:
                (out_dir / f"{stem}.pdf").write_bytes(b"%PDF-1.5 fake")
            return 0, "", ""
        if cmd[0] == "pdftotext":
            return 0, "same text", ""
        return 1, "", "unexpected command"

    return fake_run, calls


@pytest.mark.parametrize(("log_text", "expect_failure"), [(MISSING_LOG, True), (CLEAN_LOG, False)])
def test_pdf_rebuild_step_fails_on_missing_glyphs(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, log_text: str, expect_failure: bool
) -> None:
    (tmp_path / "paper.md").write_text("# Paper\n", encoding="utf-8")
    (tmp_path / "paper.tex").write_text("\\documentclass{article}\n", encoding="utf-8")
    (tmp_path / "paper.pdf").write_bytes(b"%PDF-1.5 fake")
    fake_run, calls = _fake_tex_run(log_text)
    monkeypatch.setattr(rebuild, "_run", fake_run)

    res = rebuild.RebuildPackageResult(tmp_path)
    rebuild._execute_pdf_rebuild_step(tmp_path, res, verbose=False)

    assert any(c[0] == "xelatex" for c in calls)
    if expect_failure:
        assert not res.is_success
        assert any("missing glyphs" in e and "∖" in e for e in res.errors)
    else:
        assert res.is_success, res.errors


@pytest.mark.parametrize("builder_exit", [0, 1])
def test_pdf_rebuild_runs_markdown_builder_before_tex(tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
                                                    builder_exit: int) -> None:
    manuscript = tmp_path / "paper.md"
    manuscript.write_text("# Changed manuscript\n", encoding="utf-8")
    (tmp_path / "paper.tex").write_text("stale TeX", encoding="utf-8")
    (tmp_path / "scripts").mkdir()
    builder = tmp_path / "scripts/build_pdf.py"
    builder.write_text("# fixture", encoding="utf-8")
    fake_tex, calls = _fake_tex_run(CLEAN_LOG)

    def fake_run(cmd, cwd, timeout=0):
        if cmd[-1] == str(builder):
            calls.append(tuple(cmd))
            if builder_exit == 0:
                sha = hashlib.sha256(manuscript.read_bytes()).hexdigest()
                (tmp_path / "paper.tex").write_text(f"% manuscript-sha256: {sha}\nnew TeX", encoding="utf-8")
                (tmp_path / "paper.pdf").write_bytes(b"new PDF")
            return builder_exit, "builder result", ""
        return fake_tex(cmd, cwd, timeout)

    monkeypatch.setattr(rebuild, "_run", fake_run)
    res = rebuild.RebuildPackageResult(tmp_path)
    rebuild._execute_pdf_rebuild_step(tmp_path, res, verbose=False)
    assert calls[0][-1] == str(builder)
    assert res.is_success == (builder_exit == 0)
    assert sum(c[0] == "xelatex" for c in calls) == (3 if builder_exit == 0 else 0)
    if builder_exit == 0:
        assert (tmp_path / "paper.pdf").read_bytes() == b"new PDF"


@pytest.mark.parametrize("binding", ["", "% manuscript-sha256: " + "0" * 64 + "\n"])
def test_review_rejects_stale_or_unbound_markdown_pdf(tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
                                                   binding: str) -> None:
    from anomalon.omega_engine.research_papers.use_cases.paper_review import cli

    (tmp_path / "scripts").mkdir()
    (tmp_path / "scripts/build_pdf.py").write_text("# fixture", encoding="utf-8")
    (tmp_path / "paper.md").write_text("# Changed manuscript\n", encoding="utf-8")
    (tmp_path / "paper.tex").write_text(binding + "stale TeX", encoding="utf-8")
    (tmp_path / "paper.pdf").write_bytes(b"stale PDF")
    monkeypatch.setattr(cli, "_run_cmd", lambda *a, **kw: pytest.fail("Stale source must fail before TeX execution"))
    res = cli.run_stage_5(tmp_path, tmp_path / "paper.md")
    assert res.status == "FAIL"
    assert res.errors == ["TeX is not bound to the current Markdown manuscript"]


@pytest.mark.parametrize(("log_text", "expected_status"), [(MISSING_LOG, "FAIL"), (CLEAN_LOG, "PASS")])
def test_review_stage_5_fails_on_missing_glyphs(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, log_text: str, expected_status: str
) -> None:
    from anomalon.omega_engine.research_papers.use_cases.paper_review import cli
    from anomalon.omega_engine.research_papers.use_cases.paper_review.stages import stages_4_to_gate

    (tmp_path / "paper.md").write_text("# Paper\n", encoding="utf-8")
    (tmp_path / "paper_change_log.md").write_text("1.0.0\n", encoding="utf-8")
    (tmp_path / "paper.tex").write_text("\\documentclass{article}\n", encoding="utf-8")
    (tmp_path / "paper.pdf").write_bytes(b"%PDF-1.5 fake")
    fake_run, _ = _fake_tex_run(log_text)
    monkeypatch.setattr(cli, "_run_cmd", lambda cmd, cwd=None, timeout=120: fake_run(cmd, cwd, timeout))
    monkeypatch.setattr(stages_4_to_gate, "_run_cmd", lambda cmd, cwd=None, timeout=120: fake_run(cmd, cwd, timeout))

    res = cli.run_stage_5(tmp_path, tmp_path / "paper.md")

    assert res.status == expected_status, res.errors
    assert res.details["missing_glyphs"] == (3 if expected_status == "FAIL" else 0)
