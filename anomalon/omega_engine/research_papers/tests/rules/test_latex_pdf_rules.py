"""Tests for LaTeX and PDF gate rules with mutation injection and recovery."""

from anomalon.omega_engine.research_papers.domain.rules.base_rule import PaperContext
from anomalon.omega_engine.research_papers.domain.rules.latex_pdf_rules import (
    CitationBijectionRule,
    LandscapeTableRule,
    NoMaketitleRule,
    NoTableOfContentsRule,
    PdfExistsAndRenderableRule,
)


def _make_valid_latex_context() -> PaperContext:
    tex = r"""
\documentclass{article}
\usepackage{pdflscape}
\begin{document}
\begin{center}
{\LARGE Title}
\end{center}
Here is a cite \cite{REF1}.
\begin{thebibliography}{9}
\bibitem{REF1} Reference One.
\end{thebibliography}
\end{document}
"""
    return PaperContext.from_dict({
        "paper.tex": tex,
        "paper.pdf": b"%PDF-1.5 fake pdf content for testing",
    })


def test_no_maketitle_mutations_and_recovery() -> None:
    rule = NoMaketitleRule()
    ctx = _make_valid_latex_context()
    assert rule.evaluate(ctx).passed

    # Mutation: add \maketitle
    mutated = ctx.with_mutation("paper.tex", ctx.read_text("paper.tex") + "\n\\maketitle\n")
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("Illegal \\maketitle" in f.message for f in res.findings)

    # Recovery
    recovered = ctx  # original clean context
    assert rule.evaluate(recovered).passed


def test_no_toc_mutations_and_recovery() -> None:
    rule = NoTableOfContentsRule()
    ctx = _make_valid_latex_context()
    assert rule.evaluate(ctx).passed

    # Mutation: add \tableofcontents
    mutated = ctx.with_mutation("paper.tex", ctx.read_text("paper.tex") + "\n\\tableofcontents\n")
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("Illegal \\tableofcontents" in f.message for f in res.findings)

    # Recovery
    recovered = ctx
    assert rule.evaluate(recovered).passed


def test_citation_bijection_mutations_and_recovery() -> None:
    rule = CitationBijectionRule()
    ctx = _make_valid_latex_context()
    assert rule.evaluate(ctx).passed

    # Mutation: add cite to unlisted reference
    mutated_tex = ctx.read_text("paper.tex").replace("\\cite{REF1}", "\\cite{REF1,MISSING_REF}")
    mutated = ctx.with_mutation("paper.tex", mutated_tex)
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("MISSING_REF" in f.message for f in res.findings)

    # Recovery: add bibitem for MISSING_REF
    recovered_tex = mutated_tex.replace("\\end{thebibliography}", "\\bibitem{MISSING_REF} Ref Two.\n\\end{thebibliography}")
    recovered = ctx.with_mutation("paper.tex", recovered_tex)
    assert rule.evaluate(recovered).passed


def test_landscape_tables_mutations_and_recovery() -> None:
    rule = LandscapeTableRule()
    ctx = _make_valid_latex_context()
    assert rule.evaluate(ctx).passed

    # Mutation: wide 7-column table in portrait
    wide_table = r"""
\begin{tabular}{|l|c|c|c|c|c|c|}
1 & 2 & 3 & 4 & 5 & 6 & 7 \\
\end{tabular}
"""
    mutated_tex = ctx.read_text("paper.tex") + wide_table
    mutated = ctx.with_mutation("paper.tex", mutated_tex)
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("Wide table with 7 columns typeset in portrait" in f.message for f in res.findings)

    # Recovery: wrap in landscape
    recovered_tex = ctx.read_text("paper.tex") + f"\\begin{{landscape}}\n{wide_table}\n\\end{{landscape}}\n"
    recovered = ctx.with_mutation("paper.tex", recovered_tex)
    assert rule.evaluate(recovered).passed


def test_pdf_renderable_mutations_and_recovery() -> None:
    rule = PdfExistsAndRenderableRule()
    ctx = _make_valid_latex_context()
    assert rule.evaluate(ctx).passed

    # Mutation 1: PDF missing
    no_pdf = ctx.without_file("paper.pdf")
    res1 = rule.evaluate(no_pdf)
    assert not res1.passed
    assert any("No primary .pdf" in f.message for f in res1.findings)

    # Mutation 2: PDF empty (0 bytes)
    empty_pdf = ctx.with_mutation("paper.pdf", b"")
    res2 = rule.evaluate(empty_pdf)
    assert not res2.passed
    assert any("0 bytes" in f.message for f in res2.findings)

    # Mutation 3: Invalid header
    bad_pdf = ctx.with_mutation("paper.pdf", b"NOT_A_PDF_STREAM")
    res3 = rule.evaluate(bad_pdf)
    assert not res3.passed
    assert any("lacks valid %PDF header" in f.message for f in res3.findings)

    # Recovery
    assert rule.evaluate(ctx).passed
