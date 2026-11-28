"""Deterministic converter producing clean, citation-complete, equation-anchored
Markdown reading copies for the Penrose CCC corpus in _ow/penrose/.

Preserves all raw captures (*.tex, *.pdf, raw/penrose_curt_jaimungal_substack_companion_raw_capture.md)
untouched while ensuring:
  1. Every \\cite{...} resolves to explicit numbered citations [[1]](#ref-1), ... with #ref-N links.
  2. Abstracts, metadata, figure diagrams/captions, and full Reference lists are retained.
  3. Every \\label{...} receives an explicit HTML anchor <a id="..."></a> and sequential
     equation/section number matching the LaTeX source, with zero blank lines inside $$ ... $$
     display-math blocks (valid GitHub-Flavored Markdown math).
  4. Inline $ ... $ math spans are masked before prose typography cleanup so primes/second
     derivatives (e.g. \\hat{a}''(t), \\hat{\\Omega}''(t)) are never turned into smart quotes.
  5. Substack video-player HTML chrome and unrelated episode/comment cards are stripped from
     the clean Substack reading copy while preserving the raw capture under _ow/penrose/raw/.
"""

from __future__ import annotations

import re
import shutil
import sys
from pathlib import Path

PENROSE_DIR = Path(__file__).resolve().parent
RAW_DIR = PENROSE_DIR / "raw"


def strip_tex_comments(tex: str) -> str:
    tex = tex.replace("\u00ad", "")
    out_lines: list[str] = []
    for line in tex.splitlines():
        m = re.search(r"(?<!\\)%", line)
        if m:
            kept = line[: m.start()]
            if kept.strip() == "" and line.lstrip().startswith("%"):
                continue
            out_lines.append(kept)
        else:
            out_lines.append(line)
    return "\n".join(out_lines)


def slug_anchor(label: str) -> str:
    return "lbl-" + re.sub(r"[^A-Za-z0-9_.-]+", "-", label)


def compact_math_expr(expr: str) -> str:
    """Collapse internal blank lines and excess indentation inside a single LaTeX math expression."""
    lines = [ln.strip() for ln in expr.replace("\u00ad", "").splitlines() if ln.strip()]
    return " ".join(lines)


def clean_inline_latex(text: str, cite_map: dict[str, int], label_map: dict[str, tuple[str, str]]) -> str:
    text = text.replace("\u00ad", "")

    # Mask display $$...$$ and inline $...$ spans before prose typography substitutions
    math_slots: list[str] = []

    def stash_display_math(m: re.Match[str]) -> str:
        idx = len(math_slots)
        inner = compact_math_expr(m.group(1))
        math_slots.append(f"$$ {inner} $$")
        return f"@@MATHSLOT_{idx}@@"

    def stash_inline_math(m: re.Match[str]) -> str:
        idx = len(math_slots)
        inner = re.sub(r"\s+", " ", m.group(1).strip())
        math_slots.append(f"${inner}$")
        return f"@@MATHSLOT_{idx}@@"

    text = re.sub(r"\$\$(.*?)\$\$", stash_display_math, text, flags=re.S)
    text = re.sub(r"\$([^\$\n]+)\$", stash_inline_math, text)

    def replace_cite_links(m: re.Match[str]) -> str:
        keys = [k.strip() for k in m.group(1).split(",") if k.strip()]
        links = [f"[[{cite_map[k]}]](#ref-{cite_map[k]})" for k in keys]
        return ", ".join(links)

    # Normalize [\cite{PR} ...] / [\cite{PR}, ...] so outer brackets do not collide with [[N]]
    text = re.sub(
        r"\[\s*\\cite\{([^}]+)\}\s*,?\s*([^\[\]\n]*?)\]",
        lambda m: f"({replace_cite_links(m)}, {m.group(2).strip()})" if m.group(2).strip() else replace_cite_links(m),
        text,
    )
    text = re.sub(r"\\cite\{([^}]+)\}", replace_cite_links, text)

    def replace_eqref(m: re.Match[str]) -> str:
        lbl = m.group(1).strip()
        disp, anc = label_map[lbl]
        return f"[({disp})](#{anc})"

    def replace_ref(m: re.Match[str]) -> str:
        lbl = m.group(1).strip()
        disp, anc = label_map[lbl]
        return f"[{disp}](#{anc})"

    text = re.sub(r"\\eqref\{([^}]+)\}", replace_eqref, text)
    text = re.sub(r"\(\\ref\{([^}]+)\}\)", replace_eqref, text)
    text = re.sub(r"\\ref\{([^}]+)\}", replace_ref, text)

    accents = {
        r"{\^i}": "î",
        r"\^i": "î",
        r"{\'a}": "á",
        r"\'a": "á",
        r"{\'i}": "í",
        r"\'i": "í",
        r"{\'e}": "é",
        r"\'e": "é",
        r"{\"o}": "ö",
        r"\"o": "ö",
    }
    for k, v in accents.items():
        text = text.replace(k, v)

    for _ in range(3):
        text = re.sub(r"\{\\it\s+([^{}]+)\}", r"*\1*", text)
        text = re.sub(r"\{\\bf\s+([^{}]+)\}", r"**\1**", text)
        text = re.sub(r"\\emph\{([^{}]+)\}", r"*\1*", text)
        text = re.sub(r"\\textit\{([^{}]+)\}", r"*\1*", text)
        text = re.sub(r"\\textbf\{([^{}]+)\}", r"**\1**", text)

    # Handle symmetrical ''word'' before standard ``word'' quotes
    text = re.sub(r"(?<![A-Za-z0-9])''([^'\n]+?)''", r"“\1”", text)
    text = text.replace("``", "“").replace("''", "”")
    text = text.replace(r"\%", "%")
    text = text.replace(r"\\", " ")
    text = re.sub(r"\\vspace\{[^}]+\}", "", text)
    text = text.replace(r"\noindent", "")
    # Unwrap plain {Title} braces left in bibliography prose
    text = re.sub(r"\{([A-Za-z][^{}\\]*)\}", r"*\1*", text)
    text = text.replace("~", " ")

    paragraphs = re.split(r"\n\s*\n", text.strip())
    cleaned_paras: list[str] = []
    for p in paragraphs:
        if p.startswith("```") or p.startswith("<a ") or p.startswith("#") or p.startswith(">") or p.startswith("- "):
            cleaned_paras.append(re.sub(r"[ \t]+", " ", p).strip())
        else:
            collapsed = re.sub(r"[ \t]+", " ", p.replace("\n", " ")).strip()
            cleaned_paras.append(collapsed)
    result = "\n\n".join(cp for cp in cleaned_paras if cp)

    # Restore stashed math spans verbatim
    for idx, slot in enumerate(math_slots):
        result = result.replace(f"@@MATHSLOT_{idx}@@", slot)
    return result


def expand_macros(tex: str, macros: dict[str, str]) -> str:
    for cmd in sorted(macros.keys(), key=len, reverse=True):
        repl = macros[cmd]
        pattern = re.compile(re.escape(cmd) + r"(?![A-Za-z])")
        tex = pattern.sub(lambda _, r=repl: r, tex)
    return tex


def render_meissner_penrose() -> str:
    tex_path = PENROSE_DIR / "meissner_penrose_2025_physics_of_ccc_arxiv_2503.24263.tex"
    raw_tex = strip_tex_comments(tex_path.read_text(encoding="utf-8"))

    macros = {
        r"\al": r"\alpha",
        r"\be": r"\beta",
        r"\ga": r"\gamma",
        r"\Ga": r"\Gamma",
        r"\de": r"\delta",
        r"\De": r"\Delta",
        r"\eps": r"\varepsilon",
        r"\teps": r"\tilde{\varepsilon}",
        r"\th": r"\theta",
        r"\ka": r"\kappa",
        r"\la": r"\lambda",
        r"\bsi": r"\bar{\sigma}",
        r"\si": r"\sigma",
        r"\Si": r"\Sigma",
        r"\om": r"\omega",
        r"\Om": r"\Omega",
        r"\La": r"\Lambda",
        r"\vphi": r"\varphi",
        r"\na": r"\nabla",
        r"\eti": r"\eta_{\infty}",
        r"\re": r"\mathrm{e}",
        r"\ri": r"\mathrm{i}",
        r"\rd": r"\mathrm{d}",
        r"\nn": r"\nonumber",
        r"\bR": r"\mathbf{R}",
        r"\bC": r"\mathbf{C}",
        r"\bE": r"\mathbf{E}",
        r"\bS": r"\mathbf{S}",
        r"\ra": r"\rightarrow",
        r"\Ra": r"\Rightarrow",
        r"\pa": r"\partial",
        r"\Tr": r"\mathrm{Tr}",
        r"\diag": r"\mathrm{diag}",
    }

    body = raw_tex.split(r"\begin{document}", 1)[1].split(r"\end{document}", 1)[0]
    body = body.replace(r"\beq", r"\begin{equation}").replace(r"\eeq", r"\end{equation}")
    body = body.replace(r"\bea", r"\begin{eqnarray}").replace(r"\eea", r"\end{eqnarray}")
    body = body.replace(r"\bit", r"\begin{itemize}").replace(r"\eit", r"\end{itemize}")
    body = expand_macros(body, macros)

    abs_match = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", body, flags=re.S)
    assert abs_match is not None
    abstract_raw = abs_match.group(1)

    bib_match = re.search(r"\\begin\{thebibliography\}\{[^}]*\}(.*?)\\end\{thebibliography\}", body, flags=re.S)
    assert bib_match is not None
    bib_raw = bib_match.group(1)

    main_body = body[abs_match.end() : bib_match.start()]
    main_body = main_body.replace(r"\maketitle", "")
    main_body = main_body.replace(r"\begin{itemize}", "\n").replace(r"\end{itemize}", "\n")
    main_body = re.sub(r"\\item\s*", "\n\n- ", main_body)
    # Balance source bracket typo `see [\cite{PR} eq(6.7.16), \cite{WP})` before citation expansion
    main_body = main_body.replace(
        r"(sometimes referred to as a ``Killing spinor''; see [\cite{PR} eq(6.7.16), \cite{WP})",
        r"(sometimes referred to as a ``Killing spinor''; see \cite{PR} eq(6.7.16), \cite{WP})",
    )
    main_body = main_body.replace(r"\cite{PR}, section 6.4]", r"(\cite{PR}, section 6.4)")

    bib_splits = re.split(r"\\bibitem\{([^}]+)\}", bib_raw)
    cite_map: dict[str, int] = {}
    bib_entries: list[tuple[int, str, str]] = []
    idx = 1
    for i in range(1, len(bib_splits), 2):
        key = bib_splits[i].strip()
        entry_body = bib_splits[i + 1].strip()
        cite_map[key] = idx
        bib_entries.append((idx, key, entry_body))
        idx += 1

    eq_counter = 0
    label_map: dict[str, tuple[str, str]] = {}
    blocks: list[tuple[str, str]] = []

    token_re = re.compile(
        r"(\\section\{[^}]+\}|\\subsection\{[^}]+\}|\\begin\{equation\}.*?\\end\{equation\}|\\begin\{eqnarray\}.*?\\end\{eqnarray\}|\\begin\{itemize\}.*?\\end\{itemize\})",
        flags=re.S,
    )
    pos = 0
    sec_counter = 0
    roman = ["I", "II", "III", "IV", "V", "VI", "VII", "VIII", "IX", "X"]

    for m in token_re.finditer(main_body):
        if m.start() > pos:
            blocks.append(("prose", main_body[pos : m.start()]))
        tok = m.group(0)
        if tok.startswith(r"\section{"):
            sec_counter += 1
            title = tok[len(r"\section{") : -1].strip()
            sec_num = roman[sec_counter - 1] if sec_counter <= len(roman) else str(sec_counter)
            blocks.append(("section", f"## {sec_num}. {title}"))
        elif tok.startswith(r"\subsection{"):
            title = tok[len(r"\subsection{") : -1].strip()
            blocks.append(("subsection", f"### {title}"))
        elif tok.startswith(r"\begin{itemize}"):
            inner = tok[len(r"\begin{itemize}") : -len(r"\end{itemize}")]
            items = [it.strip() for it in re.split(r"\\item\b", inner) if it.strip()]
            blocks.append(("itemize", "\n".join(f"- {it}" for it in items)))
        elif tok.startswith(r"\begin{equation}"):
            inner = tok[len(r"\begin{equation}") : -len(r"\end{equation}")].strip()
            lbls = re.findall(r"\\label\{([^}]+)\}", inner)
            is_nonum = r"\nonumber" in inner
            inner_clean = compact_math_expr(re.sub(r"\\label\{[^}]+\}", "", inner).replace(r"\nonumber", ""))
            if not is_nonum:
                eq_counter += 1
                anc = slug_anchor(lbls[0]) if lbls else f"eq-mp-{eq_counter}"
                for lbl_item in lbls:
                    label_map[lbl_item] = (str(eq_counter), anc)
                blocks.append(("eq", f'<a id="{anc}"></a>\n$$ {inner_clean} \\tag{{{eq_counter}}} $$'))
            else:
                anc = slug_anchor(lbls[0]) if lbls else f"eq-mp-nonum-{eq_counter}"
                for lbl_item in lbls:
                    label_map[lbl_item] = (str(eq_counter + 1), anc)
                blocks.append(("eq", f'<a id="{anc}"></a>\n$$ {inner_clean} $$'))
        elif tok.startswith(r"\begin{eqnarray}"):
            inner = tok[len(r"\begin{eqnarray}") : -len(r"\end{eqnarray}")].strip()
            lines = [ln.strip() for ln in inner.split(r"\\") if ln.strip()]
            rendered_lines: list[str] = []
            anchors: list[str] = []
            for ln in lines:
                is_nonum = r"\nonumber" in ln
                lbls = re.findall(r"\\label\{([^}]+)\}", ln)
                ln_clean = compact_math_expr(re.sub(r"\\label\{[^}]+\}", "", ln).replace(r"\nonumber", ""))
                ln_clean = re.sub(r"&\s*=\s*&", "&= ", ln_clean)
                ln_clean = re.sub(r"&\s*\\approx\s*&", r"&\\approx ", ln_clean)
                ln_clean = re.sub(r"&\s*\\sim\s*&", r"&\\sim ", ln_clean)
                ln_clean = re.sub(r"&\s*\\equiv\s*&", r"&\\equiv ", ln_clean)
                if not is_nonum:
                    eq_counter += 1
                    anc = slug_anchor(lbls[0]) if lbls else f"eq-mp-{eq_counter}"
                    anchors.append(f'<a id="{anc}"></a>')
                    for lbl_item in lbls:
                        label_map[lbl_item] = (str(eq_counter), anc)
                    rendered_lines.append(f"{ln_clean} \\quad ({eq_counter})")
                else:
                    for lbl_item in lbls:
                        anc = slug_anchor(lbl_item)
                        anchors.append(f'<a id="{anc}"></a>')
                        label_map[lbl_item] = (str(eq_counter + 1), anc)
                    rendered_lines.append(ln_clean)
            anc_prefix = ("\n".join(dict.fromkeys(anchors)) + "\n") if anchors else ""
            joined = " \\\\\n".join(rendered_lines)
            blocks.append(("eq", f"{anc_prefix}$$\n\\begin{{aligned}}\n{joined}\n\\end{{aligned}}\n$$"))
        pos = m.end()
    if pos < len(main_body):
        blocks.append(("prose", main_body[pos:]))

    out: list[str] = [
        "# The Physics of Conformal Cyclic Cosmology",
        "",
        "> **Provenance & Edition Metadata (Clean Reading Derivative)**",
        "> - **Authors:** Krzysztof A. Meissner (University of Warsaw) and Roger Penrose (Mathematical Institute, University of Oxford)",
        "> - **Source:** `arXiv:2503.24263v1 [gr-qc]` (LaTeX header date: `17.03.2025`)",
        "> - **Preserved Raw Files:** [`meissner_penrose_2025_physics_of_ccc_arxiv_2503.24263.tex`](meissner_penrose_2025_physics_of_ccc_arxiv_2503.24263.tex) · [`meissner_penrose_2025_physics_of_ccc_arxiv_2503.24263.pdf`](meissner_penrose_2025_physics_of_ccc_arxiv_2503.24263.pdf)",
        "> - **Conversion Integrity:** Generated deterministically by [`build_clean_reading_copies.py`](build_clean_reading_copies.py) with all 27 bibliography items, inline citation markers `[[1]](#ref-1)`–`[[27]](#ref-27)`, abstract, and all 112 numbered equations (`(1)`–`(112)`, plus 3 `\\nonumber` display blocks, matching `arXiv:2503.24263v1.pdf`).",
        "",
        "## Abstract",
        "",
        clean_inline_latex(abstract_raw, cite_map, label_map),
        "",
    ]

    for kind, content in blocks:
        if kind in ("section", "subsection", "eq"):
            out.append(content)
            out.append("")
        elif kind == "itemize":
            items_out = []
            for line in content.splitlines():
                items_out.append("- " + clean_inline_latex(line[2:], cite_map, label_map))
            out.append("\n".join(items_out))
            out.append("")
        else:
            cleaned = clean_inline_latex(content, cite_map, label_map)
            if cleaned:
                out.append(cleaned)
                out.append("")

    out.append("## References")
    out.append("")
    for num, key, entry in bib_entries:
        entry_formatted = entry.replace(r"\\", "; ")
        entry_formatted = clean_inline_latex(entry_formatted, cite_map, label_map)
        out.append(f'<a id="ref-{num}"></a>**[{num}]** (`{key}`) {entry_formatted}')
        out.append("")

    return "\n".join(out).rstrip() + "\n"


def render_markwell_stevens() -> str:
    tex_path = PENROSE_DIR / "markwell_stevens_2023_toward_fixing_framework_ccc_arxiv_2212.06914.tex"
    raw_tex = strip_tex_comments(tex_path.read_text(encoding="utf-8"))

    macros = {
        r"\gf": r"\check{g}",
        r"\gp": r"\hat{g}",
        r"\tauf": r"\check{\tau}",
        r"\taup": r"\hat{\tau}",
        r"\mmf": r"\check{m}",
        r"\mmp": r"\hat{m}",
        r"\Mf": r"\check{M}",
        r"\Mp": r"\hat{M}",
        r"\kf": r"\check{k}",
        r"\kp": r"\hat{k}",
        r"\tf": r"\check{T}_{ab}",
        r"\tp": r"\hat{T}_{ab}",
        r"\ddf": r"\check{\nabla}",
        r"\ddp": r"\hat{\nabla}",
        r"\df": r"\check{\nabla}",
        r"\dd": r"\nabla",
        r"\op": r"\hat{\Omega}",
        r"\of": r"\check{\Omega}",
        r"\Lambdap": r"\hat{\Lambda}",
        r"\Lambdaf": r"\check{\Lambda}",
        r"\lambdap": r"\hat{\lambda}",
        r"\lambdaf": r"\check{\lambda}",
        r"\Rp": r"\hat{R}",
        r"\Rf": r"\check{R}",
        r"\Gp": r"\hat{G}",
        r"\Gf": r"\check{G}",
        r"\rhop": r"\hat{\rho}",
        r"\rhof": r"\check{\rho}",
        r"\pp": r"\hat{p}",
        r"\pf": r"\check{p}",
        r"\squarep": r"\hat{\square}",
        r"\squaref": r"\check{\square}",
        r"\Tp": r"\hat{T}",
        r"\Tf": r"\check{T}",
        r"\ap": r"\hat{a}",
        r"\af": r"\check{a}",
        r"\jc": r"\check{J}",
        r"\kc": r"\check{K}",
        r"\jh": r"\hat{J}",
        r"\kh": r"\hat{K}",
        r"\Uf": r"\check{U}",
        r"\omegap": r"\hat{\omega}",
        r"\omegaf": r"\check{\omega}",
    }

    springer_bib: list[tuple[int, str, str]] = [
        (1, "penrose2010cycles", "Penrose, R.: *Cycles of Time: An Extraordinary New View of the Universe*. Random House, Manhattan (2010)."),
        (2, "paul2002isotropic", "Tod, K. P.: Isotropic cosmological singularities. In: *The Conformal Structure of Space-Time*, pp. 123–134. Springer, Germany (2002)."),
        (3, "tod2003isotropic", "Tod, K. P.: Isotropic cosmological singularities: other matter models. *Class. Quantum Gravity* **20**(3), 521 (2003)."),
        (4, "hawking1973large", "Hawking, S. W., Ellis, G. F. R.: *The Large Scale Structure of Space-Time*, vol. 1. Cambridge University Press, Cambridge (1973)."),
        (5, "tod2010penrose", "Tod, P.: Penrose’s Weyl curvature hypothesis and conformally-cyclic cosmology. *J. Phys.: Conf. Ser.* **229**, 012013 (2010)."),
        (6, "newman2014fundamental", "Newman, E. T.: A fundamental solution to the CCC equations. *Gen. Relativ. Gravit.* **46**(5), 1–13 (2014)."),
        (7, "tod2015equations", "Tod, P.: The equations of conformal cyclic cosmology. *Gen. Relativ. Gravit.* **47**(3), 1–13 (2015). (`arXiv:1309.7248`)"),
        (8, "nurowski2021poincare", "Nurowski, P.: Poincaré–Einstein approach to Penrose’s conformal cyclic cosmology. *Class. Quantum Gravity* **38**(14), 145004 (2021)."),
        (9, "tod2021conformal", "Tod, P.: Conformal methods in general relativity with application to conformal cyclic cosmology: a minicourse given at the IXth IMLG Warsaw 2018. Preprint `arXiv:2102.02701` (2021)."),
        (10, "penrose1984spinors2", "Penrose, R., Rindler, W.: *Spinors and Space-Time: Volume 2, Spinor and Twistor Methods in Space-Time Geometry*. Cambridge University Press, Cambridge (1984/1986)."),
        (11, "penrose1984spinors", "Penrose, R., Rindler, W.: *Spinors and Space-Time: Volume 1, Two-Spinor Calculus and Relativistic Fields*. Cambridge University Press, Cambridge (1984)."),
        (12, "gurzadyan2013ccc", "Gurzadyan, V. G., Penrose, R.: On CCC-predicted concentric low-variance circles in the CMB sky. *Eur. Phys. J. Plus* **128**(2), 22 (2013). (`arXiv:1302.5162`)"),
        (13, "starobinsky37isotropization", "Starobinsky, A.: Isotropization of arbitrary cosmological expansion given an effective cosmological constant. *Sov. Phys. JETP Lett.* **37**, 66 (1983)."),
    ]
    cite_map = {key: num for num, key, _ in springer_bib}

    body = raw_tex.split(r"\begin{document}", 1)[1].split(r"\backmatter", 1)[0]
    body = expand_macros(body, macros)

    abs_match = re.search(r"\\abstract\{(.*?)\}\s*\\keywords", body, flags=re.S)
    assert abs_match is not None
    abstract_raw = abs_match.group(1)

    main_body = body.split(r"\maketitle", 1)[1]

    label_map: dict[str, tuple[str, str]] = {"fig:crossover": ("1", slug_anchor("fig:crossover"))}
    sec_num = 0
    sub_num = 0
    eq_num = 0
    blocks: list[tuple[str, str]] = []

    token_re = re.compile(
        r"(\\section\*?\{[^\n]+|\\subsection\{[^\n]+|\\begin\{figure\}.*?\\end\{figure\}|\\begin\{subequations\}.*?\\end\{subequations\}|\\begin\{equation\*?\}.*?\\end\{equation\*?\}|\\begin\{align\*?\}.*?\\end\{align\*?\}|\\begin\{gather\}.*?\\end\{gather\})",
        flags=re.S,
    )
    pos = 0
    for m in token_re.finditer(main_body):
        if m.start() > pos:
            blocks.append(("prose", main_body[pos : m.start()]))
        tok = m.group(0)
        if tok.startswith(r"\section"):
            lbl = None
            head_tok = tok.strip()
            if r"\label{" in head_tok:
                head_tok, lbl_rest = head_tok.split(r"\label{", 1)
                lbl = lbl_rest.split("}", 1)[0].strip()
            starred = head_tok.startswith(r"\section*")
            prefix = r"\section*{" if starred else r"\section{"
            title = head_tok[len(prefix) : head_tok.rfind("}")].strip()
            if not starred:
                sec_num += 1
                sub_num = 0
                anc = slug_anchor(lbl) if lbl else f"sec-ms-{sec_num}"
                if lbl:
                    label_map[lbl] = (str(sec_num), anc)
                blocks.append(("heading", f'<a id="{anc}"></a>\n## {sec_num}. {title}'))
            else:
                blocks.append(("heading", f"## {title}"))
        elif tok.startswith(r"\subsection"):
            lbl = None
            head_tok = tok.strip()
            if r"\label{" in head_tok:
                head_tok, lbl_rest = head_tok.split(r"\label{", 1)
                lbl = lbl_rest.split("}", 1)[0].strip()
            title = head_tok[len(r"\subsection{") : head_tok.rfind("}")].strip()
            sub_num += 1
            disp = f"{sec_num}.{sub_num}"
            anc = slug_anchor(lbl) if lbl else f"sec-ms-{sec_num}-{sub_num}"
            if lbl:
                label_map[lbl] = (disp, anc)
            blocks.append(("heading", f'<a id="{anc}"></a>\n### {disp} {title}'))
        elif tok.startswith(r"\begin{figure}"):
            anc = slug_anchor("fig:crossover")
            fig_block = "\n".join(
                [
                    f'<a id="{anc}"></a>',
                    "```text",
                    "                      ┌  - - - - - - - - - - - - - - - - - - - - - -",
                    "                      │                ǧ = Ω̌² g   (future aeon)",
                    "  Bandage region (g) ┤  ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━  Crossover surface C",
                    "                      │                ĝ = Ω̂² g   (past aeon)",
                    "                      └  - - - - - - - - - - - - - - - - - - - - - -",
                    "```",
                    "**Figure 1:** The conformally invariant neighbourhood of the crossover (reconstructed from the source TikZ diagram). A hat ($\\hat{\\cdot}$) denotes quantities in the previous aeon while a check ($\\check{\\cdot}$) denotes quantities in the future aeon.",
                ]
            )
            blocks.append(("fig", fig_block))
        elif tok.startswith(r"\begin{subequations}"):
            eq_num += 1
            inner = re.search(r"\\begin\{align\}(.*?)\\end\{align\}", tok, flags=re.S)
            assert inner is not None
            lines = [ln.strip() for ln in inner.group(1).split(r"\\") if ln.strip()]
            anchors: list[str] = []
            rendered: list[str] = []
            for i_sub, ln in enumerate(lines):
                sub_letter = chr(ord("a") + i_sub)
                disp = f"{eq_num}{sub_letter}"
                lbls = re.findall(r"\\label\{([^}]+)\}", ln)
                ln_clean = compact_math_expr(re.sub(r"\\label\{[^}]+\}", "", ln).replace(r"\nonumber", ""))
                anc = slug_anchor(lbls[0]) if lbls else f"eq-ms-{disp}"
                anchors.append(f'<a id="{anc}"></a>')
                for lbl_item in lbls:
                    label_map[lbl_item] = (disp, anc)
                rendered.append(f"{ln_clean} \\quad ({disp})")
            joined = " \\\\\n".join(rendered)
            blocks.append(("eq", "\n".join(anchors) + f"\n$$\n\\begin{{aligned}}\n{joined}\n\\end{{aligned}}\n$$"))
        elif tok.startswith(r"\begin{equation*}"):
            inner = compact_math_expr(tok[len(r"\begin{equation*}") : -len(r"\end{equation*}")])
            blocks.append(("eq", f"$$ {inner} $$"))
        elif tok.startswith(r"\begin{equation}"):
            inner = tok[len(r"\begin{equation}") : -len(r"\end{equation}")].strip()
            lbls = re.findall(r"\\label\{([^}]+)\}", inner)
            inner_clean = compact_math_expr(re.sub(r"\\label\{[^}]+\}", "", inner))
            if r"\tag{" in inner_clean:
                blocks.append(("eq_retag", f"$$ {inner_clean} $$"))
            else:
                eq_num += 1
                anc = slug_anchor(lbls[0]) if lbls else f"eq-ms-{eq_num}"
                for lbl_item in lbls:
                    label_map[lbl_item] = (str(eq_num), anc)
                blocks.append(("eq", f'<a id="{anc}"></a>\n$$ {inner_clean} \\tag{{{eq_num}}} $$'))
        elif tok.startswith(r"\begin{align*}"):
            raw_inner = tok[len(r"\begin{align*}") : -len(r"\end{align*}")].strip()
            rows = [compact_math_expr(r) for r in raw_inner.split(r"\\") if compact_math_expr(r)]
            joined = " \\\\\n".join(rows)
            blocks.append(("eq", f"$$\n\\begin{{aligned}}\n{joined}\n\\end{{aligned}}\n$$"))
        elif tok.startswith(r"\begin{align}") or tok.startswith(r"\begin{gather}"):
            is_align = tok.startswith(r"\begin{align}")
            env_name = "align" if is_align else "gather"
            inner = tok[len(f"\\begin{{{env_name}}}") : -len(f"\\end{{{env_name}}}")].strip()
            lines = [ln.strip() for ln in inner.split(r"\\") if ln.strip()]
            anchors = []
            rendered = []
            for ln in lines:
                is_nonum = r"\nonumber" in ln
                lbls = re.findall(r"\\label\{([^}]+)\}", ln)
                ln_clean = compact_math_expr(re.sub(r"\\label\{[^}]+\}", "", ln).replace(r"\nonumber", ""))
                if not is_nonum:
                    eq_num += 1
                    anc = slug_anchor(lbls[0]) if lbls else f"eq-ms-{eq_num}"
                    anchors.append(f'<a id="{anc}"></a>')
                    for lbl_item in lbls:
                        label_map[lbl_item] = (str(eq_num), anc)
                    rendered.append(f"{ln_clean} \\quad ({eq_num})")
                else:
                    for lbl_item in lbls:
                        anc = slug_anchor(lbl_item)
                        anchors.append(f'<a id="{anc}"></a>')
                        label_map[lbl_item] = (str(eq_num + 1), anc)
                    rendered.append(ln_clean)
            math_env = "aligned" if is_align else "gathered"
            anc_prefix = ("\n".join(dict.fromkeys(anchors)) + "\n") if anchors else ""
            joined = " \\\\\n".join(rendered)
            blocks.append(("eq", f"{anc_prefix}$$\n\\begin{{{math_env}}}\n{joined}\n\\end{{{math_env}}}\n$$"))
        pos = m.end()
    if pos < len(main_body):
        blocks.append(("prose", main_body[pos:]))

    out: list[str] = [
        "# Toward fixing a framework for conformal cyclic cosmology",
        "",
        "> **Provenance & Edition Metadata (Clean Reading Derivative)**",
        "> - **Authors:** Oliver Markwell and Chris Stevens (Department of Mathematics and Statistics, University of Canterbury, Christchurch, New Zealand)",
        "> - **Published Version:** *General Relativity and Gravitation* **55**, 93 (2023), DOI `10.1007/s10714-023-03142-3` (Open Access, CC BY 4.0) — [`markwell_stevens_2023_toward_fixing_framework_ccc.pdf`](markwell_stevens_2023_toward_fixing_framework_ccc.pdf)",
        "> - **LaTeX Source:** `arXiv:2212.06914` — [`markwell_stevens_2023_toward_fixing_framework_ccc_arxiv_2212.06914.tex`](markwell_stevens_2023_toward_fixing_framework_ccc_arxiv_2212.06914.tex)",
        "> - **Dedication:** *Dedicated to Peter Norman Stevens 1946–2022, who inspired.*",
        "> - **Keywords:** Cosmology, Cyclic cosmology, Conformal infinity, FLRW",
        "> - **Conversion Integrity & Edition Offset Note:** Generated deterministically by [`build_clean_reading_copies.py`](build_clean_reading_copies.py) with the complete abstract, TikZ crossover figure diagram, numbered equations and anchors (`(1)`–`(56d)`), and all 13 Springer Open Access references (`[[1]](#ref-1)`–`[[13]](#ref-13)`). Two minor edition differences between `arXiv:2212.06914.tex` and the typeset Springer PDF (`10.1007/s10714-023-03142-3`): (1) on PDF p. 7 (Sec. 3.1), Springer promoted inline $g_{ab} = -\\hat{a}\\check{a}\\tilde{g}_{ab}$ to display equation `(21)`, shifting arXiv equation numbers `(21)`–`(56d)` (including recalled trace equation `(50)`) to `(22)`–`(57d)` (and `(51)`) in the Springer PDF; (2) in Sec. 7, the arXiv `.tex` phrase `given as a minor side-remark in, was incorrect` was copy-edited in Springer to `given as a minor side-remark, was incorrect`.",
        "",
        "## Abstract",
        "",
        clean_inline_latex(abstract_raw, cite_map, label_map),
        "",
    ]

    for kind, content in blocks:
        if kind == "eq_retag":
            resolved = re.sub(r"\\ref\{([^}]+)\}", lambda m: label_map[m.group(1).strip()][0], content)
            out.append(resolved)
            out.append("")
        elif kind in ("heading", "fig", "eq"):
            out.append(content)
            out.append("")
        else:
            cleaned = clean_inline_latex(content, cite_map, label_map)
            if cleaned:
                out.append(cleaned)
                out.append("")

    out.extend(
        [
            "## Acknowledgments & Declarations",
            "",
            "**Acknowledgments:** The authors wish to thank N. Bishop, J. Frauendiener, A. Goodenbour and P. Tod for useful discussions.",
            "",
            "**Declarations:** Data sharing not applicable to this article as no datasets were generated or analysed during the current study. Open Access under Creative Commons Attribution 4.0 International License (`CC BY 4.0`).",
            "",
            "## References",
            "",
        ]
    )
    for num, key, ref_text in springer_bib:
        out.append(f'<a id="ref-{num}"></a>**[{num}]** (`{key}`) {ref_text}')
        out.append("")

    return "\n".join(out).rstrip() + "\n"


def render_substack_companion() -> str:
    raw_path = RAW_DIR / "penrose_curt_jaimungal_substack_companion_raw_capture.md"
    if not raw_path.is_file():
        raise FileNotFoundError(f"Missing preserved raw Substack capture: {raw_path}")
    raw = raw_path.read_text(encoding="utf-8").replace("\r\n", "\n")

    start_marker = '<div class="body markup" dir="auto">'
    end_marker = '<div class="visibility-check">'
    start_idx = raw.find(start_marker)
    if start_idx == -1:
        raise ValueError("Could not locate article body start marker in raw Substack capture.")
    body_start = start_idx + len(start_marker)
    end_idx = raw.find(end_marker, body_start)
    if end_idx == -1:
        raise ValueError("Could not locate article body end marker in raw Substack capture.")

    body = raw[body_start:end_idx]

    # Remove the Substack Share button DOM widget (retaining Curt Jaimungal's prose and links verbatim).
    body = re.sub(
        r'<div class="captioned-button-wrap".*?class="button primary"><span>Share</span></a>\s*</div>',
        "",
        body,
        flags=re.S,
    )
    # Remove Substack heading-anchor SVG icon blocks.
    body = re.sub(
        r'<div class="pencraft pc-display-flex pc-alignItems-center pc-position-absolute pc-reset header-anchor-parent">.*?class="lucide lucide-link"\s*/>\s*</div>\s*</div>',
        "",
        body,
        flags=re.S,
    )
    # Strip trailing container closing </div> tags left at the end of the body slice.
    body = re.sub(r"(?:\s*</div>\s*)+\Z", "\n", body)
    # Collapse excessive blank lines while preserving extracted wording and links.
    body = re.sub(r"\n{3,}", "\n\n", body).strip()

    header = (
        "# Curt Jaimungal Substack Companion Post — *Roger Penrose: “My Crazy Idea That Explains the Universe”*\n\n"
        "> **Provenance & Scope Notice (Extracted Host Post Body)**\n"
        "> - **Author:** Curt Jaimungal (*Theories of Everything*, Substack post accompanying *Roger Penrose: “My Crazy Idea That Explains the Universe”*)\n"
        "> - **Source URL:** `https://curtjaimungal.substack.com/p/roger-penrose-why-the-big-bang-was`\n"
        "> - **Preserved Raw Capture:** [`raw/penrose_curt_jaimungal_substack_companion_raw_capture.md`](raw/penrose_curt_jaimungal_substack_companion_raw_capture.md)\n"
        "> - **Extraction Method:** Mechanically extracted from `<div class=\"body markup\" dir=\"auto\">` in the preserved raw page capture, removing Substack's inline Share-button widget, heading-anchor SVG icons, video-player chrome, discussion widgets, and unrelated episode cards, with zero added commentary. The extracted post body is the host's announcement and link list (retaining Jaimungal's phrasing verbatim), not verbatim remarks by Roger Penrose."
    )
    return header + "\n\n---\n\n" + body + "\n"


def write_all_outputs() -> None:
    RAW_DIR.mkdir(parents=True, exist_ok=True)
    companion_path = PENROSE_DIR / "penrose_curt_jaimungal_substack_companion.md"
    raw_backup = RAW_DIR / "penrose_curt_jaimungal_substack_companion_raw_capture.md"
    if not raw_backup.is_file():
        shutil.copyfile(companion_path, raw_backup)

    (PENROSE_DIR / "meissner_penrose_2025_physics_of_ccc.md").write_text(
        render_meissner_penrose(), encoding="utf-8", newline="\n"
    )
    (PENROSE_DIR / "markwell_stevens_2023_toward_fixing_framework_ccc.md").write_text(
        render_markwell_stevens(), encoding="utf-8", newline="\n"
    )
    companion_path.write_text(render_substack_companion(), encoding="utf-8", newline="\n")


def verify_outputs(check_sync: bool = False) -> None:
    expected_map = {
        "meissner_penrose_2025_physics_of_ccc.md": render_meissner_penrose(),
        "markwell_stevens_2023_toward_fixing_framework_ccc.md": render_markwell_stevens(),
    }
    for rel, expected_text in expected_map.items():
        p = PENROSE_DIR / rel
        t = p.read_text(encoding="utf-8")
        if check_sync and t != expected_text:
            raise AssertionError(f"{rel} is out of sync with build_clean_reading_copies.py")
        if "\u00ad" in t:
            raise AssertionError(f"{rel} contains soft-hyphen U+00AD characters")
        leftovers = re.findall(r"\\(?:cite|ref|eqref|label|section|subsection|bibitem)\b", t)
        if leftovers:
            raise AssertionError(f"{rel} still contains unconverted LaTeX cross-reference macros: {leftovers}")
        ids = set(re.findall(r'<a id="([^"]+)"', t))
        hrefs = set(re.findall(r"\]\(#([^)]+)\)", t))
        broken = hrefs - ids
        if broken:
            raise AssertionError(f"{rel} contains broken internal anchors: {sorted(broken)}")
        if "## Abstract" not in t or "## References" not in t:
            raise AssertionError(f"{rel} missing Abstract or References section")

        # Verify GFM display-math integrity (zero blank lines or smart quotes inside $$ ... $$)
        for m in re.finditer(r"\$\$(.*?)\$\$", t, flags=re.S):
            inner = m.group(1)
            if "\n\n" in inner or "\n \n" in inner:
                ln_no = t[: m.start()].count("\n") + 1
                raise AssertionError(f"{rel}:{ln_no} contains blank line inside $$ ... $$ display math block")
            if "\u201c" in inner or "\u201d" in inner:
                ln_no = t[: m.start()].count("\n") + 1
                raise AssertionError(f"{rel}:{ln_no} contains smart quotes inside $$ ... $$ display math block")

        # Verify inline $ ... $ math integrity (zero smart quotes corrupting primes/derivatives)
        t_no_disp = re.sub(r"\$\$.*?\$\$", lambda m: "\n" * m.group(0).count("\n"), t, flags=re.S)
        for ln_no, ln in enumerate(t_no_disp.splitlines(), start=1):
            for m in re.finditer(r"\$([^\$\n]+)\$", ln):
                if "\u201c" in m.group(1) or "\u201d" in m.group(1):
                    raise AssertionError(f"{rel}:{ln_no} contains smart quote inside inline math: {m.group(0)}")

        # Verify zero leftover LaTeX backslashes outside math and fenced/inline code
        t_no_code = re.sub(r"```.*?```", "", t_no_disp, flags=re.S)
        t_no_code = re.sub(r"`[^`\n]+`", "", t_no_code)
        t_no_math = re.sub(r"\$[^\$\n]+\$", "", t_no_code)
        if "\\" in t_no_math:
            raise AssertionError(f"{rel} contains uncleaned backslash outside math/code")

        print(f"Verified {rel}: {len(ids)} anchors, {len(hrefs)} resolved links, 0 GFM math or macro defects.")

    comp_path = PENROSE_DIR / "penrose_curt_jaimungal_substack_companion.md"
    comp = comp_path.read_text(encoding="utf-8")
    if check_sync and comp != render_substack_companion():
        raise AssertionError("penrose_curt_jaimungal_substack_companion.md is out of sync with build_clean_reading_copies.py")
    if "\n---\n" not in comp:
        raise AssertionError("Substack companion missing provenance/body separator.")
    comp_body = comp.split("\n---\n", 1)[1]
    if "<div" in comp_body or "</div>" in comp_body or "shows-video-player" in comp_body or "SubscribeWidget" in comp_body or "data:image/svg+xml" in comp_body:
        raise AssertionError("Substack companion extracted body still contains scraped page chrome or HTML div widgets.")
    for unattributed in ("Ivor Robinson", "Dennis Sciama", "Eugene Wigner", "spontaneous-heating", "non-computability"):
        if unattributed in comp:
            raise AssertionError(f"Substack companion contains unattributed editorial addition: {unattributed}")
    for marker in (
        "Brand new 2 hour interview with Sir Roger Penrose",
        "## Links Mentioned",
        "### Prior TOE Episodes",
        "### Books",
        "### Papers",
    ):
        if marker not in comp:
            raise AssertionError(f"Substack companion missing extracted source marker: {marker}")
    if not (RAW_DIR / "penrose_curt_jaimungal_substack_companion_raw_capture.md").is_file():
        raise AssertionError("Missing preserved raw Substack capture.")


def main() -> int:
    check_only = "--check-only" in sys.argv
    if not check_only:
        write_all_outputs()
    verify_outputs(check_sync=True)
    print("PENROSE_CLEAN_BUILD=PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
