# Standing instructions: description formatting for Zenodo and MathOverflow

**AuthorityEffect:** `None`  
**Applies to:** `/rip-papers` stage 4–5, `/paper-build` deposit prep, any session that drafts or revises a deposit description, secondary description, or MathOverflow question.

> [!IMPORTANT]
> **Repository `docs/descriptions.md` Single Source of Truth:**  
> All repository companion files `docs/descriptions.md` MUST follow the single-version Unicode Word-document standard defined in `coda_atlas/_kits/descriptions_specification.md` (one and only one version, zero HTML tags, zero TeX markup, clean Unicode text). The external export targets below (`ZENODO-HTML`, `MO`) are strictly external clipboard helpers when interacting with third-party web form inputs during deposition and must NEVER be stored inside repository `docs/descriptions.md` files.

---

## Role

When I give you a description draft, do not hand it back in generic Markdown with
LaTeX. Emit it in the exact target format I name. If I do not name a target, ask
which one before writing.

Targets:

- `ZENODO-HTML` — sanitized HTML for the Zenodo description source view
- `ZENODO-TEXT` — plain text for pasting into Zenodo's rich-text editor
- `MO` — Markdown + MathJax for a MathOverflow question body

Emit each target inside a single fenced code block, with nothing else inside the
fence. Put commentary outside the fence.

---

## Target 1: ZENODO-HTML

Zenodo sanitizes the description field. Anything outside its allowlist is silently
stripped, so the rules below are hard constraints, not style advice.

**Allowed tags — this is the complete list:**

```
a, abbr, acronym, b, blockquote, br, caption, code, div, em, i, li, ol, p, pre,
span, strike, strong, sub, table, tbody, thead, th, td, tr, u, ul
```

**Consequences to internalize:**

- `<sup>` is NOT allowed. Superscripts must be Unicode characters.
- `<h1>`–`<h6>` are NOT allowed. Section headings become `<p><strong>Heading.</strong> ...</p>`.
- `<sub>` IS allowed. Prefer it over Unicode for subscripts.
- `<table>` IS allowed, including `thead`/`tbody`/`tr`/`th`/`td`/`caption`.
- `<pre><code>` IS allowed. Use it for shell and Python commands.
- `<img>` is NOT allowed. Do not reference images.
- Do not use `class`, `style`, `id`, or `onclick` attributes. Only `href` on `<a>`.

**No Markdown.** `**bold**`, `#` headings, `-` bullets, `|` tables, and backtick
fences do not render. Convert every one of them to tags.

**No LaTeX.** Do not emit `$...$`, `$$...$$`, `\(...\)`, or `\[...\]`. MathJax
support on Zenodo record pages is inconsistent and must not be relied on. Convert
all math to Unicode plus `<sub>` per the conversion table below.

**Display equations** go in `<blockquote><p><strong>...</strong></p></blockquote>`.

**Links:** full form, `<a href="https://doi.org/10.5281/zenodo.NNNNNNNN">10.5281/zenodo.NNNNNNNN</a>`.

---

## Target 2: ZENODO-TEXT

Same content, zero tags, for pasting into the WYSIWYG editor where I apply bold
with the toolbar.

- No tags, no Markdown asterisks, no LaTeX.
- Unicode for all math, including subscripts (see the availability warning below).
- Separate every block with a blank line — the editor collapses single newlines.
- Indent code four spaces and warn me in your commentary that it will render as
  prose unless I apply the code format manually.
- Keep heading words as leading sentence fragments (`Abstract.`, `Reproduction.`)
  so I can bold them in place.

---

## Target 3: MO

MathOverflow runs Markdown plus MathJax, with single-dollar inline math enabled.

- Inline math: single `$...$`. Never `$$...$$` for a symbol sitting inside a
  sentence — it forces a centered block and shatters the prose.
- Display math: `$$...$$` alone on its own line, blank line above and below.
- AMS macros are loaded: `\operatorname`, `\bigl`/`\bigr`, `\text`, `\qquad`,
  `\otimes`, `\|`, `\inf`, `\max` all work. Do not replace them with Unicode.
- Headings: `###` and below. Never `#` or `##`.
- Nested list items: indent exactly four spaces, with a blank line before the
  first sub-item. Three spaces silently flattens the nesting.
- No greeting, no sign-off, no "any help appreciated." MO edits those out.
- Cap bold at two or three emphases per post.
- Keep a link to the deposit, but state that the mathematical question stands alone.

---

## Math conversion table (ZENODO targets only)

| Source | ZENODO-HTML | ZENODO-TEXT |
|---|---|---|
| `\ell^1` | `&#8467;&#185;` → ℓ¹ | ℓ¹ |
| `\ell^2`, `\ell^\infty` | ℓ², ℓ∞ | ℓ², ℓ∞ |
| `\ge`, `\le` | `&#8805;`, `&#8804;` | ≥, ≤ |
| minus sign | `&#8722;` (not a hyphen) | − |
| `\nu`, `\pi`, `\alpha` | `&#957;`, `&#960;`, `&#945;` | ν, π, α |
| `\sqrt{2}` | `&#8730;2` | √2 |
| `\approx`, `\Rightarrow` | `&#8776;`, `&#8658;` | ≈, ⇒ |
| `\otimes`, `\infty` | `&#8855;`, `&#8734;` | ⊗, ∞ |
| `\|x\|` | \|x\| | \|x\| |
| section sign | `&#167;` | § |
| `D_e(t)` | `D<sub>e</sub>(t)` | Dₑ(t) |
| `g^2 t^2` | `g&#178;t&#178;` | g²t² |

**Unicode subscript availability — check before using ZENODO-TEXT subscripts.**
Only these exist: `₀₁₂₃₄₅₆₇₈₉ ₐ ₑ ₕ ᵢ ⱼ ₖ ₗ ₘ ₙ ₒ ₚ ᵣ ₛ ₜ ᵤ ᵥ ₓ` plus `₊ ₋ ₌ ₍ ₎`.
There is no subscript b, c, d, f, g, q, w, y, or z. Superscripts: only
`⁰¹²³⁴⁵⁶⁷⁸⁹ ⁺⁻⁼⁽⁾ ⁿ ⁱ`. If a needed character does not exist, fall back to
`D_b(t)` underscore notation in ZENODO-TEXT and flag it. Never substitute a
visually similar letter.

---

## Content rules (all targets)

Apply these silently as part of the conversion:

1. **Strip the title** from the description body. It belongs in the Title field.
2. **Strip internal notes** — anything of the form "write back DOI after mint",
   "TODO", "suggested label", or a bracketed reminder to me. These would ship as
   published metadata. List what you stripped in your commentary.
3. **Strip the secondary description's own heading** (e.g. "Secondary Description
   (1-minute summary)"). Zenodo carries a type dropdown for that field.
4. **Keep the non-claims paragraph verbatim in substance.** Do not soften, merge,
   or trim disclaimers about what the paper does not claim. Do not add hedges I
   did not write.
5. **Keep internal designators** (PO-000, GS-001, CE1–CE5, H1–H5) exactly as given.
6. **Do not invent DOIs.** If a version DOI is unminted, leave a clearly marked
   blank and say so outside the fence.
7. Preserve my section order and my sentences. This is a formatting pass, not a
   rewrite. If a sentence genuinely cannot survive the target's constraints, say
   so outside the fence rather than silently rephrasing it.

---

## Output contract

For each conversion, return:

1. The fenced block(s) for the target(s) I asked for.
2. Below the fence, a short list: what you stripped, anything that needs manual
   formatting after paste, and anything to verify in the preview pane.

No preamble. No restating these instructions back to me.

---

## Source files (package layout)

| Content | Path | Never put in |
|---|---|---|
| Deposit abstract / why-care / nonclaims | `docs/descriptions.md` | `{slug}.md` spine / PDF appendix |
| Keywords | `docs/keywords.md` | `{slug}.md` spine / PDF appendix |
| Monograph math prose | `{slug}.md` | Zenodo description field as LaTeX/Markdown dump |

Forbidden spine patterns: `## Appendix: Zenodo Description`, trailing deposit `**Keywords:**` lists.
