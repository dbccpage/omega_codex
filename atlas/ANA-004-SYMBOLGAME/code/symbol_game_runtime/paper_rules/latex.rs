//! LaTeX and PDF rules. AuthorityEffect: None.

use super::text::{splitlines, strip};
use super::*;
use std::collections::BTreeSet;

const LATEX_PDF: &str = "LATEX_PDF";

pub static RULES: [Rule; 5] = [
    Rule {
        meta: Meta {
            id: "R_NO_MAKETITLE",
            name: "No \\maketitle Invariant (Centered Header Block)",
            category: LATEX_PDF,
            severity: Severity::Blocker,
            description: "LaTeX monograph must avoid \\maketitle and automatic horizontal rules, using a centered metadata block.",
        },
        evaluate: no_maketitle,
    },
    Rule {
        meta: Meta {
            id: "R_NO_TOC",
            name: "No \\tableofcontents Invariant",
            category: LATEX_PDF,
            severity: Severity::Blocker,
            description: "LaTeX monograph must avoid \\tableofcontents to prevent blank/unpopulated TOC page insertions.",
        },
        evaluate: no_toc,
    },
    Rule {
        meta: Meta {
            id: "R_CITATION_BIJECTION",
            name: "Citation-Bibliography Bijection",
            category: LATEX_PDF,
            severity: Severity::Blocker,
            description: "Every \\cite{key} in LaTeX monograph must resolve to an explicit \\bibitem{key}.",
        },
        evaluate: citation_bijection,
    },
    Rule {
        meta: Meta {
            id: "R_LANDSCAPE_TABLES",
            name: "Landscape Table Width Discipline",
            category: LATEX_PDF,
            severity: Severity::Major,
            description: "Wide comparative tables with >= 6 columns must be typeset in landscape orientation.",
        },
        evaluate: landscape_tables,
    },
    Rule {
        meta: Meta {
            id: "R_PDF_RENDERABLE",
            name: "Rendered PDF Manuscript Integrity",
            category: LATEX_PDF,
            severity: Severity::Blocker,
            description: "Deposited PDF monograph must exist, be non-empty, and contain a valid %PDF header.",
        },
        evaluate: pdf_renderable,
    },
];

type R = Result<Outcome, RuleRefusal>;

fn no_tex(m: &Meta) -> Outcome {
    fail(
        vec![Finding::new(
            m,
            "No primary .tex source file found in package root.",
        )],
        no_details(),
    )
}

/// `re.sub(r"(?<!\\)%.*$", "", line)`: drop from the first unescaped `%`.
fn code_part(line: &str) -> &str {
    let bytes = line.as_bytes();
    for (i, b) in bytes.iter().enumerate() {
        if *b == b'%' && (i == 0 || bytes[i - 1] != b'\\') {
            return strip(&line[..i]);
        }
    }
    strip(line)
}

fn forbid_command(m: &Meta, ctx: &Package, command: &str, label: &str, fix: &str) -> Outcome {
    let Some(tex) = ctx.primary_tex() else {
        return no_tex(m);
    };
    let content = ctx.read_text(tex);
    let mut findings = Vec::new();
    for (i, line) in splitlines(&content).into_iter().enumerate() {
        if code_part(strip(line)).contains(command) {
            findings.push(
                Finding::new(m, format!("Illegal {label} invocation on line {}", i + 1))
                    .at(tex)
                    .line(i + 1)
                    .fix(fix),
            );
        }
    }
    verdict(findings, no_details())
}

fn no_maketitle(m: &Meta, ctx: &Package, _: &Facts) -> R {
    Ok(forbid_command(
        m,
        ctx,
        "\\maketitle",
        "\\maketitle",
        "Replace \\maketitle with an explicit \\begin{center} ... \\end{center} header block.",
    ))
}

fn no_toc(m: &Meta, ctx: &Package, _: &Facts) -> R {
    Ok(forbid_command(
        m,
        ctx,
        "\\tableofcontents",
        "\\tableofcontents",
        "Remove \\tableofcontents; use clean section hierarchy directly.",
    ))
}

text::re!(cite, r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}");
text::re!(bibitem, r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}");
text::re!(tabular, r"\\begin\{tabular\}\{([^}]+)\}");

fn citation_bijection(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let Some(tex) = ctx.primary_tex() else {
        return Ok(no_tex(m));
    };
    let content = ctx.read_text(tex);
    let mut cited = BTreeSet::new();
    let mut bib = BTreeSet::new();
    for line in splitlines(&content) {
        let line = strip(line);
        if line.starts_with('%') {
            continue;
        }
        for caps in cite().captures_iter(line) {
            for key in caps[1].split(',') {
                let key = strip(key);
                if !key.is_empty() {
                    cited.insert(key.to_owned());
                }
            }
        }
        for caps in bibitem().captures_iter(line) {
            let key = strip(&caps[1]);
            if !key.is_empty() {
                bib.insert(key.to_owned());
            }
        }
    }
    let findings: Vec<Finding> = cited
        .iter()
        .filter(|k| !bib.contains(*k))
        .map(|k| {
            Finding::new(
                m,
                format!("Citation key '{k}' has no matching \\bibitem in bibliography."),
            )
            .at(tex)
            .fix(format!(
                "Add \\bibitem{{{k}}} to the bibliography or correct the citation key."
            ))
        })
        .collect();
    Ok(verdict(
        findings,
        json!({ "cited_count": cited.len(), "bib_count": bib.len() }),
    ))
}

fn landscape_tables(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let Some(tex) = ctx.primary_tex() else {
        return Ok(pass(no_details()));
    };
    let content = ctx.read_text(tex);
    let has_pdflscape = content.contains("pdflscape");
    let mut in_landscape = false;
    let mut findings = Vec::new();
    for (i, line) in splitlines(&content).into_iter().enumerate() {
        if line.contains("\\begin{landscape}") {
            in_landscape = true;
        } else if line.contains("\\end{landscape}") {
            in_landscape = false;
        }
        if let Some(caps) = tabular().captures(line) {
            if in_landscape {
                continue;
            }
            let spec = caps[1].replace('|', "").replace(' ', "").replace("@{}", "");
            let columns = spec.chars().filter(|c| "lcrpmbX".contains(*c)).count();
            if columns >= 6 {
                findings.push(
                    Finding::new(
                        m,
                        format!("Wide table with {columns} columns typeset in portrait mode on line {}", i + 1),
                    )
                    .at(tex)
                    .line(i + 1)
                    .fix("Wrap table in \\begin{landscape} ... \\end{landscape} using \\usepackage{pdflscape}."),
                );
            }
        }
    }
    Ok(verdict(findings, json!({ "has_pdflscape": has_pdflscape })))
}

fn pdf_renderable(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let Some(pdf) = ctx.primary_pdf() else {
        return Ok(fail(
            vec![Finding::new(
                m,
                "[TEX_PDF_HASH_DESYNCHRONIZATION] No primary .pdf compiled monograph found in package root or docs/.",
            )
            .fix("Compile LaTeX source via xelatex to produce the publication PDF.")],
            no_details(),
        ));
    };
    let bytes = ctx.read_bytes(pdf);
    let tag = "[TEX_PDF_HASH_DESYNCHRONIZATION]";
    if bytes.is_empty() {
        return Ok(fail(
            vec![Finding::new(m, format!("{tag} PDF file '{pdf}' is 0 bytes (empty).")).at(pdf)],
            no_details(),
        ));
    }
    if !bytes.starts_with(b"%PDF-") {
        return Ok(fail(
            vec![Finding::new(
                m,
                format!("{tag} PDF file '{pdf}' lacks valid %PDF header signature."),
            )
            .at(pdf)],
            no_details(),
        ));
    }
    if ctx.has_directory() && bytes.len() < 1024 {
        return Ok(fail(
            vec![Finding::new(
                m,
                format!(
                    "{tag} PDF file '{pdf}' is corrupted or empty (< 1KB; {} bytes).",
                    bytes.len()
                ),
            )
            .at(pdf)
            .fix("Recompile LaTeX source to ensure a complete, non-truncated PDF.")],
            no_details(),
        ));
    }
    Ok(pass(json!({ "pdf_path": pdf, "bytes": bytes.len() })))
}
