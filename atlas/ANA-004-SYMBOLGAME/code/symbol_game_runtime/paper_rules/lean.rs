//! Lean 4 package rules. AuthorityEffect: None.

use super::text::{splitlines, strip};
use super::*;

const LEAN4: &str = "LEAN4";

pub static RULES: [Rule; 8] = [
    Rule {
        meta: Meta {
            id: "R_LEAN_LAKE_CONFIG",
            name: "Lean 4 Lake Configuration Structure",
            category: LEAN4,
            severity: Severity::Blocker,
            description: "Claimed Lean 4 project must have a top-level lakefile.lean and lake-manifest.json under lean4/.",
        },
        evaluate: lake_config,
    },
    Rule {
        meta: Meta {
            id: "R_LEAN_TOOLCHAIN_PINNED",
            name: "Lean Toolchain Pinning",
            category: LEAN4,
            severity: Severity::Blocker,
            description: "lean4/lean-toolchain must declare a pinned Lean 4 release version or commit hash.",
        },
        evaluate: toolchain_pinned,
    },
    Rule {
        meta: Meta {
            id: "R_LEAN_NO_ESCAPE_HATCHES",
            name: "Zero Proof Escape Hatches (No Sorry / Admit)",
            category: LEAN4,
            severity: Severity::Blocker,
            description: "All formal Lean 4 proof terms must be complete with zero sorry or admit statements.",
        },
        evaluate: no_escape_hatches,
    },
    Rule {
        meta: Meta {
            id: "R_LEAN_AXIOM_REPORT",
            name: "Axiom Report Honesty & Cleanliness",
            category: LEAN4,
            severity: Severity::Major,
            description: "lean4/axiom_report.txt must exist, be non-empty, and contain zero host architecture triples.",
        },
        evaluate: axiom_report,
    },
    Rule {
        meta: Meta {
            id: "R_LEAN_AXIOM_REPORT_FIDELITY",
            name: "Lean Axiom Report Per-Declaration Fidelity",
            category: LEAN4,
            severity: Severity::Blocker,
            description: "lean4/axiom_report.txt must record genuine per-declaration dependencies with fully qualified target names, use LF-only line endings, and never assign blanket axiom sets to definitional proofs.",
        },
        evaluate: axiom_report_fidelity,
    },
    Rule {
        meta: Meta {
            id: "R_LEAN_NONVACUOUS_PREMISES",
            name: "Lean Nonvacuous Carrier Premises Discipline",
            category: LEAN4,
            severity: Severity::Major,
            description: "Lean modules defining Lie brackets over commutative rings where [A, B] = 0 identically must not claim to mechanize non-zero commutator defect rates without explicit zero-commutator toy qualification.",
        },
        evaluate: nonvacuous_premises,
    },
    Rule {
        meta: Meta {
            id: "R_LEAN_STATEMENT_SCOPE_MATCH",
            name: "Lean Formal Statement Scope Match Discipline",
            category: LEAN4,
            severity: Severity::Major,
            description: "Structured hypothesis records titled or described as double-commutator bounds must not contain merely coefficient nonnegativity without an actual bounded commutator quantity, unless explicitly scoped to factor nonnegativity arithmetic.",
        },
        evaluate: statement_scope,
    },
    Rule {
        meta: Meta {
            id: "R_LEAN_SCALE_BOUND_PREMISE",
            name: "Lean Scale Bound Premise Binding Discipline",
            category: LEAN4,
            severity: Severity::Blocker,
            description: "Extrinsic acceleration bounds must not require a fixed positive scalar a_e > 0 to satisfy a_e <= C * g^2 for all g > 0, which forces a_e = 0 by contradiction. Quarantined parked drafts must be clearly documented as non-claim-bearing.",
        },
        evaluate: scale_bound,
    },
];

type R = Result<Outcome, RuleRefusal>;

fn lean_files(ctx: &Package) -> Vec<&String> {
    ctx.list_paths()
        .iter()
        .filter(|p| p.starts_with("lean4/") && p.ends_with(".lean"))
        .collect()
}

fn lake_config(m: &Meta, ctx: &Package, _: &Facts) -> R {
    if lean_files(ctx).is_empty() {
        return Ok(pass(json!({ "lean_present": false })));
    }
    let mut findings = Vec::new();
    if !ctx.has_file("lean4/lakefile.lean") {
        findings.push(
            Finding::new(m, "Missing 'lean4/lakefile.lean' in Lean 4 kernel root.")
                .at("lean4/lakefile.lean"),
        );
    }
    if !ctx.has_file("lean4/lake-manifest.json") {
        findings.push(
            Finding::new(m, "Missing 'lean4/lake-manifest.json' lockfile.")
                .at("lean4/lake-manifest.json"),
        );
    }
    Ok(verdict(findings, json!({ "lean_present": true })))
}

fn toolchain_pinned(m: &Meta, ctx: &Package, _: &Facts) -> R {
    if lean_files(ctx).is_empty() {
        return Ok(pass(json!({ "lean_present": false })));
    }
    let path = "lean4/lean-toolchain";
    if !ctx.has_file(path) {
        return Ok(fail(
            vec![Finding::new(m, "Missing 'lean4/lean-toolchain' file.")
                .at(path)
                .fix("Add lean4/lean-toolchain specifying the pinned Lean version (e.g. leanprover/lean4:v4.13.0).")],
            no_details(),
        ));
    }
    let content = ctx.read_text(path);
    let content = strip(&content);
    if content.is_empty() {
        return Ok(fail(
            vec![Finding::new(m, "'lean4/lean-toolchain' is empty.").at(path)],
            no_details(),
        ));
    }
    Ok(pass(json!({ "toolchain": content })))
}

text::re!(sorry, r"\b(sorry|admit)\b");
text::re!(
    platform_triple,
    r"\b(windows-gnu|linux-gnu|darwin|x86_64-|aarch64-)\b"
);

fn no_escape_hatches(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let files = lean_files(ctx);
    let mut findings = Vec::new();
    for p in &files {
        let content = ctx.read_text(p);
        for (i, line) in splitlines(&content).into_iter().enumerate() {
            let line = strip(line);
            if line.starts_with("--") {
                continue;
            }
            if let Some(caps) = sorry().captures(line) {
                findings.push(
                    Finding::new(
                        m,
                        format!(
                            "Illegal proof escape hatch '{}' on line {} in '{p}'",
                            &caps[1],
                            i + 1
                        ),
                    )
                    .at(p.as_str())
                    .line(i + 1)
                    .fix("Complete the formal proof term or retire the unproven lemma."),
                );
            }
        }
    }
    Ok(verdict(findings, json!({ "lean_file_count": files.len() })))
}

fn axiom_report(m: &Meta, ctx: &Package, _: &Facts) -> R {
    if lean_files(ctx).is_empty() {
        return Ok(pass(json!({ "lean_present": false })));
    }
    let path = "lean4/axiom_report.txt";
    if !ctx.has_file(path) {
        return Ok(fail(
            vec![Finding::new(m, "Missing 'lean4/axiom_report.txt' file.")
                .at(path)
                .fix(
                    "Generate lean4/axiom_report.txt by executing #print axioms on core theorems.",
                )],
            no_details(),
        ));
    }
    let content = ctx.read_text(path);
    let content = strip(&content);
    if content.is_empty() {
        return Ok(fail(
            vec![Finding::new(m, "'lean4/axiom_report.txt' is empty.").at(path)],
            no_details(),
        ));
    }
    if let Some(caps) = platform_triple().captures(content) {
        return Ok(fail(
            vec![Finding::new(
                m,
                format!("Axiom report contains host platform triple: '{}'", &caps[1]),
            )
            .at(path)
            .fix("Strip compiler environment triples from formal axiom reports.")],
            no_details(),
        ));
    }
    Ok(pass(json!({ "axiom_report_bytes": content.len() })))
}

const DEFINITIONAL: [&str; 2] = [
    "AuthorizationBoundary.extra_recovers_negative",
    "PO000ProjectionFactor.residual_not_coboundary_without_adapter",
];
const UNQUALIFIED: [&str; 3] = ["first_order_k1", "double_factor_k1", "double_factor_k2"];

fn axiom_report_fidelity(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let path = "lean4/axiom_report.txt";
    if !ctx.has_file(path) {
        return Ok(pass(json!({ "lean_present": false })));
    }
    let mut findings = Vec::new();
    if ctx.read_bytes(path).windows(2).any(|w| w == b"\r\n") {
        findings.push(
            Finding::new(
                m,
                "lean4/axiom_report.txt contains Windows CRLF line endings; must use LF only.",
            )
            .at(path)
            .fix("Normalize line endings to LF before hashing and publication."),
        );
    }
    let content = ctx.read_text(path);
    for theorem in DEFINITIONAL {
        let pattern = regex::Regex::new(&format!(
            r#"['"]?{}['"]?\s+depends on axioms:\s*\[([^\]]+)\]"#,
            regex::escape(theorem)
        ))
        .expect("escaped pattern");
        if let Some(caps) = pattern.captures(&content) {
            let axioms: Vec<&str> = caps[1]
                .split(',')
                .map(strip)
                .filter(|a| !a.is_empty())
                .collect();
            if axioms
                .iter()
                .any(|a| matches!(*a, "Classical.choice" | "Quot.sound" | "propext"))
            {
                let listed: Vec<String> = axioms.iter().map(|a| format!("'{a}'")).collect();
                findings.push(
                    Finding::new(
                        m,
                        format!(
                            "Axiom report assigns blanket axioms [{}] to definitional theorem '{theorem}', which is proved without axioms.",
                            listed.join(", ")
                        ),
                    )
                    .at(path)
                    .fix("Regenerate axiom report from actual #print axioms query results."),
                );
            }
        }
    }
    for short in UNQUALIFIED {
        let pattern = regex::Regex::new(&format!(
            r#"(?m)^['"]?{}['"]?\s+depends on axioms:"#,
            regex::escape(short)
        ))
        .expect("escaped pattern");
        if pattern.is_match(&content) {
            findings.push(
                Finding::new(
                    m,
                    format!("Axiom report stores bare unqualified name '{short}' without its defining module namespace."),
                )
                .at(path)
                .fix("Store fully qualified declaration identities in the axiom report census."),
            );
        }
    }
    Ok(verdict(findings, no_details()))
}

fn nonvacuous_premises(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut findings = Vec::new();
    for p in lean_files(ctx) {
        let content = ctx.read_text(p);
        if content.contains("bracket")
            && (content.contains("(A B : ℝ)") || content.contains("(A B : Real)"))
            && content.contains("doubleBracket")
            && content.contains("≠ 0")
        {
            let low = content.to_lowercase();
            if !low.contains("toy") && !low.contains("zero-commutator") {
                findings.push(
                    Finding::new(
                        m,
                        format!("File '{p}' defines a real-scalar commutator bracket that vanishes identically ([A,B]=0), but assumes non-zero double bracket without explicit toy control qualification."),
                    )
                    .at(p.as_str())
                    .fix("Qualify the module as an explicit commutative zero-bracket toy control."),
                );
            }
        }
    }
    Ok(verdict(findings, no_details()))
}

fn statement_scope(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut findings = Vec::new();
    for p in lean_files(ctx) {
        let content = ctx.read_text(p);
        if content.contains("structure DoubleCommutatorBounds")
            && content.contains("firstOrderFactor")
            && content.contains("≥ 0")
        {
            let low = content.to_lowercase();
            if !low.contains("arithmetic")
                && !low.contains("non-negativity")
                && !low.contains("nonnegativity")
            {
                findings.push(
                    Finding::new(
                        m,
                        format!("DoubleCommutatorBounds in '{p}' asserts only nonnegativity of multiplier factors rather than upper bounds on actual operator commutators."),
                    )
                    .at(p.as_str())
                    .fix("Scope the record to scalar factor arithmetic and nonnegativity."),
                );
            }
        }
    }
    Ok(verdict(findings, no_details()))
}

fn scale_bound(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut findings = Vec::new();
    for p in lean_files(ctx) {
        let content = ctx.read_text(p);
        if (content.contains("∀ (g : Real), g > 0 → a_e ≤")
            || content.contains("∀ (g : ℝ), g > 0 → a_e ≤"))
            && content.to_lowercase().contains("release-critical")
        {
            findings.push(
                Finding::new(
                    m,
                    format!("File '{p}' claims 'release-critical' advancements but contains a contradictory premise (forall g > 0, a_e <= 24*g^2) that forces a_e = 0."),
                )
                .at(p.as_str())
                .fix("Align docstrings with quarantined parked draft status and remove 'release-critical' claims."),
            );
        }
    }
    Ok(verdict(findings, no_details()))
}
