//! Mathematical-model and claim-hygiene rules over the manuscript prose. AuthorityEffect: None.

use super::text::{join_window, splitlines, strip};
use super::*;

const MODEL: &str = "MATHEMATICAL_MODEL";
const HYGIENE: &str = "CLAIM_HYGIENE";

pub static RULES: [Rule; 10] = [
    Rule {
        meta: Meta {
            id: "R_TREE_INVERTIBILITY",
            name: "Tree Realizability Invertibility Condition",
            category: MODEL,
            severity: Severity::Blocker,
            description: "Tree realizability theorems must explicitly condition on invertible edge translations to prevent false surjectivity claims.",
        },
        evaluate: tree_invertibility,
    },
    Rule {
        meta: Meta {
            id: "R_NORM_CONSISTENT_MARGIN",
            name: "Source Norm vs SVD Margin Consistency",
            category: MODEL,
            severity: Severity::Blocker,
            description: "Singular value formula cannot be claimed for l1 source norms without Euclidean qualification; polyhedral norms require LP extreme-point search.",
        },
        evaluate: norm_margin,
    },
    Rule {
        meta: Meta {
            id: "R_SIMULATION_GLOBAL_SCOPE",
            name: "Simulation Scope Discipline (Global vs Local)",
            category: MODEL,
            severity: Severity::Major,
            description: "Gaussian random matrix simulations mixing edge coordinates must be explicitly labeled as unrestricted global measurements.",
        },
        evaluate: simulation_scope,
    },
    Rule {
        meta: Meta {
            id: "R_NONLINEAR_ZERO_ORIGIN",
            name: "Nonlinear Evaluator Zero-Origin Condition",
            category: MODEL,
            severity: Severity::Blocker,
            description: "Equating im D cap Z = {0} with soundness requires J^alpha(0) = 0 for all evaluators (counterexample J = 1).",
        },
        evaluate: zero_origin,
    },
    Rule {
        meta: Meta {
            id: "R_DIAGNOSTIC_DISTINCTION",
            name: "Diagnostic Distinction (Outcome Failure vs Interface Defect)",
            category: HYGIENE,
            severity: Severity::Blocker,
            description: "Outcome failure (E_g = 0) must not imply handoff defect (I(s) > 0); correlated readouts must not imply shared kernels.",
        },
        evaluate: diagnostic_distinction,
    },
    Rule {
        meta: Meta {
            id: "R_AUDIT_UNDETERMINED_REPORTING",
            name: "Audit Reporting Semantics (Undetermined vs Unsound)",
            category: HYGIENE,
            severity: Severity::Major,
            description: "Failure to establish soundness must be reported as undetermined; proving unsoundness requires an explicit defect in the blind spot.",
        },
        evaluate: undetermined_reporting,
    },
    Rule {
        meta: Meta {
            id: "R_CLAIM_HYGIENE_BANNED_WORDS",
            name: "Claim Discipline & Hype Word Firewall",
            category: HYGIENE,
            severity: Severity::Major,
            description: "Monograph prose must avoid unfenced hype verbs (proves, guarantees, flawless, weaponized).",
        },
        evaluate: banned_words,
    },
    Rule {
        meta: Meta {
            id: "R_EVALUATOR_AUTHORITY_SEPARATION",
            name: "Evaluator Supremacy & Authority Separation",
            category: MODEL,
            severity: Severity::Blocker,
            description: "Formula hygiene (zero '##' typos), license parity, and refusal of checklist-to-authority promotion.",
        },
        evaluate: authority_separation,
    },
    Rule {
        meta: Meta {
            id: "R_CATEGORICAL_NO_MAP_FALLACY",
            name: "Categorical No-Map Fallacy Prohibition",
            category: MODEL,
            severity: Severity::Blocker,
            description: "Prohibits asserting absence of natural transformations (Nat(F, G) = ∅) or categorical impossibility solely from constructor disjointness.",
        },
        evaluate: no_map_fallacy,
    },
    Rule {
        meta: Meta {
            id: "R_SCHEDULER_NOT_PHYSICAL_GUARANTEE",
            name: "Scheduler Check vs Physical Guarantee Separation",
            category: MODEL,
            severity: Severity::Blocker,
            description: "Computational refinement policies (such as graph-radius filters) establish only that refinement policy. Claims of physical defect leakage prevention or formal no-signalling require separate transport theorems.",
        },
        evaluate: scheduler_guarantee,
    },
];

type R = Result<Outcome, RuleRefusal>;

fn manuscript(ctx: &Package) -> Option<(&str, String)> {
    ctx.primary_markdown().map(|p| (p, ctx.read_text(p)))
}

fn tree_invertibility(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let Some((md, content)) = manuscript(ctx) else {
        return Ok(pass(no_details()));
    };
    let lines = splitlines(&content);
    let mut findings = Vec::new();
    for idx in 0..lines.len() as isize {
        let window = join_window(&lines, idx - 4, idx + 5).to_lowercase();
        if window.contains("tree")
            && window.contains("every cochain is realizable")
            && !window.contains("invertible")
        {
            let n = idx as usize + 1;
            findings.push(
                Finding::new(
                    m,
                    format!("Tree cochain realizability claimed without invertible translation hypothesis around line {n}"),
                )
                .at(md)
                .line(n)
                .fix("Restrict claim to trees with invertible linear translations; cite Theorem 6 counterexample."),
            );
            break;
        }
    }
    Ok(verdict(findings, no_details()))
}

fn norm_margin(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let Some((md, content)) = manuscript(ctx) else {
        return Ok(pass(no_details()));
    };
    let lines = splitlines(&content);
    let mut findings = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let idx = i as isize + 1;
        let low = line.to_lowercase();
        if low.contains("singular value") || low.contains("sigma_{min}") || low.contains("svd") {
            let window = join_window(&lines, idx - 5, idx + 5).to_lowercase();
            if (window.contains("edge-sum") || window.contains("l^1") || window.contains("ell_1"))
                && !window.contains("euclidean")
                && !window.contains("mismatch")
                && !window.contains("polyhedral")
            {
                findings.push(
                    Finding::new(
                        m,
                        format!("SVD singular value formula asserted for l1/edge-sum norm without Euclidean qualification on line {idx}"),
                    )
                    .at(md)
                    .line(idx as usize)
                    .fix("Qualify that SVD requires Euclidean source and report norms, or specify finite polyhedral LP procedure."),
                );
            }
        }
    }
    Ok(verdict(findings, no_details()))
}

fn simulation_scope(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let Some((md, content)) = manuscript(ctx) else {
        return Ok(pass(no_details()));
    };
    let lines = splitlines(&content);
    let mut findings = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let idx = i as isize + 1;
        if line.contains("standard_normal") || line.to_lowercase().contains("gaussian") {
            let window = join_window(&lines, idx - 10, idx + 10).to_lowercase();
            if window.contains("simulation")
                && window.contains("local")
                && !window.contains("unrestricted global")
            {
                findings.push(
                    Finding::new(
                        m,
                        format!("Gaussian matrix simulation not labeled as unrestricted global measurement around line {idx}"),
                    )
                    .at(md)
                    .line(idx as usize)
                    .fix("Label Gaussian simulation as an unrestricted global-measurement experiment."),
                );
            }
        }
    }
    Ok(verdict(findings, no_details()))
}

text::re!(zero_set, r"(?:\\cap|cap)\s*Z\s*=\s*(?:\\\{|\{)0(?:\\\}|\})");
text::re!(
    zero_origin_premise,
    r"J(?:\^\\alpha|\(0\)|_\alpha|\^\alpha)?\s*\(0\)\s*=\s*0"
);

fn zero_origin(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let Some((md, content)) = manuscript(ctx) else {
        return Ok(pass(no_details()));
    };
    let lines = splitlines(&content);
    let mut findings = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let idx = i as isize + 1;
        if zero_set().is_match(line) {
            let window = join_window(&lines, idx - 6, idx + 6);
            if !zero_origin_premise().is_match(&window) {
                findings.push(
                    Finding::new(
                        m,
                        format!("Nonlinear zero-set soundness equivalence stated without J^alpha(0)=0 hypothesis around line {idx}"),
                    )
                    .at(md)
                    .line(idx as usize)
                    .fix("Require J^alpha(0) = 0 for all evaluators or express as im D cap Z subseteq {0}."),
                );
            }
        }
    }
    Ok(verdict(findings, no_details()))
}

fn diagnostic_distinction(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let Some((md, content)) = manuscript(ctx) else {
        return Ok(pass(no_details()));
    };
    let mut findings = Vec::new();
    for (i, line) in splitlines(&content).into_iter().enumerate() {
        let low = line.to_lowercase();
        if low.contains("e_g = 0")
            && (low.contains("implies i(s) > 0") || low.contains("proves i(s) > 0"))
        {
            findings.push(
                Finding::new(m, format!("Conflation of outcome failure with handoff inconsistency on line {}", i + 1))
                    .at(md)
                    .line(i + 1)
                    .fix("Decouple outcome failure from handoff defects (components can agree on an incorrect answer)."),
            );
        }
    }
    Ok(verdict(findings, no_details()))
}

fn undetermined_reporting(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let Some((md, content)) = manuscript(ctx) else {
        return Ok(pass(no_details()));
    };
    let mut findings = Vec::new();
    for (i, line) in splitlines(&content).into_iter().enumerate() {
        let low = line.to_lowercase();
        if low.contains("if soundness is not established") && !low.contains("undetermined") {
            findings.push(
                Finding::new(
                    m,
                    format!("Audit instructions fail to report unproven soundness as undetermined on line {}", i + 1),
                )
                .at(md)
                .line(i + 1)
                .fix("Instruct auditors to report unproved soundness as undetermined."),
            );
        }
    }
    Ok(verdict(findings, no_details()))
}

text::re!(hype_proves, r"(?i)\bproves\b");
text::re!(hype_guarantees, r"(?i)\bguarantees\b");
text::re!(hype_verifies, r"(?i)\bmathematically verifies\b");
text::re!(hype_flawless, r"(?i)\bflawless\b");
text::re!(hype_weaponized, r"(?i)\bweaponized\b");
text::re!(hype_intelligence, r"(?i)\btrue intelligence\b");

fn banned_words(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let Some((md, content)) = manuscript(ctx) else {
        return Ok(pass(no_details()));
    };
    let table: [(&regex::Regex, &str, &str); 6] = [
        (hype_proves(), "proves", "shows in this model / supports"),
        (
            hype_guarantees(),
            "guarantees",
            "guarantees under declared assumptions",
        ),
        (
            hype_verifies(),
            "mathematically verifies",
            "checked by this oracle/test",
        ),
        (hype_flawless(), "flawless", "passing declared tests"),
        (hype_weaponized(), "weaponized", "adversarially evaluated"),
        (
            hype_intelligence(),
            "true intelligence",
            "modeled performance",
        ),
    ];
    let mut in_fence = false;
    let mut findings = Vec::new();
    for (i, line) in splitlines(&content).into_iter().enumerate() {
        let line = strip(line);
        if line.starts_with("```") {
            in_fence = !in_fence;
            continue;
        }
        if in_fence || line.starts_with('#') || line.starts_with('>') {
            continue;
        }
        for (pattern, word, replacement) in table {
            if pattern.is_match(line) {
                findings.push(
                    Finding::new(
                        m,
                        format!("Unfenced hype word '{word}' found on line {}", i + 1),
                    )
                    .at(md)
                    .line(i + 1)
                    .fix(format!("Replace '{word}' with '{replacement}'.")),
                );
            }
        }
    }
    if findings.is_empty() {
        return Ok(pass(no_details()));
    }
    let count = findings.len();
    Ok(fail(findings, json!({ "violations_count": count })))
}

text::re!(display_math, r"\$\$([^$]+)\$\$");
text::re!(inline_math, r"\$([^$\n]+)\$");

fn authority_separation(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut findings = Vec::new();
    for path in ctx.list_paths() {
        if !(path.ends_with(".md") || path.ends_with(".tex")) {
            continue;
        }
        let text = ctx.read_text(path);
        let mut in_fence = false;
        let mut in_display = false;
        for (i, line) in splitlines(&text).into_iter().enumerate() {
            let n = i + 1;
            let stripped = strip(line);
            if stripped.starts_with("```") {
                in_fence = !in_fence;
                continue;
            }
            if in_fence || stripped.starts_with('#') {
                continue;
            }
            let dollars = stripped.matches("$$").count();
            let display_typo = |n: usize| {
                Finding::new(
                    m,
                    format!("Literal '##' typo detected in display math formula on line {n}"),
                )
                .at(path.as_str())
                .line(n)
                .fix("Remove accidental '##' from LaTeX math formula.")
            };
            if in_display {
                if stripped.contains("##") {
                    findings.push(display_typo(n));
                }
                if dollars % 2 == 1 {
                    in_display = false;
                }
                continue;
            } else if dollars % 2 == 1 {
                in_display = true;
            }
            for caps in display_math().captures_iter(line) {
                if caps[1].contains("##") {
                    findings.push(display_typo(n));
                }
            }
            let clean = display_math().replace_all(line, "");
            for caps in inline_math().captures_iter(&clean) {
                if caps[1].contains("##") {
                    findings.push(
                        Finding::new(
                            m,
                            format!(
                                "Literal '##' typo detected in inline math formula on line {n}"
                            ),
                        )
                        .at(path.as_str())
                        .line(n)
                        .fix("Remove accidental '##' from inline math formula."),
                    );
                }
            }
        }
    }
    if ctx.has_file("LICENSE-CODE") && ctx.has_file("pyproject.toml") {
        let code = ctx.read_text("LICENSE-CODE");
        let pyproject = ctx.read_text("pyproject.toml");
        if (code.contains("Apache License") || code.contains("Version 2.0"))
            && pyproject.contains("license")
            && !pyproject.contains("Apache-2.0")
            && !pyproject.contains("Apache 2.0")
        {
            findings.push(
                Finding::new(m, "pyproject.toml license declaration does not match Apache-2.0 declared in LICENSE-CODE")
                    .sev(Severity::Major)
                    .at("pyproject.toml")
                    .fix("Set license = 'Apache-2.0' in pyproject.toml to match LICENSE-CODE."),
            );
        }
    }
    if let Some((md, text)) = manuscript(ctx) {
        let bundled = ctx
            .list_paths()
            .iter()
            .any(|p| p.starts_with("lean4/") || p == "lakefile.lean");
        if !bundled {
            let lower = text.to_lowercase();
            if (lower.contains("lean 4") || lower.contains("lake env"))
                && lower.contains("machine-checked")
                && ![
                    "external",
                    "unbundled",
                    "sketch",
                    "provisional",
                    "design sketch",
                ]
                .iter()
                .any(|k| lower.contains(k))
            {
                findings.push(
                    Finding::new(
                        m,
                        "Manuscript references Lean 4 / machine-checked proofs without bundled Lean sources or unbundled external scoping",
                    )
                    .sev(Severity::Major)
                    .at(md)
                    .fix("Explicitly scope unbundled Lean 4 mechanization as an external sketch or bundle lean4/ sources."),
                );
            }
        }
    }
    if findings.is_empty() {
        return Ok(pass(no_details()));
    }
    let count = findings.len();
    Ok(fail(findings, json!({ "violations_count": count })))
}

text::re!(
    disjoint_a,
    r"(?i)\bdisjoint\s+(?:constructors?|injections?|images?|subtypes?)\b"
);
text::re!(
    disjoint_b,
    r"(?i)\b(?:constructor|injection|coproduct|sum[- ]type)\s+disjointness\b"
);
text::re!(
    disjoint_c,
    r"(?i)\bi_[a-z0-9]\s*(?:,|and|\+)\s*i_[a-z0-9]\b"
);
text::re!(
    disjoint_d,
    r"(?i)\bdisjoint\s+in\s+(?:a\s+)?(?:coproduct|sum\s+type)\b"
);
text::re!(nomap_a, r"(?i)\bno\s+natural\s+transformations?\b");
text::re!(
    nomap_b,
    r"(?i)\babsence\s+of\s+natural\s+transformations?\b"
);
text::re!(
    nomap_c,
    r"(?i)\\(?:operatorname\{)?Nat(?:\})?\s*\([^)]+\)\s*=\s*(?:\\emptyset|\\empty|\{\}|empty)"
);
text::re!(
    nomap_d,
    r"(?i)\bcategorical(?:ly)?\s+impossib(?:le|ility)\b"
);
text::re!(
    nomap_e,
    r"(?i)\b(?:general\s+)?functorial\s+non-existence\b"
);
text::re!(
    nomap_f,
    r"(?i)\bopen\s+(?:problem|question)\s+whether\s+(?:a\s+)?natural\s+transformation\s+exists\b"
);
text::re!(
    nomap_g,
    r"(?i)\b(?:label(?:ed|ing)?|status)\s+(?:as\s+)?open\b.*?\bnatural\s+transformation\b"
);
text::re!(
    infer_a,
    r"(?i)\b(?:implies?|proves?|guarantees?|yields?|establishes?|shows?|demonstrates?|entails?|concludes?|means?)\b"
);
text::re!(
    infer_b,
    r"(?i)\b(?:follows?\s+from|consequence\s+of|due\s+to|because\s+of|based\s+on)\b"
);

const SCOPING: [&str; 12] = [
    "not imply",
    "does not imply",
    "fails to imply",
    "cannot imply",
    "countermodel",
    "constant singleton functor",
    "constant functor",
    "interface routing policy",
    "interface routing",
    "typing constraint",
    "functor category restriction",
    "category restriction",
];

fn no_map_fallacy(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let disjoint = [disjoint_a(), disjoint_b(), disjoint_c(), disjoint_d()];
    let no_map = [
        nomap_a(),
        nomap_b(),
        nomap_c(),
        nomap_d(),
        nomap_e(),
        nomap_f(),
        nomap_g(),
    ];
    let inference = [infer_a(), infer_b()];
    let mut findings = Vec::new();
    for path in ctx.list_paths() {
        if !(path.ends_with(".md") || path.ends_with(".tex")) {
            continue;
        }
        let text = ctx.read_text(path);
        let lines = splitlines(&text);
        let mut in_fence = false;
        for idx in 0..lines.len() {
            if strip(lines[idx]).starts_with("```") {
                in_fence = !in_fence;
                continue;
            }
            if in_fence {
                continue;
            }
            let start = idx.saturating_sub(3);
            let end = (idx + 4).min(lines.len());
            let window: Vec<&str> = lines[start..end]
                .iter()
                .copied()
                .filter(|l| !strip(l).starts_with("```"))
                .collect();
            let window = window.join(" ");
            let lower = window.to_lowercase();
            if SCOPING.iter().any(|k| lower.contains(k)) {
                continue;
            }
            if disjoint.iter().any(|p| p.is_match(&window))
                && no_map.iter().any(|p| p.is_match(&window))
                && inference.iter().any(|p| p.is_match(&window))
            {
                findings.push(
                    Finding::new(
                        m,
                        format!("Categorical No-Map Fallacy detected around line {}: inferring non-existence of natural transformations (Nat(F, G) = ∅) or categorical impossibility from constructor disjointness.", idx + 1),
                    )
                    .at(path.as_str())
                    .line(idx + 1)
                    .fix("Constructor disjointness guarantees non-cohabitation of values but does not imply Nat(F, G) = ∅ (countermodel: constant singleton functors). Explicitly scope the claim as an interface routing policy, typing constraint, or functor category restriction."),
                );
                break;
            }
        }
    }
    if findings.is_empty() {
        return Ok(pass(no_details()));
    }
    let count = findings.len();
    Ok(fail(findings, json!({ "violations_count": count })))
}

text::re!(
    phys_a,
    r"(?i)\b(prevents?\s+spacelike\s+defect\s+leakage)\b"
);
text::re!(phys_b, r"(?i)\b(guarantees?\s+formal\s+no-signall?ing)\b");
text::re!(
    phys_c,
    r"(?i)\b(rigorously\s+precludes?\s+superluminal\s+defect\s+propagation)\b"
);

fn scheduler_guarantee(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut findings = Vec::new();
    for path in ctx.list_paths() {
        if !(path.ends_with(".md") || path.ends_with(".yaml") || path.ends_with(".yml")) {
            continue;
        }
        if path.contains("change_log") || path.contains("review") {
            continue;
        }
        let text = ctx.read_text(path);
        for (i, line) in splitlines(&text).into_iter().enumerate() {
            for pattern in [phys_a(), phys_b(), phys_c()] {
                if pattern.is_match(line) {
                    findings.push(
                        Finding::new(
                            m,
                            format!("Heuristic refinement scheduler promoted to physical guarantee: '{}'", strip(line)),
                        )
                        .at(path.as_str())
                        .line(i + 1)
                        .fix("Describe the mechanism as a graph-radius merge heuristic and audit success as merge-policy compliance."),
                    );
                }
            }
        }
    }
    if findings.is_empty() {
        return Ok(pass(no_details()));
    }
    let count = findings.len();
    Ok(fail(findings, json!({ "violations_count": count })))
}
