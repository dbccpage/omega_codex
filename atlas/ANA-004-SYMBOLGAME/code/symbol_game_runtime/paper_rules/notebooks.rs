//! Companion-notebook rules. AuthorityEffect: None.

use super::text::{py_str, strip};
use super::*;

const NOTEBOOK: &str = "NOTEBOOK";

pub static RULES: [Rule; 3] = [
    Rule {
        meta: Meta {
            id: "R_NOTEBOOK_NAMING",
            name: "Notebook Canonical Naming Format",
            category: NOTEBOOK,
            severity: Severity::Blocker,
            description: "Jupyter companion notebooks must follow <num>_<slug>.ipynb or <slug>.ipynb without legacy reviewer_ prefixes.",
        },
        evaluate: naming,
    },
    Rule {
        meta: Meta {
            id: "R_NOTEBOOK_NO_USER_PATHS",
            name: "Zero Machine-Specific Absolute User Paths",
            category: NOTEBOOK,
            severity: Severity::Blocker,
            description: "Notebook code cells must use relative path discovery and contain zero /Users/, /home/, or C:\\Users\\ paths.",
        },
        evaluate: no_user_paths,
    },
    Rule {
        meta: Meta {
            id: "R_NOTEBOOK_EXECUTION_CLEANLINESS",
            name: "Notebook Stored Execution Cleanliness",
            category: NOTEBOOK,
            severity: Severity::Major,
            description: "Stored notebook code cells must have execution counts and contain zero error outputs or unhandled exceptions.",
        },
        evaluate: execution_cleanliness,
    },
];

type R = Result<Outcome, RuleRefusal>;

text::re!(canonical_name, r"^(?:[0-9]{3}_)?[a-z0-9_.-]+\.ipynb$");
text::re!(reviewer_prefix, r"^(?:[0-9]{3}_)?reviewer_.*\.ipynb$");
text::re!(home_path, r"(/home/[a-zA-Z0-9._-]+)");
text::re!(users_path, r"(/Users/[a-zA-Z0-9._-]+)");
text::re!(windows_path, r"([A-Za-z]:\\[Uu]sers\\[a-zA-Z0-9._-]+)");

fn notebooks(ctx: &Package) -> Vec<&String> {
    ctx.list_paths()
        .iter()
        .filter(|p| p.ends_with(".ipynb"))
        .collect()
}

fn naming(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let paths = notebooks(ctx);
    let mut findings = Vec::new();
    for p in &paths {
        let filename = p.rsplit('/').next().unwrap_or("");
        if !p.starts_with("jupyter_notebooks/") {
            findings.push(
                Finding::new(
                    m,
                    format!("Notebook '{p}' is outside canonical jupyter_notebooks/ directory."),
                )
                .at(p.as_str())
                .fix("Move notebook into jupyter_notebooks/."),
            );
        }
        if reviewer_prefix().is_match(filename) {
            findings.push(
                Finding::new(
                    m,
                    format!("Notebook '{filename}' uses prohibited legacy reviewer prefix."),
                )
                .at(p.as_str())
                .fix("Rename notebook to follow canonical <paper_num>_<slug>.ipynb format."),
            );
        } else if !canonical_name().is_match(filename) {
            findings.push(
                Finding::new(
                    m,
                    format!("Notebook '{filename}' violates canonical lowercase naming scheme."),
                )
                .at(p.as_str()),
            );
        }
    }
    Ok(verdict(findings, json!({ "notebook_count": paths.len() })))
}

/// Parsed notebook cells, or the parse error text.
fn cells(ctx: &Package, path: &str) -> Result<Vec<Value>, String> {
    let data: Value = serde_json::from_str(&ctx.read_text(path)).map_err(|e| e.to_string())?;
    Ok(match data.get("cells") {
        Some(Value::Array(cells)) => cells.clone(),
        _ => Vec::new(),
    })
}

fn source_of(cell: &Value) -> String {
    match cell.get("source") {
        Some(Value::String(s)) => s.clone(),
        Some(Value::Array(parts)) => parts.iter().filter_map(Value::as_str).collect(),
        _ => String::new(),
    }
}

fn parse_failure(m: &Meta, p: &str, e: &str) -> Finding {
    Finding::new(m, format!("Notebook '{p}' failed JSON parsing: {e}")).at(p)
}

fn no_user_paths(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut findings = Vec::new();
    for p in notebooks(ctx) {
        let cells = match cells(ctx, p) {
            Ok(cells) => cells,
            Err(e) => {
                findings.push(parse_failure(m, p, &e));
                continue;
            }
        };
        for (idx, cell) in cells.iter().enumerate() {
            if cell.get("cell_type").and_then(Value::as_str) != Some("code") {
                continue;
            }
            let source = source_of(cell);
            for pattern in [home_path(), users_path(), windows_path()] {
                if let Some(caps) = pattern.captures(&source) {
                    findings.push(
                        Finding::new(m, format!("Cell {idx} in '{p}' contains absolute user path: '{}'", &caps[1]))
                            .at(p.as_str())
                            .line(idx)
                            .fix("Replace absolute path with relative Path(__file__) or cwd-independent discovery."),
                    );
                }
            }
        }
    }
    Ok(verdict(findings, no_details()))
}

fn execution_cleanliness(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut findings = Vec::new();
    for p in notebooks(ctx) {
        let cells = match cells(ctx, p) {
            Ok(cells) => cells,
            Err(e) => {
                findings.push(parse_failure(m, p, &e));
                continue;
            }
        };
        for (idx, cell) in cells.iter().enumerate() {
            if cell.get("cell_type").and_then(Value::as_str) != Some("code") {
                continue;
            }
            if strip(&source_of(cell)).is_empty() {
                continue;
            }
            if cell.get("execution_count").map_or(true, Value::is_null) {
                findings.push(
                    Finding::new(
                        m,
                        format!("Cell {idx} in '{p}' has null execution_count (unexecuted)."),
                    )
                    .at(p.as_str())
                    .line(idx)
                    .fix("Execute notebook to completion and store execution outputs."),
                );
            }
            let outputs = match cell.get("outputs") {
                Some(Value::Array(outputs)) => outputs.as_slice(),
                _ => &[],
            };
            for out in outputs {
                if out.get("output_type").and_then(Value::as_str) == Some("error") {
                    let ename = out.get("ename").map_or_else(|| "Error".to_owned(), py_str);
                    let evalue = out.get("evalue").map_or_else(String::new, py_str);
                    findings.push(
                        Finding::new(
                            m,
                            format!(
                                "Cell {idx} in '{p}' stored an error output: {ename}: {evalue}"
                            ),
                        )
                        .sev(Severity::Blocker)
                        .at(p.as_str())
                        .line(idx)
                        .fix("Fix the exception and re-execute the notebook cleanly."),
                    );
                }
            }
        }
    }
    Ok(verdict(findings, no_details()))
}
