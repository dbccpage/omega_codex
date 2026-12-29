//! Python code and test layout rules. AuthorityEffect: None.

use super::text::{splitlines, strip};
use super::*;

const PYTHON_CODE: &str = "PYTHON_CODE";

pub static RULES: [Rule; 3] = [
    Rule {
        meta: Meta {
            id: "R_TEST_LOCATION",
            name: "Python Test Location Discipline",
            category: PYTHON_CODE,
            severity: Severity::Blocker,
            description: "Python tests must reside in code/ or code/tests/ to prevent ambient root test discovery.",
        },
        evaluate: test_location,
    },
    Rule {
        meta: Meta {
            id: "R_STRICT_MYPY",
            name: "Strict Mypy Type Configuration",
            category: PYTHON_CODE,
            severity: Severity::Major,
            description: "pyproject.toml must configure mypy_path and avoid global ignore_missing_imports = true.",
        },
        evaluate: strict_mypy,
    },
    Rule {
        meta: Meta {
            id: "R_NO_NOTEBOOK_CLIENTS_IN_PYTEST",
            name: "Pytest / Notebook Client Separation",
            category: PYTHON_CODE,
            severity: Severity::Blocker,
            description: "Pytest files must test domain/computational logic directly and avoid importing nbclient or nbconvert.",
        },
        evaluate: no_notebook_clients,
    },
];

type R = Result<Outcome, RuleRefusal>;

fn test_location(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let tests: Vec<&String> = ctx
        .list_paths()
        .iter()
        .filter(|p| p.ends_with(".py") && (p.contains("test_") || p.contains("_test.py")))
        .collect();
    let findings: Vec<Finding> = tests
        .iter()
        .filter(|p| !p.starts_with("code/"))
        .map(|p| {
            Finding::new(
                m,
                format!("Test file '{p}' is outside canonical code/ tree."),
            )
            .at(p.as_str())
            .fix("Move test file into code/ or code/tests/.")
        })
        .collect();
    Ok(verdict(findings, json!({ "test_count": tests.len() })))
}

text::re!(ignore_missing, r"(?i)ignore_missing_imports\s*=\s*true");

fn strict_mypy(m: &Meta, ctx: &Package, _: &Facts) -> R {
    if !ctx.has_file("pyproject.toml") {
        return Ok(fail(
            vec![Finding::new(m, "pyproject.toml missing from package root.").at("pyproject.toml")],
            no_details(),
        ));
    }
    let content = ctx.read_text("pyproject.toml");
    let mut in_tool_mypy = false;
    let mut findings = Vec::new();
    for (i, line) in splitlines(&content).into_iter().enumerate() {
        let line = strip(line);
        if line == "[tool.mypy]" {
            in_tool_mypy = true;
        } else if line.starts_with('[') {
            in_tool_mypy = false;
        }
        if in_tool_mypy && ignore_missing().is_match(line) {
            findings.push(
                Finding::new(
                    m,
                    format!("Global ignore_missing_imports = true found on line {} under [tool.mypy]", i + 1),
                )
                .at("pyproject.toml")
                .line(i + 1)
                .fix("Remove global ignore_missing_imports; scope un-typed modules via [[tool.mypy.overrides]]."),
            );
        }
    }
    Ok(verdict(findings, no_details()))
}

text::re!(nbclient, r"\bimport\s+nbclient\b|\bfrom\s+nbclient\b");
text::re!(nbconvert, r"\bimport\s+nbconvert\b|\bfrom\s+nbconvert\b");

fn no_notebook_clients(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut findings = Vec::new();
    for p in ctx
        .list_paths()
        .iter()
        .filter(|p| p.starts_with("code/") && p.ends_with(".py") && p.contains("test"))
    {
        let content = ctx.read_text(p);
        for (i, line) in splitlines(&content).into_iter().enumerate() {
            let line = strip(line);
            if line.starts_with('#') {
                continue;
            }
            let n = i + 1;
            if nbclient().is_match(line) {
                findings.push(
                    Finding::new(m, format!("Illegal direct import of nbclient on line {n} in '{p}'"))
                        .at(p.as_str())
                        .line(n)
                        .fix("Execute notebook replay via standalone CLI or dedicated integration runners."),
                );
            }
            if nbconvert().is_match(line) {
                findings.push(
                    Finding::new(
                        m,
                        format!("Illegal direct import of nbconvert on line {n} in '{p}'"),
                    )
                    .at(p.as_str())
                    .line(n),
                );
            }
        }
    }
    Ok(verdict(findings, no_details()))
}
