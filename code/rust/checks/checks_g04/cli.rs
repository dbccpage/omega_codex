//! The command-line shape shared by the certificate checks (`[--json]`, case rows).

use crate::pyjson::{dumps, indent, obj, py_str, J};

/// One row of a case run: the case name, whether it must be accepted or refused, the result.
pub struct CaseRow {
    pub case: String,
    pub expect_accept: bool,
    pub code: Option<String>,
    pub ok: bool,
    pub detail: J,
}

impl CaseRow {
    pub fn to_json(&self) -> J {
        let mut items = vec![
            ("case", J::Str(self.case.clone())),
            ("expect", J::Str(if self.expect_accept { "accept" } else { "refuse" }.into())),
        ];
        if let Some(c) = &self.code {
            items.push(("code", J::Str(c.clone())));
        }
        items.push(("ok", J::Bool(self.ok)));
        items.push(("detail", self.detail.clone()));
        obj(items)
    }
}

/// `[--json]` driver: prints the rows (text, or JSON with `indent=1`) and returns the exit
/// status, 0 exactly when every row is ok. An unknown argument is a usage error (status 2).
pub fn case_main(prog: &str, description: &str, rows: impl FnOnce() -> Vec<CaseRow>) -> i32 {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut json = false;
    for a in &args {
        match a.as_str() {
            "--json" => json = true,
            "-h" | "--help" => {
                println!("usage: {prog} [-h] [--json]\n\n{description}\n\noptions:\n  -h, --help  show this help message and exit\n  --json");
                return 0;
            }
            other => {
                eprintln!("usage: {prog} [-h] [--json]\n{prog}: error: unrecognized arguments: {other}");
                return 2;
            }
        }
    }
    let res = rows();
    let good = res.iter().all(|r| r.ok);
    if json {
        let doc = obj(vec![
            ("label", J::Str("FINITE_COMPUTATION".into())),
            ("ok", J::Bool(good)),
            ("cases", J::Arr(res.iter().map(CaseRow::to_json).collect())),
        ]);
        println!("{}", dumps(&doc, indent(1)));
    } else {
        for r in &res {
            println!("{} {}: {}", if r.ok { "ok  " } else { "FAIL" }, r.case, py_str(&r.detail));
        }
        println!("{}", summary_line(&res));
    }
    if good {
        0
    } else {
        1
    }
}

pub fn summary_line(res: &[CaseRow]) -> String {
    let good = res.iter().all(|r| r.ok);
    let na = res.iter().filter(|r| r.expect_accept).count();
    format!(
        "summary: {}/{} cases ok ({} valid accepted, {} adversarial refused) FINITE_COMPUTATION: {}",
        res.iter().filter(|r| r.ok).count(),
        res.len(),
        na,
        res.len() - na,
        if good { "PASS" } else { "FAIL" }
    )
}
