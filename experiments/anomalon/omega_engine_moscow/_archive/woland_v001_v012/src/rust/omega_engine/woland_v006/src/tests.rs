use super::*;
use std::cell::Cell;

fn body(snippet: &str) -> Value {
    json!({"op":"check", "snippet":snippet})
}

#[test]
fn invalid_input_never_starts_a_process() {
    for snippet in [
        "",
        "  \n",
        "import Std",
        "import Init\nimport Init",
        " import Init",
        "/- heading -/ import Lean",
        "public import Std",
        "import Init -- extra",
    ] {
        let called = Cell::new(false);
        let result = check_with(&body(snippet), |_| {
            called.set(true);
            Ok(CompilerResult {
                exit: Some(0),
                stdout_empty: true,
                stderr_empty: true,
            })
        });
        assert!(result.is_err(), "{snippet:?}");
        assert!(!called.get(), "{snippet:?}");
    }
}

#[test]
fn missing_result_cannot_be_a_pass_and_quiet_success_is_recorded() {
    let input = body("import Init");
    assert_eq!(
        check_with(&input, |_| Err("LEAN_SPAWN_FAILED".into())).unwrap_err(),
        "LEAN_SPAWN_FAILED"
    );
    assert_eq!(
        check_with(&input, |_| Ok(CompilerResult {
            exit: None,
            stdout_empty: true,
            stderr_empty: true
        }))
        .unwrap_err(),
        "LEAN_EXIT_MISSING"
    );
    let got = check_with(&input, |_| {
        Ok(CompilerResult {
            exit: Some(0),
            stdout_empty: true,
            stderr_empty: true,
        })
    })
    .unwrap();
    assert_eq!(
        got["row"],
        json!({"snippet":"import Init","exit":0,"stdout_empty":true,"stderr_empty":true})
    );
}

#[test]
fn diagnostics_and_import_text_in_comments_or_strings_are_ordinary_input() {
    let snippet = "/- import Std /- nested -/ -/\nexample : String := \"import Std\"";
    let row = check_with(&body(snippet), |_| {
        Ok(CompilerResult {
            exit: Some(2),
            stdout_empty: false,
            stderr_empty: false,
        })
    })
    .unwrap();
    assert_eq!(row["row"]["exit"], 2);
    assert_eq!(row["row"]["stdout_empty"], false);
    assert_eq!(row["row"]["stderr_empty"], false);
}
