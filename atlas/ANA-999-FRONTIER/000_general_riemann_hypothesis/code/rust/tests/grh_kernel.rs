//! An independent, small lean4export challenge for the same Rust kernel used on GRH.
use std::{env, fs, process::Command, time::SystemTime};

use std::path::PathBuf;

// De Bruijn terms 4 and 6 encode (∀ P : Prop, P → P) and (fun P h => h).
// Terms 7 and 8 add a fresh outer Prop binder to the statement and its proof.
const TERMS: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"eb6cafb7290e8bd5f2937522d8d804f58f02bafc","version":"4.35.0"}}}
{"in":1,"str":{"pre":0,"str":"toyIdentity"}}
{"in":2,"str":{"pre":0,"str":"P"}}
{"in":3,"str":{"pre":0,"str":"h"}}
{"ie":0,"sort":0}
{"ie":1,"bvar":0}
{"ie":2,"bvar":1}
{"ie":3,"forallE":{"binderInfo":"default","name":3,"type":1,"body":2}}
{"ie":4,"forallE":{"binderInfo":"default","name":2,"type":0,"body":3}}
{"ie":5,"lam":{"binderInfo":"default","name":3,"type":1,"body":1}}
{"ie":6,"lam":{"binderInfo":"default","name":2,"type":0,"body":5}}
{"ie":7,"forallE":{"binderInfo":"default","name":2,"type":0,"body":4}}
{"ie":8,"lam":{"binderInfo":"default","name":2,"type":0,"body":6}}
"#;
const CHALLENGE: &str = r#"{"axiom":{"name":1,"levelParams":[],"type":4,"isUnsafe":false}}"#;

fn theorem(ty: usize, value: usize) -> String {
    format!(r#"{{"thm":{{"name":1,"levelParams":[],"type":{ty},"all":[1],"value":{value}}}}}"#)
}

struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
#[ignore = "set CON_RON to the pinned Rust comparator and run this test with --ignored"]
fn kernel_checks_the_body_the_statement_and_the_axiom_policy() {
    let kernel = env::var_os("CON_RON").expect("set CON_RON to the pinned con-ron executable");
    let nonce = SystemTime::now()
        .duration_since(SystemTime::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let work = Scratch(env::temp_dir().join(format!("rh-con-ron-{}-{nonce}", std::process::id())));
    fs::create_dir(&work.0).unwrap();
    let challenge = work.0.join("challenge.ndjson");
    let solution = work.0.join("solution.ndjson");
    fs::write(&challenge, format!("{TERMS}{CHALLENGE}\n")).unwrap();

    let compare = |decl: &str| {
        fs::write(&solution, format!("{TERMS}{decl}")).unwrap();
        Command::new(&kernel)
            .args(["--verified", "--jobs=1", "--compare", "--"])
            .arg(&challenge)
            .arg(&solution)
            .output()
            .unwrap()
    };

    let good = compare(&theorem(4, 6));
    assert!(
        good.status.success(),
        "{}",
        String::from_utf8_lossy(&good.stderr)
    );
    assert!(String::from_utf8_lossy(&good.stdout)
        .contains("con-ron: axiom toyIdentity justified by the solution"));

    for (decl, reason) in [
        (theorem(4, 0), "type mismatch in theorem"),
        (CHALLENGE.to_owned(), "non-standard axiom"),
        (String::new(), "solution has no constant toyIdentity"),
        (theorem(7, 8), "another type"),
    ] {
        let bad = compare(&decl);
        let diagnostic = String::from_utf8_lossy(&bad.stderr);
        assert!(!bad.status.success(), "invalid comparison accepted: {decl}");
        assert!(
            diagnostic.contains(reason),
            "expected '{reason}' in {diagnostic}"
        );
    }

    // The last solution really proves its own (different) type when checked alone.
    let different_theorem = Command::new(kernel)
        .args(["--verified", "--jobs=1", "--"])
        .arg(solution)
        .output()
        .unwrap();
    assert!(
        different_theorem.status.success(),
        "{}",
        String::from_utf8_lossy(&different_theorem.stderr)
    );
}
