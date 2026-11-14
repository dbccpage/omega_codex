use omega_autop_s1::*;
use std::path::PathBuf;
use std::process::{Command, Output};

fn fixture() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples/hidden_chord.atp")
}

fn cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_autop-s1"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn executable_exhibits_different_repairs_and_refuses_wrong_fixture_replay() {
    let source = fixture();
    let source = source.to_str().unwrap();
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .unwrap()
        .to_path_buf();
    let folder = repo.join(".lake/autop_s1_cli_tests");
    std::fs::create_dir_all(&folder).unwrap();
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    for (chord, expected) in [("0", 4), ("1", 1)] {
        let output = cli(&["run", source, "--chord", chord, "--request", "51"]);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let record: Record = serde_json::from_slice(&output.stdout).unwrap();
        let Outcome::Checked { certificate } = record.payload.outcome else {
            panic!("expected Checked")
        };
        assert_eq!(certificate.edit_mask, expected);
        assert_eq!(
            record.payload.selected.unwrap().instrument,
            Instrument::LeftFace
        );
        assert_eq!(record.payload.work.read_price_spent, 1);
        assert_eq!(record.payload.work.edit_price_reserved, 1);
        let path = folder.join(format!("receipt-{stamp}-{chord}.json"));
        std::fs::write(&path, &output.stdout).unwrap();
        let path = path.to_str().unwrap();
        assert!(cli(&[
            "replay-fixture",
            source,
            path,
            "--chord",
            chord,
            "--request",
            "51"
        ])
        .status
        .success());
        let wrong = if chord == "0" { "1" } else { "0" };
        assert_eq!(
            cli(&[
                "replay-fixture",
                source,
                path,
                "--chord",
                wrong,
                "--request",
                "51"
            ])
            .status
            .code(),
            Some(1)
        );
        assert_eq!(
            cli(&[
                "replay-fixture",
                source,
                path,
                "--chord",
                chord,
                "--request",
                "52"
            ])
            .status
            .code(),
            Some(1)
        );
        assert_eq!(
            cli(&[
                "run",
                source,
                "--chord",
                chord,
                "--request",
                "51",
                "--out",
                path
            ])
            .status
            .code(),
            Some(1)
        );
        assert_eq!(
            std::fs::read(path).unwrap(),
            output.stdout,
            "existing receipt was overwritten"
        );
    }
}

#[test]
fn executable_rejects_invalid_options_and_oversize_input() {
    let source = fixture();
    let src = source.to_str().unwrap();
    for args in [
        vec!["run", src],
        vec!["run", src, "--chord", "2", "--request", "1"],
        vec!["run", src, "--chord", "0", "--request", "-1"],
        vec!["run", src, "--chord", "0", "--request", "1", "--chord", "1"],
        vec![
            "run",
            src,
            "--chord",
            "0",
            "--request",
            "1",
            "--hidden",
            "1",
        ],
    ] {
        assert_eq!(cli(&args).status.code(), Some(1));
    }
    assert!(cli(&["--help"]).status.success());
    let folder = source
        .ancestors()
        .nth(5)
        .unwrap()
        .join(".lake/autop_s1_cli_tests");
    std::fs::create_dir_all(&folder).unwrap();
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let path = folder.join(format!("oversize-{stamp}.atp"));
    std::fs::write(&path, vec![b' '; MAX_SOURCE_BYTES + 1]).unwrap();
    assert_eq!(
        cli(&[
            "run",
            path.to_str().unwrap(),
            "--chord",
            "0",
            "--request",
            "1"
        ])
        .status
        .code(),
        Some(1)
    );
}
