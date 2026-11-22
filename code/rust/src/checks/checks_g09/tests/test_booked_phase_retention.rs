//! Retention invariant for the kept booked-phase folder
//! `dag/derivations/10_finite_qm_core/booked_phase/`.
//!
//! `test_file_receipts` checks that every tracked file has a matching row, so deleting the
//! folder together with its rows would still pass it. This test pins the folder itself: every
//! file below must stay tracked, with these exact contents (SHA-256 with CRLF turned into LF),
//! and `build.sh` and `mklake.sh` must stay executable in the git tree.
//!
//! The folder's own rules (llm.txt) allow deletion only when every theorem is registered on
//! main, the copies build within propext and Quot.sound, and Jeremy has named the folder in a
//! project thread and said to delete it. Changing this list is that reviewed migration, and it
//! needs his written approval; a script, a review comment or another model is not enough.

use codex_check_common::sha256_hex;
use std::path::{Path, PathBuf};
use std::process::Command;

const DIR: &str = "dag/derivations/10_finite_qm_core/booked_phase/";

const LEAN_DIR: &str = "lean4/DerivationSources/10_finite_qm_core/booked_phase/lean/";

fn kept_path(relative: &str) -> String {
    match relative.strip_prefix("lean/") {
        Some(name) => format!("{LEAN_DIR}{name}"),
        None => format!("{DIR}{relative}"),
    }
}

/// path below DIR, SHA-256 of the LF-normalised contents
const KEPT: &[(&str, &str)] = &[
    ("jeremy_hello_idiot.txt", "295784120dee4a20710ef1e308e7c3528c1264b6888290931e939917d8adff8b"),
    ("lean/AQEval.lean", "bc04dbafe884aca049b446cde966f63492ee73c75f8168e766f7f510d59fb81f"),
    ("lean/AffineBook.lean", "409467a0abddb482eace2659ee2cf920646a10a92320dfb958db257415556f94"),
    ("lean/BookedPhase.lean", "c2c5a26ea024c88b1519f2740a84a4ecf0cc0be4dc607341582a9244f66818c9"),
    ("lean/CCZCompiler.lean", "ff0a728e9338c2081c0e816d50f3e221fccf885ff1e1f9263e3c53cb55683ae6"),
    ("lean/Choi.lean", "2a388e91d5e35926c7cefc6c8cbc019b4bc3324d16ac3c1778dbc5c142236ffd"),
    ("lean/ChoiCCZ.lean", "1b0e8078f9d10c64c9ddfc78b2fbaa20768653eb47729c196cc6116194e3ce29"),
    ("lean/CircEquiv.lean", "2ef20f639273ee6ba4a958cfa06dd02596f6bfc3f0f6276f2f91873d5d3fedcf"),
    ("lean/Clifford.lean", "b21abbc39559c2c2204d2be631a2f29a6b8fa10ccd0c7eab95f37ffe5746bf15"),
    ("lean/Compare.lean", "1873bc5715883c9a5f37e22efcb3d61592631b40026db4c42d32da454d4d84a4"),
    ("lean/Equiv.lean", "5522861f12f860ada28d914b8f64c0399f681318e76b457d0825d3fadd6b6bc2"),
    ("lean/Invariance.lean", "748ad62607602334e2dd2ba65d0fb977809a4dce2df11ca6cf37bbf6ff7bdf7d"),
    ("lean/LowerBound.lean", "7ead5fb20876fe55e2823d98ecf65d34612583cad7d74ef6122408d4f3c45f74"),
    ("lean/MinTwoCCZ.lean", "766be31ebef6045978c859e05efd3bd25027ff9640ed94d4d8ef7bd50d2b3544"),
    ("lean/Normalised.lean", "44f9966e9fc9431561558a0487d9880c66cb0bcc789c05d2c99a7dd8efd0c3d9"),
    ("lean/ProjEquiv.lean", "69300ae5f9639cd3ea067ce3e116bda0d576339b32413cd9e4d140897788f387"),
    ("lean/Round6.lean", "d65679bd7064adba4bb046768c84c5b228ad8d1d8baefea42b916d73d0cf7319"),
    ("lean/SupportAware.lean", "b77bb731615b931372949cda976471c08556c8aff6394494717ef60aaf10cec0"),
    ("lean/Unitarity.lean", "8b7640d11f2150300a128ca83708e95a7418a05ded33f88cef91548f8135bb63"),
    ("lean/build.sh", "435f4e6ac91cef9024b06bb4ef998dca3ade6f16e916ffb4af538efe0fb09f2a"),
    ("lean/lake-manifest.json", "069dfdbe15f979a2ac79755a46631499e24f884d7cf1fadf799c0406b0835c33"),
    ("lean/lakefile.toml", "4490e859a370a5481a6b4321525c103e47f80bd1e11ada2b01252544099402c4"),
    ("lean/lean-toolchain", "302cd63c54178885b89e669f33b38f12f4dd7ae7e5cac537b3203e3768d8fb2b"),
    ("lean/mklake.sh", "7b10943299040b430b01a58fb4ef31d087ef2643d44cc709d46ff560ffca58ea"),
    ("llm.txt", "ea41fa70c284094efe0488ee451664206b6b36ed23962d19272de3a1ab07f43a"),
    ("referees/astra_r23_out.json", "b48ec70404228cd72c004e04095349c8dd6408c3415e31b88bafe9b2260ffaf1"),
    ("referees/astra_r23_prompt.md", "da2626088a218c4d4ddc613b331d415770a280fbb316bfe752832df45185a3d1"),
    ("referees/astra_r23_report.md", "9f7964073a05c70c1a3db5e2c3aaf17127f36a09e618eae75b787ffb69ef4528"),
    ("referees/fable_r23_report.md", "0ee9b21a7a56621ea6fc9accc05af70a0601eae516dab0f5e08758303fe7cf29"),
    ("referees/packet_r23.md", "58dac9222eff7a5d6f83ac9f12b0fb385b75b3c1fac8bda52e825e6fe1e73f96"),
    ("report/ITEMS_1_2_REPORT.md", "d0a0d714028f21799c10eed6288de891afe40f0643413cb6c6b5efb3de846b98"),
    ("report/lean_axioms_all.txt", "9e897d0e0a871ded770d7a88ec5f546a9998686bd3d5764c458e64e07bd10070"),
    ("report/lean_axioms_choiccz.txt", "fe6f4793c00aac6758303f235c30e717522066c2763be2b89a3c530432f6090d"),
    ("report/lean_axioms_unitarity.txt", "46ea59b8608ef30d230c71140e613566505e0cf24b5bb739b3c9f36e1d600a80"),
    ("report/rounds/FINAL_VERDICT.md", "de53f8a8c552118a47e095ababa543ba1ddcd207601ff4cb479999786022ef13"),
    ("report/rounds/ROUND0_REPORT.md", "b8f7c0ad4021dfbd300bada34049190835459d68f0667b3e9ce5914b4f7a0604"),
    ("report/rounds/ROUND1_REPORT.md", "a8ce1cec3386f0b06d8a0be1479d206d3c634ca2602133e039f1c6060fcfcea9"),
    ("report/rounds/ROUND2_REPORT.md", "4c9486a71f4ec11d1d8e04ab6a81d4086d864d03b395d76de2592fa91c5809f2"),
    ("report/rounds/ROUNDS3-7_REPORT.md", "bea07e903ff58c9a48648dedb3c9a4d3fb68c0b233a4dfcb98ed79ab1b610dd3"),
    ("report/rounds/TARGET_B_REPORT.md", "3fe912b0f268189412b176db3d83d0140fa0335a0771e0e7ae07cdabb7caa545"),
    ("report/rounds/TARGET_C_REPORT.md", "cc9ec95c0b149056f2e82d4b62267d8377d456ca69c9edd0ec0c31892ca31f7f"),
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../..").canonicalize().expect("repository root")
}

fn lf_sha256(bytes: &[u8]) -> String {
    let mut out = Vec::with_capacity(bytes.len());
    for (i, &b) in bytes.iter().enumerate() {
        if !(b == b'\r' && bytes.get(i + 1) == Some(&b'\n')) {
            out.push(b);
        }
    }
    sha256_hex(&out)
}

/// `git ls-files -s` lines for the kept folder: mode, object, stage and path.
fn tree_entries(root: &Path) -> Vec<(String, String)> {
    let out = Command::new("git")
        .args(["ls-files", "-s", "--", DIR, LEAN_DIR])
        .current_dir(root)
        .output()
        .unwrap_or_else(|e| panic!("git ls-files failed to start: {e}"));
    assert!(out.status.success(), "git ls-files failed: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(|line| {
            let (meta, path) = line.split_once('\t').expect("ls-files line has a tab");
            (meta.split(' ').next().unwrap().to_string(), path.to_string())
        })
        .collect()
}

#[test]
fn kept_folder_is_complete_and_unchanged() {
    let root = repo_root();
    assert_eq!(KEPT.len(), 41);
    let tracked: Vec<String> = tree_entries(&root).into_iter().map(|e| e.1).collect();
    for (rel, sha) in KEPT {
        let path = kept_path(rel);
        assert!(tracked.contains(&path), "{path} is no longer tracked; see llm.txt before removing it");
        let bytes = std::fs::read(root.join(&path)).unwrap_or_else(|e| panic!("{path}: {e}"));
        assert_eq!(&lf_sha256(&bytes), sha, "{path} changed; see llm.txt");
    }
}

#[test]
fn build_scripts_stay_executable() {
    let root = repo_root();
    let entries = tree_entries(&root);
    for script in ["lean/build.sh", "lean/mklake.sh"] {
        let path = kept_path(script);
        let mode = entries.iter().find(|e| e.1 == path).map(|e| e.0.as_str());
        assert_eq!(mode, Some("100755"), "{path} must be executable so `cd lean && ./build.sh` runs");
    }
}
