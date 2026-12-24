//! Check the exact Lean constants against newly generated interval certificates.
use std::io::Write;
use std::process::{Command, Stdio};

use omega_mub::quaternionic_obstructions::circles::certify_target_b2_canonical_interval;

#[test]
#[ignore = "requires the pinned Lean toolchain and lake build MUB"]
fn all_canonical_interval_fields_agree_with_lean() {
    let report = certify_target_b2_canonical_interval().unwrap();
    let mut source =
        String::from("import QuaternionicObstructions\nopen MUB.QuaternionicObstructions\n");
    assert_eq!(report.components.len(), 4);
    for (index, row) in report.components.iter().enumerate() {
        assert_eq!((row.l, row.sign), [(0, 1), (0, -1), (1, 1), (1, -1)][index]);
        for (field, value) in [
            ("gW", &row.gram_defect_w),
            ("eW", &row.e_w),
            ("gV", &row.gram_defect_v),
            ("eV", &row.e_v),
            ("dT", &row.d_t),
            ("dQ", &row.d_q),
            ("normL", &row.multiplier_frob_norm),
            ("rem", &row.cubic_residual_e),
            ("cubeUpper", &row.cube_upper),
        ] {
            source.push_str(&format!(
                "example : (targetB2CertFor {index}).{field} = ({value} : Rat) := by rfl\n"
            ));
        }
    }

    let root = lean_mub_dir();
    let mut lean = Command::new("lake")
        .args(["env", "lean", "--stdin"])
        .current_dir(root)
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    lean.stdin
        .take()
        .unwrap()
        .write_all(source.as_bytes())
        .unwrap();
    assert!(lean.wait().unwrap().success());
}

fn lean_mub_dir() -> std::path::PathBuf {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    if let Some(parent) = manifest_dir.parent() {
        let standalone_lean = parent.join("lean4");
        if standalone_lean.is_dir() {
            if standalone_lean.join("MUB/v_eq_iu_compact_cover.json").is_file()
                && !standalone_lean.join("v_eq_iu_compact_cover.json").is_file()
            {
                return standalone_lean.join("MUB");
            }
            return standalone_lean;
        }
    }
    for ancestor in manifest_dir.ancestors() {
        let candidate = ancestor.join("fm/lean/Math/MUB");
        if candidate.is_dir() {
            return candidate;
        }
    }
    manifest_dir.to_path_buf()
}
