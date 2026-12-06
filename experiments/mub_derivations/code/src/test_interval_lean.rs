//! Check the exact Lean constants against newly generated interval certificates.
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

use omega_mub_math::quaternionic_obstructions::circles::certify_target_b2_canonical_interval;

#[test]
#[ignore = "requires the pinned Lean toolchain and lake build MUB"]
fn all_canonical_interval_fields_agree_with_lean() {
    let report = certify_target_b2_canonical_interval().unwrap();
    let mut source =
        String::from("import MUB.QuaternionicObstructions\nopen MUB.QuaternionicObstructions\n");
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

    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .unwrap()
        .join("lean4");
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
