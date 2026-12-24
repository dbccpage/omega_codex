use rh_kernels::{cubic_bspline_centered, first_feasible_panel, PanelSearchError};
use std::{env, path::Path, process::Command};

#[test]
fn translated_functions_agree_with_the_python_sources() {
    let python = env::var_os("PYTHON").unwrap_or_else(|| {
        if cfg!(windows) {
            "python".into()
        } else {
            "python3".into()
        }
    });
    let oracle =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../python/tests/rust_reference_cases.py");
    let run = Command::new(python)
        .arg("-B")
        .arg(oracle)
        .output()
        .expect("run the Python 3 reference (set PYTHON to its interpreter if needed)");
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );

    let output = std::str::from_utf8(&run.stdout).expect("ASCII reference results");
    let mut panel_cases = 0;
    let mut spline_cases = 0;
    for line in output.lines() {
        let fields: Vec<_> = line.split_ascii_whitespace().collect();
        match fields.as_slice() {
            ["panel", lo, hi, step, threshold, expected] => {
                let threshold: u64 = threshold.parse().unwrap();
                let result = first_feasible_panel(
                    lo.parse().unwrap(),
                    hi.parse().unwrap(),
                    step.parse().unwrap(),
                    "parity",
                    |n| n >= threshold,
                );
                let observed = match result {
                    Ok(n) => format!("found={n}"),
                    Err(PanelSearchError::EmptyGrid) => "empty".to_owned(),
                    Err(PanelSearchError::InvalidBounds) => "invalid".to_owned(),
                    Err(PanelSearchError::Exhausted { last_checked, .. }) => {
                        format!("exhausted={last_checked}")
                    }
                };
                assert_eq!(observed, *expected, "{line}");
                panel_cases += 1;
            }
            ["spline", input, expected] => {
                let from_hex = |s| f64::from_bits(u64::from_str_radix(s, 16).unwrap());
                let observed = cubic_bspline_centered(from_hex(input));
                let expected = from_hex(expected);
                if expected.is_nan() {
                    assert!(observed.is_nan(), "{line}");
                } else {
                    assert_eq!(observed.to_bits(), expected.to_bits(), "{line}");
                }
                spline_cases += 1;
            }
            _ => panic!("unexpected Python output: {line}"),
        }
    }
    assert_eq!((panel_cases, spline_cases), (3893, 207));
}
