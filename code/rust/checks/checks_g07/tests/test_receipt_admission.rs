use checks_g07::check_admission_replay::{licenses_indexed_occurrence, run, run_lean_driver};

const LEAN_CENSUS: &str = r#"
import WitnessedDifference.ReceiptAdmission

open WitnessedDifference.ReceiptAdmission

def main : IO Unit := do
  let frames : List (List UInt8) := [[0x3c, 0x3e], [], [0x3e, 0x3c], [0x3c, 0x3e, 0],
    [0x3c, 0x3e, 0x3c, 0x3e], [0x20, 0x3c, 0x3e]]
  let mut answers := #[]
  for n in List.range 5 do
    for mask in List.range (2^n) do
      let bits := (List.range n).map (Nat.testBit mask)
      for receiptScope in List.range 2 do
        for reportScope in List.range 2 do
          for frame in frames do
            answers := answers.push (if acceptsIndexed frame receiptScope (some (reportScope, bits))
                then '1' else '0')
  IO.println (String.ofList answers.toList)
"#;

#[test]
fn scoped_reports_agree_with_lean_and_fiber_counting() {
    let build = run(&["lake", "build", "+WitnessedDifference.ReceiptAdmission:olean"])
        .expect("build receipt admission");
    assert_eq!(build.code, Some(0), "{}{}", build.stdout, build.stderr);
    let lean = run_lean_driver(LEAN_CENSUS).expect("run Lean receipt admission census");
    let mut answers = lean.trim_end().bytes();
    let frames: [&[u8]; 6] = [b"<>", b"", b"><", b"<>\0", b"<><>", b" <>"];
    let mut checked = 0;
    let mut accepted = 0;
    for n in 0..=4 {
        for mask in 0..(1 << n) {
            let bits: Vec<_> = (0..n).map(|i| mask & (1 << i) != 0).collect();
            let complemented: Vec<_> = bits.iter().map(|&bit| !bit).collect();
            for receipt_scope in 0..2 {
                for report_scope in 0..2 {
                    for frame in frames {
                        let result = licenses_indexed_occurrence(
                            frame, receipt_scope, Some((report_scope, &bits)),
                        );
                        let each_fiber_unique = [false, true]
                            .iter()
                            .all(|&bit| bits.iter().filter(|&&x| x == bit).count() == 1);
                        let reference =
                            frame == b"<>" && receipt_scope == report_scope && each_fiber_unique;
                        assert_eq!(result, reference, "{frame:?} {receipt_scope} {report_scope} {bits:?}");
                        assert_eq!(answers.next(), Some(b'0' + u8::from(reference)));
                        assert_eq!(
                            licenses_indexed_occurrence(
                                frame, receipt_scope, Some((report_scope, &complemented)),
                            ),
                            result,
                        );
                        checked += 1;
                        accepted += usize::from(result);
                    }
                }
            }
        }
    }
    assert_eq!(answers.next(), None);
    assert_eq!((checked, accepted), (744, 4));
    println!("{checked} cases compared with Lean and direct fiber counts, {accepted} licensed");
}

#[test]
fn a_mark_and_even_two_observed_values_can_lack_a_license() {
    assert!(!licenses_indexed_occurrence(b"<>", 1, None));
    assert!(!licenses_indexed_occurrence(b"<>", 1, Some((1, &[true]))));
    assert!(!licenses_indexed_occurrence(b"<>", 1, Some((1, &[true, false, true]))));
    assert!(!licenses_indexed_occurrence(b"<>", 1, Some((0, &[true, false]))));
    assert!(licenses_indexed_occurrence(b"<>", 1, Some((1, &[true, false]))));
}
