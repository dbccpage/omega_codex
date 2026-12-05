//! Slice 3 index ledger for the 2,775 seed rows.
//!
//! The 2775-row index has no geometry. ε* is undefined. Ball 2312's sixteen
//! tar cells are not a global certificate. `shell_closed = 383829` is not read
//! and is not a cell list.
//!
//! This file does not mint MUB(6)=3.
//! This file does not certify a +240ε* almost-unitarity tube.
//! This file does not contain a 6-edge cover of U(6)^4.
//! A nonempty ResidualBound summary is not a proof.

/// Rows in the audited seed index.
pub const BALL_COUNT: u32 = 2775;
/// Rows whose `certificate_bytes` field is zero.
pub const WHOLE_BALL_ROWS: u32 = 2373;
/// Rows whose `certificate_bytes` field is positive.
pub const TREE_ROWS: u32 = 402;
/// Sum of the `certificate_bytes` column.
pub const CERTIFICATE_BYTES_SUM: u64 = 3_288_709_120;
/// Scope `minimum-transition`, in file order.
pub const MINIMUM_TRANSITION: [u32; 4] = [1035, 1217, 1622, 2705];

const HEADER: &str = "ball\tverdict\tscope\tnative_leaves\tnormal_form_leaves\toutside\tdeepest_level\tcertificate_bytes\tsearch_core_hours\tcheck_core_hours\tcheck_wall_seconds\tcertificate_sha256";

/// Integer identity of `balls.tsv`. Hour columns are not stored.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndexLedger {
    pub row_count: u32,
    pub scope_all_count: u32,
    pub minimum_transition: [u32; 4],
    pub zero_certificate_rows: u32,
    pub positive_certificate_rows: u32,
    pub certificate_bytes_sum: u64,
    pub geometry_columns_absent: bool,
    /// This parser does not read a rational `ε*`. False on every ledger it returns.
    pub eps_star_defined: bool,
    /// This parser does not read boundary-cap handoffs. False on every ledger it returns.
    pub boundary_caps_in_index: bool,
    /// This parser does not read a 6-edge route list. False on every ledger it returns.
    pub six_edge_cover_stored: bool,
    /// This parser does not certify a `+240 ε*` tube. False on every ledger it returns.
    pub tube_240_certified: bool,
}

fn header_names_geometry(header: &str) -> bool {
    header.split('\t').any(|column| {
        let name = column.to_ascii_lowercase();
        name.contains("center")
            || name.contains("radius")
            || name.contains("ellipsoid")
            || name.contains("enclosure")
            || name.contains("theta")
            || name.contains("matrix")
            || name.contains("coordinate")
    })
}

fn parse_u64(field: &str, label: &str, ball: u32) -> Result<u64, String> {
    field
        .parse::<u64>()
        .map_err(|_| format!("ball {ball} has a non-integer {label} field"))
}

fn digest_is_lowercase_hex64(digest: &str) -> bool {
    digest.len() == 64
        && digest
            .bytes()
            .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
}

/// Parse the twelve-column seed index. Ids must be `0..=2774` in that order.
pub fn parse_balls_tsv(tsv: &str) -> Result<IndexLedger, String> {
    let mut lines = tsv.lines();
    let header = lines
        .next()
        .ok_or_else(|| "empty balls index".to_string())?;
    if header_names_geometry(header) {
        return Err("index header contains geometry columns".to_string());
    }
    if header != HEADER {
        return Err("balls.tsv header does not match the audited index schema".to_string());
    }
    let mut minimum_transition = Vec::new();
    let mut scope_all_count = 0u32;
    let mut zero_certificate_rows = 0u32;
    let mut positive_certificate_rows = 0u32;
    let mut certificate_bytes_sum = 0u64;
    let mut row_index = 0u32;
    for line in lines {
        if line.is_empty() {
            return Err("blank data line in balls index".to_string());
        }
        let cols: Vec<&str> = line.split('\t').collect();
        if cols.len() != 12 {
            return Err(format!("ball row {row_index} has {} columns", cols.len()));
        }
        let ball = cols[0]
            .parse::<u32>()
            .map_err(|_| format!("invalid ball field {}", cols[0]))?;
        if ball != row_index {
            return Err(format!("expected ball {row_index}, found {ball}"));
        }
        if cols[1] != "CLOSED" {
            return Err(format!("ball {ball} verdict is not CLOSED"));
        }
        match cols[2] {
            "all" => scope_all_count += 1,
            "minimum-transition" => minimum_transition.push(ball),
            other => return Err(format!("ball {ball} has unknown scope {other}")),
        }
        for (label, field) in [
            ("native_leaves", cols[3]),
            ("normal_form_leaves", cols[4]),
            ("outside", cols[5]),
            ("deepest_level", cols[6]),
        ] {
            let _ = parse_u64(field, label, ball)?;
        }
        let bytes = parse_u64(cols[7], "certificate_bytes", ball)?;
        if bytes == 0 {
            zero_certificate_rows += 1;
        } else {
            positive_certificate_rows += 1;
        }
        certificate_bytes_sum = certificate_bytes_sum
            .checked_add(bytes)
            .ok_or_else(|| format!("certificate_bytes sum overflowed at ball {ball}"))?;
        for field in [cols[8], cols[9], cols[10]] {
            if field.is_empty() {
                return Err(format!("ball {ball} has an empty timing field"));
            }
        }
        if !digest_is_lowercase_hex64(cols[11]) {
            return Err(format!(
                "ball {ball} digest is not 64 lowercase hex characters"
            ));
        }
        row_index += 1;
    }
    if row_index != BALL_COUNT {
        return Err(format!("expected {BALL_COUNT} rows, found {row_index}"));
    }
    if scope_all_count != 2771 {
        return Err(format!(
            "expected 2771 scope-all rows, found {scope_all_count}"
        ));
    }
    if minimum_transition.as_slice() != MINIMUM_TRANSITION {
        return Err(format!(
            "minimum-transition ids {minimum_transition:?} are not the audited four"
        ));
    }
    if zero_certificate_rows != WHOLE_BALL_ROWS || positive_certificate_rows != TREE_ROWS {
        return Err(format!(
            "certificate split {zero_certificate_rows}+{positive_certificate_rows} is not 2373+402"
        ));
    }
    if certificate_bytes_sum != CERTIFICATE_BYTES_SUM {
        return Err(format!(
            "certificate_bytes sum {certificate_bytes_sum} is not {CERTIFICATE_BYTES_SUM}"
        ));
    }
    Ok(IndexLedger {
        row_count: row_index,
        scope_all_count,
        minimum_transition: MINIMUM_TRANSITION,
        zero_certificate_rows,
        positive_certificate_rows,
        certificate_bytes_sum,
        geometry_columns_absent: !header_names_geometry(header),
        eps_star_defined: false,
        boundary_caps_in_index: false,
        six_edge_cover_stored: false,
        tube_240_certified: false,
    })
}

fn take_value(text: &str, start: usize) -> Result<&str, String> {
    let bytes = text.as_bytes();
    if start >= bytes.len() {
        return Err("JSON value is missing".to_string());
    }
    match bytes[start] {
        b'{' | b'[' => {
            let end = matching_bracket(text, start)?;
            Ok(&text[start..=end])
        }
        b'0'..=b'9' => {
            let mut end = start + 1;
            while end < bytes.len() && bytes[end].is_ascii_digit() {
                end += 1;
            }
            if end < bytes.len() && matches!(bytes[end], b'.' | b'e' | b'E') {
                return Err("numeric field is not an integer".to_string());
            }
            Ok(&text[start..end])
        }
        _ => Err("JSON value is not an object, array, or integer".to_string()),
    }
}

fn matching_bracket(text: &str, open_idx: usize) -> Result<usize, String> {
    let bytes = text.as_bytes();
    let mut depth = 0i32;
    let mut in_string = false;
    let mut index = open_idx;
    while index < bytes.len() {
        let byte = bytes[index];
        if in_string {
            if byte == b'\\' {
                index += 2;
                continue;
            }
            if byte == b'"' {
                in_string = false;
            }
            index += 1;
            continue;
        }
        match byte {
            b'"' => in_string = true,
            b'{' | b'[' => depth += 1,
            b'}' | b']' => {
                depth -= 1;
                if depth == 0 {
                    return Ok(index);
                }
            }
            _ => {}
        }
        index += 1;
    }
    Err("unclosed JSON value".to_string())
}

fn value_at_depth<'a>(text: &'a str, key: &str) -> Result<&'a str, String> {
    let bytes = text.as_bytes();
    let needle = format!("\"{key}\"");
    let needle_bytes = needle.as_bytes();
    let mut index = 0usize;
    let mut depth = 0i32;
    let mut in_string = false;
    while index < bytes.len() {
        let byte = bytes[index];
        if in_string {
            if byte == b'\\' {
                index += 2;
                continue;
            }
            if byte == b'"' {
                in_string = false;
            }
            index += 1;
            continue;
        }
        if byte == b'"' {
            if depth == 1 && bytes[index..].starts_with(needle_bytes) {
                let mut cursor = index + needle_bytes.len();
                while cursor < bytes.len() && bytes[cursor].is_ascii_whitespace() {
                    cursor += 1;
                }
                if cursor < bytes.len() && bytes[cursor] == b':' {
                    cursor += 1;
                    while cursor < bytes.len() && bytes[cursor].is_ascii_whitespace() {
                        cursor += 1;
                    }
                    return take_value(text, cursor);
                }
            }
            in_string = true;
            index += 1;
            continue;
        }
        match byte {
            b'{' | b'[' => depth += 1,
            b'}' | b']' => depth -= 1,
            _ => {}
        }
        index += 1;
    }
    Err(format!("missing JSON field {key}"))
}

fn integer_field(object: &str, key: &str) -> Result<u64, String> {
    let token = value_at_depth(object, key)?;
    token
        .parse::<u64>()
        .map_err(|_| format!("field {key} is not an integer"))
}

fn integer_list(array_text: &str) -> Result<Vec<u64>, String> {
    let mut values = Vec::new();
    let bytes = array_text.as_bytes();
    let mut index = 0usize;
    while index < bytes.len() {
        if bytes[index].is_ascii_digit() {
            let start = index;
            index += 1;
            while index < bytes.len() && bytes[index].is_ascii_digit() {
                index += 1;
            }
            if index < bytes.len() && matches!(bytes[index], b'.' | b'e' | b'E') {
                return Err("array entry is not an integer".to_string());
            }
            let value = array_text[start..index]
                .parse::<u64>()
                .map_err(|_| "array integer overflow".to_string())?;
            values.push(value);
        } else {
            index += 1;
        }
    }
    Ok(values)
}

/// Compare the raw summary text's integer fields with the TSV ledger.
///
/// Hour keys are not read. A decimal or exponent token in a requested integer
/// field is an error.
pub fn summary_integer_fields_match(
    summary_text: &str,
    ledger: &IndexLedger,
) -> Result<(), String> {
    let balls = integer_field(summary_text, "balls")?;
    let closed = integer_field(summary_text, "closed")?;
    if balls != u64::from(ledger.row_count) || balls != u64::from(BALL_COUNT) || closed != balls {
        return Err(format!(
            "summary balls/closed {balls}/{closed} disagree with the ledger"
        ));
    }
    let native = value_at_depth(summary_text, "whole_ball_native")?;
    let native_balls = integer_field(native, "balls")?;
    if native_balls != u64::from(ledger.zero_certificate_rows) {
        return Err("whole_ball_native.balls disagrees with zero-byte rows".to_string());
    }
    let trees = value_at_depth(summary_text, "trees")?;
    let tree_balls = integer_field(trees, "balls")?;
    if tree_balls != u64::from(ledger.positive_certificate_rows) {
        return Err("trees.balls disagrees with positive-byte rows".to_string());
    }
    let transition = integer_list(value_at_depth(summary_text, "minimum_transition")?)?;
    let expected: Vec<u64> = MINIMUM_TRANSITION.iter().map(|id| u64::from(*id)).collect();
    if transition != expected {
        return Err(format!(
            "minimum_transition {transition:?} is not the audited four"
        ));
    }
    let tree_bytes = value_at_depth(trees, "certificate_bytes")?;
    let tree_total = integer_field(tree_bytes, "total")?;
    let total = value_at_depth(summary_text, "total")?;
    let total_bytes = integer_field(total, "certificate_bytes")?;
    if tree_total != total_bytes || total_bytes != ledger.certificate_bytes_sum {
        return Err("certificate_bytes totals disagree with the ledger".to_string());
    }
    Ok(())
}

/// Fail-closed record for the 2,775-row index.
///
/// `q_empty_on_u6` stays false. No stored certificate of `Q(ε*)=∅` is read
/// from the ledger flags. `parse_balls_tsv` leaves the four capability flags
/// false. `remaining` is [`INDEX_REMAINING`] only for that parsed false record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuartetIndexStatus {
    pub row_count: u32,
    pub geometry_columns_absent: bool,
    pub eps_star_defined: bool,
    pub boundary_caps_in_index: bool,
    pub six_edge_cover_stored: bool,
    pub tube_240_certified: bool,
    pub q_empty_on_u6: bool,
    pub remaining: &'static str,
}

pub const INDEX_REMAINING: &str =
    "balls.tsv has no centers, radii, boundary-cap handoffs, 6-edge routes, or rational eps*";

/// Boolean formula for an emptiness conjunction.
///
/// A geometry-bearing index is `geometry_columns_absent = false`. This formula
/// is not a stored certificate. The five named predicates do not read it.
pub fn q_eps_star_conjunction(
    geometry_columns_absent: bool,
    eps_star_defined: bool,
    tube_240_certified: bool,
    boundary_caps_in_index: bool,
    six_edge_cover_stored: bool,
) -> bool {
    !geometry_columns_absent
        && eps_star_defined
        && tube_240_certified
        && (boundary_caps_in_index || six_edge_cover_stored)
}

pub fn quartet_index_status(ledger: &IndexLedger) -> QuartetIndexStatus {
    let parsed_false_record = !ledger.eps_star_defined
        && !ledger.boundary_caps_in_index
        && !ledger.six_edge_cover_stored
        && !ledger.tube_240_certified;
    QuartetIndexStatus {
        row_count: ledger.row_count,
        geometry_columns_absent: ledger.geometry_columns_absent,
        eps_star_defined: ledger.eps_star_defined,
        boundary_caps_in_index: ledger.boundary_caps_in_index,
        six_edge_cover_stored: ledger.six_edge_cover_stored,
        tube_240_certified: ledger.tube_240_certified,
        q_empty_on_u6: false,
        remaining: if parsed_false_record {
            INDEX_REMAINING
        } else {
            ""
        },
    }
}

/// This file does not mint MUB(6)=3.
/// This file does not certify a +240ε* almost-unitarity tube.
/// This file does not contain a 6-edge cover of U(6)^4.
/// A nonempty ResidualBound summary is not a proof.
///
/// Stays false. A caller-written ledger flag is not a stored certificate.
pub fn q_eps_star_empty_on_u6_quartets(_ledger: &IndexLedger) -> bool {
    false
}

/// The 2,775 closed flags are not a partition of U(6)^4.
///
/// Stays false. A caller-written ledger flag is not a stored certificate.
pub fn partition_claim_holds(_ledger: &IndexLedger) -> bool {
    false
}

/// No local formula assigns a rational ε* or a +240ε* tube.
///
/// Stays false. A caller-written ledger flag is not a stored certificate.
pub fn tube_240_eps_star_certified(_ledger: &IndexLedger) -> bool {
    false
}

/// No 6-edge quartet-routed cover of U(6)^4 is stored.
///
/// Stays false. A caller-written ledger flag is not a stored certificate.
pub fn six_edge_cover_of_u6(_ledger: &IndexLedger) -> bool {
    false
}

/// The Fourier collar, the Tao ball, and this index are not one cover of U(6)^4.
///
/// Stays false. A caller-written ledger flag is not a stored certificate.
pub fn union_closes_u6(_ledger: &IndexLedger) -> bool {
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn evidence_file(name: &str) -> String {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../../../../experiments/product_paper_ripper/mub6_classification/evidence");
        let file = path.join(name);
        std::fs::read_to_string(&file)
            .unwrap_or_else(|err| panic!("read {}: {err}", file.display()))
    }

    #[test]
    fn live_balls_index_refuses_quartet_emptiness() {
        let tsv = evidence_file("balls.tsv");
        let summary = evidence_file("seed-summary.json");
        let ledger = parse_balls_tsv(&tsv).expect("balls.tsv ledger");
        assert_eq!(ledger.row_count, 2775);
        assert_eq!(ledger.scope_all_count, 2771);
        assert_eq!(ledger.minimum_transition, [1035, 1217, 1622, 2705]);
        assert_eq!(ledger.zero_certificate_rows, 2373);
        assert_eq!(ledger.positive_certificate_rows, 402);
        assert_eq!(2373u32 + 402u32, 2775u32);
        assert_eq!(WHOLE_BALL_ROWS + TREE_ROWS, BALL_COUNT);
        assert_eq!(ledger.certificate_bytes_sum, 3_288_709_120);
        assert!(ledger.geometry_columns_absent);
        assert!(!ledger.eps_star_defined);
        assert!(!ledger.boundary_caps_in_index);
        assert!(!ledger.six_edge_cover_stored);
        assert!(!ledger.tube_240_certified);
        summary_integer_fields_match(&summary, &ledger).expect("summary integers");
        let bad_summary = r#"{"balls": 1.5}"#;
        let integer_err =
            summary_integer_fields_match(bad_summary, &ledger).expect_err("decimal balls");
        assert!(integer_err.contains("not an integer"), "{integer_err}");
        let geometry_err = parse_balls_tsv("ball\tcenter\n").expect_err("geometry header");
        assert!(geometry_err.contains("geometry"), "{geometry_err}");
        let status = quartet_index_status(&ledger);
        assert_eq!(status.row_count, 2775);
        assert!(status.geometry_columns_absent);
        assert!(!status.eps_star_defined);
        assert!(!status.boundary_caps_in_index);
        assert!(!status.six_edge_cover_stored);
        assert!(!status.tube_240_certified);
        assert!(!status.q_empty_on_u6);
        assert_eq!(status.remaining, INDEX_REMAINING);
        assert!(q_eps_star_conjunction(false, true, true, true, false));
        assert!(q_eps_star_conjunction(false, true, true, false, true));
        assert!(!q_eps_star_conjunction(true, false, false, false, false));
        assert!(!q_eps_star_conjunction(false, true, false, true, false));
        assert!(!q_eps_star_conjunction(false, false, true, true, false));
        assert!(!q_eps_star_conjunction(false, true, true, false, false));
        assert!(!q_eps_star_conjunction(true, true, true, true, true));
        assert!(!q_eps_star_empty_on_u6_quartets(&ledger));
        assert!(!partition_claim_holds(&ledger));
        assert!(!tube_240_eps_star_certified(&ledger));
        assert!(!six_edge_cover_of_u6(&ledger));
        assert!(!union_closes_u6(&ledger));
        let mut flipped = ledger.clone();
        flipped.geometry_columns_absent = false;
        flipped.eps_star_defined = true;
        flipped.tube_240_certified = true;
        flipped.boundary_caps_in_index = true;
        flipped.six_edge_cover_stored = true;
        assert!(!q_eps_star_empty_on_u6_quartets(&flipped));
        assert!(!partition_claim_holds(&flipped));
        assert!(!tube_240_eps_star_certified(&flipped));
        assert!(!six_edge_cover_of_u6(&flipped));
        assert!(!union_closes_u6(&flipped));
        let flipped_status = quartet_index_status(&flipped);
        assert!(!flipped_status.q_empty_on_u6);
        assert_eq!(flipped_status.remaining, "");
        // Presence of a printed decimal is not a column-sum check.
        for pin in ["2008.8", "883.7", "1956.8", "845.1", "38.6"] {
            assert!(summary.contains(pin), "printed hour pin {pin} is missing");
        }
    }
}
