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
    pub ids_are_exact_range: bool,
    pub all_verdicts_closed: bool,
    pub scope_all_count: u32,
    pub minimum_transition: [u32; 4],
    pub zero_certificate_rows: u32,
    pub positive_certificate_rows: u32,
    pub certificate_bytes_sum: u64,
    pub all_digests_lowercase_hex64: bool,
    pub geometry_columns_absent: bool,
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
    field.parse::<u64>().map_err(|_| {
        format!("ball {ball} has a non-integer {label} field")
    })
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
    let header = lines.next().ok_or_else(|| "empty balls index".to_string())?;
    if header != HEADER {
        return Err("balls.tsv header does not match the audited index schema".to_string());
    }
    if header_names_geometry(header) {
        return Err("index header contains geometry columns".to_string());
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
        certificate_bytes_sum = certificate_bytes_sum.checked_add(bytes).ok_or_else(|| {
            format!("certificate_bytes sum overflowed at ball {ball}")
        })?;
        for field in [cols[8], cols[9], cols[10]] {
            if field.is_empty() {
                return Err(format!("ball {ball} has an empty timing field"));
            }
        }
        if !digest_is_lowercase_hex64(cols[11]) {
            return Err(format!("ball {ball} digest is not 64 lowercase hex characters"));
        }
        row_index += 1;
    }
    if row_index != BALL_COUNT {
        return Err(format!("expected {BALL_COUNT} rows, found {row_index}"));
    }
    if scope_all_count != 2771 {
        return Err(format!("expected 2771 scope-all rows, found {scope_all_count}"));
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
        ids_are_exact_range: true,
        all_verdicts_closed: true,
        scope_all_count,
        minimum_transition: MINIMUM_TRANSITION,
        zero_certificate_rows,
        positive_certificate_rows,
        certificate_bytes_sum,
        all_digests_lowercase_hex64: true,
        geometry_columns_absent: true,
    })
}

#[derive(serde::Deserialize)]
struct BallCount {
    balls: u32,
}

#[derive(serde::Deserialize)]
struct TreeBytes {
    total: u64,
}

#[derive(serde::Deserialize)]
struct TreeSummary {
    balls: u32,
    certificate_bytes: TreeBytes,
}

#[derive(serde::Deserialize)]
struct TotalBytes {
    certificate_bytes: u64,
}

#[derive(serde::Deserialize)]
struct SeedSummary {
    balls: u32,
    closed: u32,
    whole_ball_native: BallCount,
    trees: TreeSummary,
    minimum_transition: [u32; 4],
    total: TotalBytes,
}

/// Compare the typed integer fields. Unrelated timing fields are ignored.
pub fn summary_integer_fields_match(summary_text: &str, ledger: &IndexLedger) -> Result<(), String> {
    let summary: SeedSummary = serde_json::from_str(summary_text).map_err(|err| err.to_string())?;
    if summary.balls != ledger.row_count || summary.balls != BALL_COUNT || summary.closed != summary.balls {
        return Err("summary balls/closed disagree with the ledger".to_string());
    }
    if summary.whole_ball_native.balls != ledger.zero_certificate_rows
        || summary.trees.balls != ledger.positive_certificate_rows
    {
        return Err("summary split disagrees with the ledger".to_string());
    }
    if summary.minimum_transition != ledger.minimum_transition {
        return Err("summary minimum-transition IDs disagree with the ledger".to_string());
    }
    if summary.trees.certificate_bytes.total != ledger.certificate_bytes_sum
        || summary.total.certificate_bytes != ledger.certificate_bytes_sum
    {
        return Err("certificate_bytes totals disagree with the ledger".to_string());
    }
    Ok(())
}

/// This file does not mint MUB(6)=3.
/// This file does not certify a +240ε* almost-unitarity tube.
/// This file does not contain a 6-edge cover of U(6)^4.
/// A nonempty ResidualBound summary is not a proof.
///
/// ε* is undefined. The index has no centers. The partition, tube, and 6-edge
/// claims remain unverified. The union of the Fourier collar, the Tao ball, and this
/// index does not close Q(ε*) = ∅ on U(6)^4.
pub fn q_eps_star_empty_on_u6_quartets(_ledger: &IndexLedger) -> bool {
    false
}

/// The 2,775 closed flags are not a partition of U(6)^4.
pub fn partition_claim_holds(_ledger: &IndexLedger) -> bool {
    false
}

/// No local formula assigns a rational ε* or a +240ε* tube.
pub fn tube_240_eps_star_certified(_ledger: &IndexLedger) -> bool {
    false
}

/// No 6-edge quartet-routed cover of U(6)^4 is stored.
pub fn six_edge_cover_of_u6(_ledger: &IndexLedger) -> bool {
    false
}

/// Slice 1, Slice 2, and this index do not cover U(6)^4.
pub fn union_closes_u6(_ledger: &IndexLedger) -> bool {
    false
}

/// A ResidualBound summary is custody text, empty or not.
pub fn nonempty_residual_bound_is_proof(_summary: &str) -> bool {
    false
}

/// Printed one-decimal hour totals are not exact column sums.
pub fn printed_one_decimal_hour_totals_are_exact(_summary_text: &str) -> bool {
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn evidence_file(name: &str) -> String {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(
            "../../../../../experiments/product_paper_ripper/mub6_classification/evidence",
        );
        let file = path.join(name);
        std::fs::read_to_string(&file).unwrap_or_else(|err| panic!("read {}: {err}", file.display()))
    }

    #[test]
    fn live_balls_index_refuses_quartet_emptiness() {
        let tsv = evidence_file("balls.tsv");
        let summary = evidence_file("seed-summary.json");
        let ledger = parse_balls_tsv(&tsv).expect("balls.tsv ledger");
        assert_eq!(ledger.row_count, 2775);
        assert!(ledger.ids_are_exact_range);
        assert!(ledger.all_verdicts_closed);
        assert_eq!(ledger.scope_all_count, 2771);
        assert_eq!(ledger.minimum_transition, [1035, 1217, 1622, 2705]);
        assert_eq!(ledger.zero_certificate_rows, 2373);
        assert_eq!(ledger.positive_certificate_rows, 402);
        assert_eq!(2373u32 + 402u32, 2775u32);
        assert_eq!(WHOLE_BALL_ROWS + TREE_ROWS, BALL_COUNT);
        assert_eq!(ledger.certificate_bytes_sum, 3_288_709_120);
        assert!(ledger.all_digests_lowercase_hex64);
        assert!(ledger.geometry_columns_absent);
        summary_integer_fields_match(&summary, &ledger).expect("summary integers");
        let mut wrong: serde_json::Value = serde_json::from_str(&summary).unwrap();
        for ids in [
            serde_json::json!([-1035, 1217, 1622, 2705]),
            serde_json::json!(["1035", "1217", "1622", "2705"]),
        ] {
            wrong["minimum_transition"] = ids;
            assert!(summary_integer_fields_match(&wrong.to_string(), &ledger).is_err());
        }
        assert!(summary_integer_fields_match(&(summary.clone() + "]"), &ledger).is_err());
        assert!(!q_eps_star_empty_on_u6_quartets(&ledger));
        assert!(!partition_claim_holds(&ledger));
        assert!(!tube_240_eps_star_certified(&ledger));
        assert!(!six_edge_cover_of_u6(&ledger));
        assert!(!union_closes_u6(&ledger));
        assert!(!nonempty_residual_bound_is_proof(
            "nonempty ResidualBound summary"
        ));
        assert!(!printed_one_decimal_hour_totals_are_exact(&summary));
        for pin in ["2008.8", "883.7", "1956.8", "845.1", "38.6"] {
            assert!(summary.contains(pin), "missing printed total {pin}");
        }
    }
}
