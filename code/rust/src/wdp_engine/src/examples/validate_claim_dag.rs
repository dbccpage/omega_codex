//! Replay an existing claim DAG with the owning validator; no mathematical certification.
use sha2::{Digest, Sha256};
use std::{
    error::Error,
    fs::File,
    io::{self, Read},
};
use engine_wdp::wdp_rust_routes::{
    validate_dag_with_limits, DagError, DagRecord, DagValidationLimits, MAX_DAG_METADATA_BYTES,
};

const REVIEW_LIMITS: DagValidationLimits = DagValidationLimits {
    max_rows: 32_768,
    max_metadata_bytes: 16 * 1024 * 1024,
};
const MAX_INPUT_BYTES: u64 = 64 * 1024 * 1024;

fn read_bounded(reader: impl Read, limit: u64) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    let probe_limit = limit
        .checked_add(1)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "input limit overflow"))?;
    reader.take(probe_limit).read_to_end(&mut bytes)?;
    if bytes.len() as u64 > limit {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "claim DAG input-byte limit exceeded",
        ));
    }
    Ok(bytes)
}

fn main() -> Result<(), Box<dyn Error>> {
    let mut args = std::env::args_os().skip(1);
    let path = args.next().ok_or("expected one claim DAG JSON path")?;
    if args.next().is_some() {
        return Err("expected exactly one claim DAG JSON path".into());
    }
    let bytes = read_bounded(File::open(path)?, MAX_INPUT_BYTES)?;
    let records: Vec<DagRecord> = serde_json::from_slice(&bytes)?;
    let receipt = validate_dag_with_limits(&records, REVIEW_LIMITS)?;

    // Exercise refusal at the same public boundary on mutations of this input.
    let mut duplicate = records.clone();
    duplicate.push(records.first().ok_or("empty DAG")?.clone());
    if !matches!(
        validate_dag_with_limits(&duplicate, REVIEW_LIMITS),
        Err(DagError::Identifier(_))
    ) {
        return Err("duplicate identity negative control failed".into());
    }
    let edge = records
        .iter()
        .find_map(|r| match r {
            DagRecord::Edge(e) => Some(e.clone()),
            _ => None,
        })
        .ok_or("need a dependency edge for refusal controls")?;
    let mut dangling_edge = edge.clone();
    dangling_edge.id = "negative_missing_target".into();
    dangling_edge.to = "negative_absent_node".into();
    let mut dangling = records.clone();
    dangling.push(DagRecord::Edge(dangling_edge));
    if !matches!(
        validate_dag_with_limits(&dangling, REVIEW_LIMITS),
        Err(DagError::MissingNode(_))
    ) {
        return Err("missing endpoint negative control failed".into());
    }
    let mut reverse = edge;
    reverse.id = "negative_cycle_edge".into();
    std::mem::swap(&mut reverse.from, &mut reverse.to);
    let mut cycle = records.clone();
    cycle.push(DagRecord::Edge(reverse));
    if !matches!(
        validate_dag_with_limits(&cycle, REVIEW_LIMITS),
        Err(DagError::Cycle)
    ) {
        return Err("cycle negative control failed".into());
    }
    println!(
        "{}",
        serde_json::to_string_pretty(&serde_json::json!({
            "input_sha256": hex::encode(Sha256::digest(&bytes)),
            "validation_limits": REVIEW_LIMITS,
            "input_byte_limit": MAX_INPUT_BYTES,
            "individual_artifact_metadata_byte_limit": MAX_DAG_METADATA_BYTES,
            "validation": receipt,
            "negative_controls": {
                "duplicate_identity_refused": true,
                "missing_endpoint_refused": true,
                "directed_cycle_refused": true
            },
            "scope": "Graph structure only. Source bytes, extracted claims, dependency validity and mathematical truth require separate checks."
        }))?
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_read_accepts_exact_limit_and_refuses_one_more() {
        assert_eq!(read_bounded(&b"abcd"[..], 4).unwrap(), b"abcd");
        let mut cursor = io::Cursor::new(b"abcdefgh");
        assert_eq!(
            read_bounded(&mut cursor, 4).unwrap_err().kind(),
            io::ErrorKind::InvalidData
        );
        assert_eq!(cursor.position(), 5); // only one overflow-probe byte is read
        assert_eq!(
            read_bounded(&b"abcde"[..], 4).unwrap_err().kind(),
            io::ErrorKind::InvalidData
        );
        assert_eq!(read_bounded(&b""[..], 0).unwrap(), b"");
        assert_eq!(
            read_bounded(&b"a"[..], 0).unwrap_err().kind(),
            io::ErrorKind::InvalidData
        );
        assert_eq!(
            read_bounded(&b""[..], u64::MAX).unwrap_err().kind(),
            io::ErrorKind::InvalidInput
        );
    }
}
