//! OP-18 — Day-2 subcolour refinement & 5-axis lifecycle facets, Rust side.
//!
//! Rust port of `subcolours.py` in this directory, closing the open
//! Rust side of the Day-2 falsifier (see `README_OP18.md`). Ground:
//! upstream `SETTLED_SUBCOLOURS` in
//! `experiments/pfp/operads/code/pfp_operads/colours.py` and the Day-2
//! spec in `docs/02_roadmap_v0_to_v1rc.md` (`OI2_PORT`, `OI5_REFINES`).
//!
//! Std-only, so it can be checked in isolation despite `crates_rs`
//! not building (7 missing workspace members):
//!
//! ```sh
//! rustc --test subcolours.rs -o /tmp/subcolours_test && /tmp/subcolours_test
//! ```
//!
//! Exact strings only; no floats. AuthorityEffect: None.
//!
//! Fence: Rust's `&str` input makes the Python parity case
//! `op18-non-string` (input `42`, `OI2_PORT`) inapplicable at the type
//! level — a non-string cannot be passed. The other 9 parity cases in
//! `parity_vectors_op18.json` are covered by `parity_vectors_match_checker`.
//! This is a prototype in `omega_codex_improvement/`; it is not yet
//! pushed upstream.

/// The closed C_10 base colours, in canonical order.
pub const CANONICAL_COLOURS: [&str; 10] = [
    "Audit", "Code", "Contract", "Diagram", "Ledger", "Paper", "Post", "Proof", "Receipt", "State",
];

/// The 8 settled subcolours, exactly the upstream `SETTLED_SUBCOLOURS`.
pub const SETTLED_SUBCOLOURS: [&str; 8] = [
    "Audit.hype_hits",
    "Audit.layout_findings",
    "Audit.lint_diff",
    "Audit.sfh_findings",
    "Audit.shadow_violations",
    "Audit.verdict",
    "Code.purged",
    "Ledger.source_hashes",
];

/// The 5 lifecycle facets, in canonical order.
pub const FACETS: [&str; 5] = [
    "Declaration",
    "SchemaBinding",
    "ExecutorBinding",
    "Validation",
    "Terms",
];

/// A refusal, mirroring the Python `Refusal(code, message)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refusal {
    pub code: &'static str,
    pub message: String,
}

impl Refusal {
    fn new(code: &'static str, message: String) -> Self {
        Refusal { code, message }
    }
}

/// OI2_PORT: strict `Base.sub` port parser. No silent coercion:
/// missing/extra dots, unknown base, or an unlisted subcolour are
/// all refusals. Mirrors `parse_subcolour` in `subcolours.py`, in
/// the same check order (shape, then base, then settled list).
pub fn parse_subcolour(raw: &str) -> Result<&'static str, Refusal> {
    let parts: Vec<&str> = raw.split('.').collect();
    if parts.len() != 2 || parts[0].is_empty() || parts[1].is_empty() {
        return Err(Refusal::new(
            "OI2_PORT",
            format!("{raw:?} is not a strict Base.sub port"),
        ));
    }
    if !CANONICAL_COLOURS.contains(&parts[0]) {
        return Err(Refusal::new(
            "OI2_PORT",
            format!("base {:?} is outside closed C_10", parts[0]),
        ));
    }
    match SETTLED_SUBCOLOURS.iter().find(|s| **s == raw) {
        Some(s) => Ok(s),
        None => Err(Refusal::new(
            "COLOUR_MISMATCH",
            format!("subcolour {raw:?} is not a settled subcolour"),
        )),
    }
}

/// Erasure projection: `Base.sub` -> `Base`.
pub fn erase(subcolour: &str) -> &str {
    subcolour.split('.').next().unwrap_or(subcolour)
}

/// OI5_REFINES: a settled subcolour refines exactly its base.
pub fn refines(subcolour: &str, base: &str) -> bool {
    parse_subcolour(subcolour).is_ok() && erase(subcolour) == base
}

/// Refinement check at a port expecting `expected_base`: the actual
/// value must be a settled subcolour refining it. A base-only value
/// (`"Audit"`) is an OI2_PORT refusal; a subcolour of another base,
/// or an unlisted subcolour, is a COLOUR_MISMATCH (OI5_REFINES).
pub fn check_port(expected_base: &str, actual: &str) -> Result<&'static str, Refusal> {
    let parsed = parse_subcolour(actual)?;
    if erase(parsed) != expected_base {
        return Err(Refusal::new(
            "COLOUR_MISMATCH",
            format!(
                "OI5_REFINES: {parsed:?} refines {:?}, not {expected_base:?}",
                erase(parsed)
            ),
        ));
    }
    Ok(parsed)
}

/// OI5_REFINES, strict form: a port expecting the subcolour
/// `expected` accepts only that subcolour. This is the falsifier:
/// swapping `Audit.hype_hits` for `Audit.verdict` fails here even
/// though both erase to `Audit` — erasure alone cannot tell them
/// apart, so the check compares the subcolour itself.
pub fn check_exact_subcolour(expected: &str, actual: &str) -> Result<&'static str, Refusal> {
    let parsed = parse_subcolour(actual)?;
    if parsed != expected {
        return Err(Refusal::new(
            "COLOUR_MISMATCH",
            format!(
                "OI5_REFINES: expected {expected:?}, got {parsed:?} \
                 (both erase to {:?})",
                erase(parsed)
            ),
        ));
    }
    Ok(parsed)
}

/// All five lifecycle facets must be present, each at most once.
/// Check order mirrors Python: duplicate, then missing, then unknown.
pub fn check_facets(facets: &[&str]) -> Result<&'static str, Refusal> {
    let mut seen: Vec<&str> = Vec::with_capacity(facets.len());
    for f in facets {
        if seen.contains(f) {
            return Err(Refusal::new(
                "FACET_DUPLICATE",
                "a lifecycle facet repeats".to_string(),
            ));
        }
        seen.push(f);
    }
    let missing: Vec<&str> = FACETS
        .iter()
        .copied()
        .filter(|f| !facets.contains(f))
        .collect();
    if !missing.is_empty() {
        return Err(Refusal::new(
            "FACET_MISSING",
            format!("missing lifecycle facets: {missing:?}"),
        ));
    }
    let unknown: Vec<&str> = facets
        .iter()
        .copied()
        .filter(|f| !FACETS.contains(f))
        .collect();
    if !unknown.is_empty() {
        return Err(Refusal::new(
            "FACET_UNKNOWN",
            format!("unknown facets: {unknown:?}"),
        ));
    }
    Ok("facets complete")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn settled_list_is_exactly_eight() {
        assert_eq!(SETTLED_SUBCOLOURS.len(), 8);
        assert_eq!(SETTLED_SUBCOLOURS[0], "Audit.hype_hits");
        assert_eq!(SETTLED_SUBCOLOURS[7], "Ledger.source_hashes");
    }

    #[test]
    fn base_colours_are_ten() {
        assert_eq!(CANONICAL_COLOURS.len(), 10);
    }

    #[test]
    fn parse_ok() {
        assert_eq!(parse_subcolour("Audit.verdict"), Ok("Audit.verdict"));
    }

    #[test]
    fn parse_rejects_base_only() {
        let bad = parse_subcolour("Audit").unwrap_err();
        assert_eq!(bad.code, "OI2_PORT");
    }

    #[test]
    fn parse_rejects_malformed_and_unlisted() {
        assert_eq!(
            parse_subcolour("Audit.verdict.extra").unwrap_err().code,
            "OI2_PORT"
        );
        assert_eq!(
            parse_subcolour("Audit.unknown").unwrap_err().code,
            "COLOUR_MISMATCH"
        );
        assert_eq!(parse_subcolour("Nope.x").unwrap_err().code, "OI2_PORT");
        assert_eq!(parse_subcolour(".verdict").unwrap_err().code, "OI2_PORT");
        assert_eq!(parse_subcolour("Audit.").unwrap_err().code, "OI2_PORT");
    }

    #[test]
    fn erase_projection() {
        assert_eq!(erase("Audit.hype_hits"), "Audit");
        assert_eq!(erase("Code.purged"), "Code");
        assert_eq!(erase("Ledger.source_hashes"), "Ledger");
    }

    #[test]
    fn refines_exact_base_only() {
        assert!(refines("Audit.verdict", "Audit"));
        assert!(!refines("Audit.verdict", "Ledger"));
        assert!(!refines("Audit.unknown", "Audit"));
    }

    #[test]
    fn check_port_wrong_base() {
        let bad = check_port("Ledger", "Audit.verdict").unwrap_err();
        assert_eq!(bad.code, "COLOUR_MISMATCH");
        assert!(bad.message.contains("OI5_REFINES"));
    }

    #[test]
    fn swap_falsifier() {
        // The OP-18 falsifier: swapping two distinct subcolours of
        // the same base must fail, even though erasure cannot tell
        // them apart.
        assert_eq!(erase("Audit.hype_hits"), erase("Audit.verdict"));
        let bad = check_exact_subcolour("Audit.verdict", "Audit.hype_hits").unwrap_err();
        assert_eq!(bad.code, "COLOUR_MISMATCH");
        assert_eq!(
            check_exact_subcolour("Audit.verdict", "Audit.verdict"),
            Ok("Audit.verdict")
        );
    }

    #[test]
    fn five_facets() {
        assert_eq!(FACETS.len(), 5);
        assert_eq!(check_facets(&FACETS), Ok("facets complete"));
    }

    #[test]
    fn facets_missing_and_duplicate() {
        assert_eq!(
            check_facets(&["Declaration", "Terms"]).unwrap_err().code,
            "FACET_MISSING"
        );
        assert_eq!(
            check_facets(&[
                "Declaration",
                "Declaration",
                "Terms",
                "Validation",
                "SchemaBinding",
                "ExecutorBinding"
            ])
            .unwrap_err()
            .code,
            "FACET_DUPLICATE"
        );
        assert_eq!(
            check_facets(&[
                "Declaration",
                "SchemaBinding",
                "ExecutorBinding",
                "Validation",
                "Terms",
                "Nope"
            ])
            .unwrap_err()
            .code,
            "FACET_UNKNOWN"
        );
    }

    #[test]
    fn parity_vectors_match_checker() {
        // The 9 parity cases from parity_vectors_op18.json that a
        // &str API can express (op18-non-string is excluded by type;
        // see the module fence). Verdicts copied from the JSON.
        assert_eq!(check_port("Audit", "Audit.verdict"), Ok("Audit.verdict")); // op18-refine-ok
        assert_eq!(check_port("Code", "Code.purged"), Ok("Code.purged")); // op18-refine-ok-code
        assert_eq!(
            check_exact_subcolour("Audit.verdict", "Audit.hype_hits")
                .unwrap_err()
                .code,
            "COLOUR_MISMATCH"
        ); // op18-swap-falsifier
        assert_eq!(
            check_port("Ledger", "Audit.verdict").unwrap_err().code,
            "COLOUR_MISMATCH"
        ); // op18-wrong-base
        assert_eq!(
            check_port("Audit", "Audit.unknown").unwrap_err().code,
            "COLOUR_MISMATCH"
        ); // op18-unlisted-sub
        assert_eq!(parse_subcolour("Audit").unwrap_err().code, "OI2_PORT"); // op18-base-only
        assert_eq!(
            parse_subcolour("Audit.verdict.extra").unwrap_err().code,
            "OI2_PORT"
        ); // op18-malformed
        assert_eq!(
            check_facets(&[
                "Declaration",
                "SchemaBinding",
                "ExecutorBinding",
                "Validation",
                "Terms"
            ]),
            Ok("facets complete")
        ); // op18-facets-complete
        assert_eq!(
            check_facets(&["Declaration", "Terms"]).unwrap_err().code,
            "FACET_MISSING"
        ); // op18-facets-missing
    }
}
