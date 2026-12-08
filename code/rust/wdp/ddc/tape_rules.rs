//! Canonical DDC tape rules — the single home for tape validation.
//!
//! Home: `code/rust/wdp/ddc/` (engine_wdp). This module is std-only so
//! it can be checked in isolation (`rustc --test tape_rules.rs`).
//!
//! Rules, taken from the canonical sources (no new semantics):
//! 1. Letters are exactly `DdcOp::from_letter` (`wdp/ddc/ddc_alphabet.rs`
//!    and `omega_types::ddc_op::DdcOp`): the eight spine letters
//!    `E R C I Λ D M T`, plus the declared `Λ` aliases `\Lambda`,
//!    `Lambda`, `Meta`. `"L"` and `"P"` are NOT letters.
//! 2. `T` (Terminalize) is absorbing: nothing may follow it
//!    (`TerminalAbsorbing` in `omega_symbol_game/src/ddc.rs`).
//! 3. After `M` (Refusal) only `C`, `Λ`, `T` may follow
//!    (`RefusalAbsorbing` otherwise).
//! 4. An empty tape is refused.
//!
//! The `CP` motif is rejected by rule 1 (`P` is not a letter).
//! AuthorityEffect: None.

/// The eight canonical spine letters, in spine order.
pub const CANONICAL_LETTERS: [&str; 8] = ["E", "R", "C", "I", "Λ", "D", "M", "T"];

/// Parse one raw letter with the declared-alias set. Returns the
/// canonical spine letter, or `None`.
pub fn canonical_letter(raw: &str) -> Option<&'static str> {
    match raw {
        "E" => Some("E"),
        "R" => Some("R"),
        "C" => Some("C"),
        "I" => Some("I"),
        "Λ" | "\\Lambda" | "Lambda" | "Meta" => Some("Λ"),
        "D" => Some("D"),
        "M" => Some("M"),
        "T" => Some("T"),
        _ => None,
    }
}

/// Strict parse: canonical spine letters only, no aliases.
pub fn canonical_letter_strict(raw: &str) -> Option<&'static str> {
    if CANONICAL_LETTERS.contains(&raw) {
        Some(match raw {
            "E" => "E",
            "R" => "R",
            "C" => "C",
            "I" => "I",
            "Λ" => "Λ",
            "D" => "D",
            "M" => "M",
            "T" => "T",
            _ => unreachable!(),
        })
    } else {
        None
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TapeRuleViolation {
    EmptyTape,
    UnknownLetter(String),
    LetterAfterTerminal,
    RefusalAbsorbing(String),
}

/// Validate a whole tape (raw letters). Returns the canonical
/// letters on success.
pub fn validate_tape(raw_letters: &[&str]) -> Result<Vec<&'static str>, TapeRuleViolation> {
    if raw_letters.is_empty() {
        return Err(TapeRuleViolation::EmptyTape);
    }
    let mut out: Vec<&'static str> = Vec::with_capacity(raw_letters.len());
    let mut control = "Open";
    for raw in raw_letters {
        let letter = canonical_letter(raw)
            .ok_or_else(|| TapeRuleViolation::UnknownLetter((*raw).to_string()))?;
        if control == "Terminalized" {
            return Err(TapeRuleViolation::LetterAfterTerminal);
        }
        if control == "Refused" && letter != "C" && letter != "Λ" && letter != "T" {
            return Err(TapeRuleViolation::RefusalAbsorbing(letter.to_string()));
        }
        if letter == "T" {
            control = "Terminalized";
        } else if letter == "M" {
            control = "Refused";
        } else if control == "Refused" {
            control = "Open";
        }
        out.push(letter);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_letters_are_eight_in_order() {
        assert_eq!(CANONICAL_LETTERS, ["E", "R", "C", "I", "Λ", "D", "M", "T"]);
        for l in CANONICAL_LETTERS {
            assert_eq!(canonical_letter(l), Some(l));
            assert_eq!(canonical_letter_strict(l), Some(l));
        }
    }

    #[test]
    fn aliases_match_from_letter_not_l_or_p() {
        assert_eq!(canonical_letter("Lambda"), Some("Λ"));
        assert_eq!(canonical_letter("Meta"), Some("Λ"));
        assert_eq!(canonical_letter("\\Lambda"), Some("Λ"));
        assert_eq!(canonical_letter("L"), None);
        assert_eq!(canonical_letter("P"), None);
        assert_eq!(canonical_letter("CP"), None);
        assert_eq!(canonical_letter_strict("Lambda"), None);
        assert_eq!(canonical_letter_strict("L"), None);
    }

    #[test]
    fn valid_tape_passes() {
        assert_eq!(
            validate_tape(&["E", "R", "C", "I", "Λ", "D", "M", "T"]),
            Ok(vec!["E", "R", "C", "I", "Λ", "D", "M", "T"])
        );
    }

    #[test]
    fn alias_tape_normalizes() {
        assert_eq!(validate_tape(&["Lambda", "D"]), Ok(vec!["Λ", "D"]));
    }

    #[test]
    fn cp_motif_is_rejected() {
        assert_eq!(
            validate_tape(&["C", "P"]),
            Err(TapeRuleViolation::UnknownLetter("P".to_string()))
        );
    }

    #[test]
    fn nothing_after_terminal() {
        assert_eq!(
            validate_tape(&["E", "T", "C"]),
            Err(TapeRuleViolation::LetterAfterTerminal)
        );
    }

    #[test]
    fn after_refusal_only_c_lambda_t() {
        assert_eq!(validate_tape(&["M", "C", "T"]), Ok(vec!["M", "C", "T"]));
        assert_eq!(
            validate_tape(&["M", "E"]),
            Err(TapeRuleViolation::RefusalAbsorbing("E".to_string()))
        );
    }

    #[test]
    fn empty_tape_is_refused() {
        assert_eq!(validate_tape(&[]), Err(TapeRuleViolation::EmptyTape));
    }
}
