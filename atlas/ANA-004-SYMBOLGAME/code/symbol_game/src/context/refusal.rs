//! The closed refusal vocabulary of context operations (CTX-01).
//! AuthorityEffect: None.

/// Why a context request was not run. Admission codes come from the byte
/// screen (`jcs_subset.rs`) unchanged.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RefusalCode {
    UnknownOperation,
    UserRequired,
    UserInvalid,
    Admission(&'static str),
    UnknownField,
    MissingField,
    WrongType,
    LimitUnsupported,
    WorkLimitBelowDeclared,
    PriceNotRationalText,
    PriceFloatShaped,
    PriceDenominatorOutOfDomain,
    CapExceeded,
    Misaligned,
    DuplicateState,
    BadInstrumentName,
    BadPrice,
    /// A release build whose executable is not the attested one (EXE-03).
    BuildUnbound,
    /// Records are configured and this request's record could not be
    /// written, so its answer is withheld (EXE-01).
    RecordUnavailable,
    /// The `Idempotency-Key` header is empty, too long or has a character
    /// outside letters, digits and `_ - . :`.
    RequestKeyInvalid,
    /// The key was used before by this operator for another path or other
    /// input bytes.
    RequestKeyReused,
    /// A key was sent but this host keeps no record log to deduplicate
    /// against, so the retry guarantee cannot be given.
    RequestKeyUnavailable,
}

/// Every code the byte screen can return.
pub const ADMISSION_CODES: [&str; 14] = [
    "INPUT_TOO_LARGE",
    "UTF8_BOM_FORBIDDEN",
    "CARRIAGE_RETURN_FORBIDDEN",
    "INVALID_UTF8",
    "INVALID_JSON",
    "JSON_NODE_LIMIT",
    "JSON_DEPTH_LIMIT",
    "PROSE_AUTHORITY",
    "DUPLICATE_KEY",
    "INTEGER_LEXEME_TOO_LONG",
    "FLOAT_FORBIDDEN",
    "NON_SCALAR_UNICODE",
    "NEGATIVE_ZERO_FORBIDDEN",
    "INTEGER_OUT_OF_RANGE",
];

const NAMED: [(RefusalCode, &str); 21] = [
    (RefusalCode::UnknownOperation, "UNKNOWN_OPERATION"),
    (RefusalCode::UserRequired, "USER_REQUIRED"),
    (RefusalCode::UserInvalid, "USER_INVALID"),
    (RefusalCode::UnknownField, "UNKNOWN_FIELD"),
    (RefusalCode::MissingField, "MISSING_FIELD"),
    (RefusalCode::WrongType, "WRONG_TYPE"),
    (RefusalCode::LimitUnsupported, "LIMIT_UNSUPPORTED"),
    (
        RefusalCode::WorkLimitBelowDeclared,
        "WORK_LIMIT_BELOW_DECLARED",
    ),
    (RefusalCode::PriceNotRationalText, "PRICE_NOT_RATIONAL_TEXT"),
    (RefusalCode::PriceFloatShaped, "PRICE_FLOAT_SHAPED"),
    (
        RefusalCode::PriceDenominatorOutOfDomain,
        "PRICE_DENOMINATOR_OUT_OF_DOMAIN",
    ),
    (RefusalCode::CapExceeded, "CAP_EXCEEDED"),
    (RefusalCode::Misaligned, "MISALIGNED"),
    (RefusalCode::DuplicateState, "DUPLICATE_STATE"),
    (RefusalCode::BadInstrumentName, "BAD_INSTRUMENT_NAME"),
    (RefusalCode::BadPrice, "BAD_PRICE"),
    (RefusalCode::BuildUnbound, "BUILD_UNBOUND"),
    (RefusalCode::RecordUnavailable, "RECORD_UNAVAILABLE"),
    (RefusalCode::RequestKeyInvalid, "REQUEST_KEY_INVALID"),
    (RefusalCode::RequestKeyReused, "REQUEST_KEY_REUSED"),
    (
        RefusalCode::RequestKeyUnavailable,
        "REQUEST_KEY_UNAVAILABLE",
    ),
];

impl RefusalCode {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Admission(code) => code,
            other => NAMED
                .iter()
                .find(|(c, _)| *c == other)
                .map_or("UNKNOWN_OPERATION", |(_, s)| s),
        }
    }

    /// Read a code back from the wire; an unknown text maps to
    /// `UnknownOperation` only for status selection, never for a new refusal.
    pub fn from_wire(text: &str) -> Self {
        if let Some(code) = ADMISSION_CODES.iter().find(|c| **c == text) {
            return Self::Admission(code);
        }
        NAMED
            .iter()
            .find(|(_, s)| *s == text)
            .map_or(Self::UnknownOperation, |(c, _)| *c)
    }
}

/// A refusal with the field, path or limit it concerns.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContextRefusal {
    pub code: RefusalCode,
    pub scope: String,
}

impl ContextRefusal {
    pub fn new(code: RefusalCode, scope: impl Into<String>) -> Self {
        Self {
            code,
            scope: scope.into(),
        }
    }
}
