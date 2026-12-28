use crate::{digest, Binding, Instrument, Offer, MAX_SOURCE_BYTES, PROFILE};

#[derive(Debug, Clone)]
pub struct Program {
    case_id: String,
    version: u64,
    outer: [bool; 4],
    editable: u8,
    offers: Vec<Offer>,
    budget: u64,
    source_sha256: String,
}

impl Program {
    pub fn outer(&self) -> [bool; 4] {
        self.outer
    }
    pub fn editable(&self) -> u8 {
        self.editable
    }
    pub fn offers(&self) -> &[Offer] {
        &self.offers
    }
    pub fn budget(&self) -> u64 {
        self.budget
    }
    pub fn binding(&self, request_id: u64) -> Binding {
        Binding {
            contract_sha256: crate::contract_digest(),
            source_sha256: self.source_sha256.clone(),
            case_id: self.case_id.clone(),
            version: self.version,
            request_id,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompileError(pub String);
impl std::fmt::Display for CompileError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}
impl std::error::Error for CompileError {}

fn error(text: &str) -> CompileError {
    CompileError(text.into())
}
fn natural(text: &str) -> Result<u64, CompileError> {
    if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
        return Err(error("expected an unsigned decimal integer"));
    }
    text.parse()
        .map_err(|_| error("integer outside u64 profile"))
}
fn field<'a>(
    lines: &'a [Vec<&str>],
    index: usize,
    name: &str,
    count: usize,
) -> Result<&'a [&'a str], CompileError> {
    let row = lines
        .get(index)
        .ok_or_else(|| error("incomplete program"))?;
    if row.first() != Some(&name) || row.len() != count {
        return Err(error(&format!(
            "expected {name} with {} arguments",
            count - 1
        )));
    }
    Ok(row)
}

/// Deliberately small line grammar, with no expression evaluation or hidden-state literal.
pub fn compile(source: &str) -> Result<Program, CompileError> {
    if source.len() > MAX_SOURCE_BYTES || source.lines().count() > 64 || !source.is_ascii() {
        return Err(error("source exceeds finite ASCII profile limits"));
    }
    let lines: Vec<Vec<&str>> = source
        .lines()
        .map(|line| {
            line.split('#')
                .next()
                .unwrap_or("")
                .split_whitespace()
                .collect()
        })
        .filter(|line: &Vec<&str>| !line.is_empty())
        .collect();
    if field(&lines, 0, "profile", 2)?[1] != PROFILE {
        return Err(error("unsupported profile"));
    }
    let case_id = field(&lines, 1, "case", 2)?[1];
    if case_id.is_empty()
        || case_id.len() > 64
        || !case_id.as_bytes()[0].is_ascii_alphabetic()
        || !case_id
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(error("invalid case identifier"));
    }
    let version = natural(field(&lines, 2, "version", 2)?[1])?;
    let bits = field(&lines, 3, "outer", 5)?;
    let mut outer = [false; 4];
    for (i, word) in bits[1..].iter().enumerate() {
        outer[i] = match *word {
            "0" => false,
            "1" => true,
            _ => return Err(error("outer entries must be bits")),
        };
    }
    let editable_row = lines
        .get(4)
        .ok_or_else(|| error("missing editable declaration"))?;
    if editable_row.first() != Some(&"editable") {
        return Err(error("expected editable declaration"));
    }
    let mut editable = 0u8;
    for name in &editable_row[1..] {
        let index = crate::EDGE_NAMES
            .iter()
            .position(|e| e == name)
            .ok_or_else(|| error("unknown edge"))?;
        let bit = 1 << index;
        if editable & bit != 0 {
            return Err(error("duplicate editable edge"));
        }
        editable |= bit;
    }
    if lines.get(5).map(Vec::as_slice) != Some(&["relation", "offers", "{"][..]) {
        return Err(error("expected relation offers {"));
    }
    let mut offers = Vec::<Offer>::new();
    let mut cursor = 6;
    loop {
        let row = lines
            .get(cursor)
            .ok_or_else(|| error("unclosed offers relation"))?;
        cursor += 1;
        if row.as_slice() == ["}"] {
            break;
        }
        if row.len() != 2 || offers.len() >= 4 {
            return Err(error("expected instrument and price"));
        }
        let instrument = match row[0] {
            "chord" => Instrument::Chord,
            "left_face" => Instrument::LeftFace,
            "right_face" => Instrument::RightFace,
            "outer_parity" => Instrument::OuterParity,
            _ => return Err(error("unsupported instrument")),
        };
        if offers.iter().any(|o| o.instrument == instrument) {
            return Err(error("duplicate instrument"));
        }
        offers.push(Offer {
            instrument,
            price: natural(row[1])?,
        });
    }
    let budget = natural(field(&lines, cursor, "budget", 2)?[1])?;
    if field(&lines, cursor + 1, "resolve", 2)?[1] != "cheapest" || lines.len() != cursor + 2 {
        return Err(error("expected resolve cheapest and end of program"));
    }
    Ok(Program {
        case_id: case_id.into(),
        version,
        outer,
        editable,
        offers,
        budget,
        source_sha256: digest(source.as_bytes()),
    })
}
