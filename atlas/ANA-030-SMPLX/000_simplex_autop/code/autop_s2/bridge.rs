use crate::{
    contract_digest,
    eval::{Env, Evaluator},
    syntax::Expr,
    types::{Kind, Module, Ty},
    value::{self, Value},
    Meter, Problem, Result, Work, MAX_BYTES, MAX_STEPS,
};
use omega_autop_s1 as s1;
use s1::ObservationAuthority;
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use std::{
    collections::BTreeMap,
    io::{self, Write},
};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BoardSnapshot {
    pub id: u64,
    pub version: u64,
    pub outer: u8,
    pub editable: u8,
}
/// Public invocation binding; it contains no hidden state or capability constructor.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CapabilityContext {
    pub contract_sha256: String,
    pub source_sha256: String,
    pub input_sha256: String,
    pub entry: String,
    pub request_id: u64,
    pub fuel: u64,
}
impl CapabilityContext {
    pub fn for_invocation(module: &Module, inv: Invocation<'_>) -> Self {
        Self {
            contract_sha256: contract_digest(),
            source_sha256: module.source_hash.clone(),
            input_sha256: s1::digest(inv.input_json.as_bytes()),
            entry: inv.entry.into(),
            request_id: inv.request_id,
            fuel: inv.fuel,
        }
    }
}
/// Trusted host boundary. Implementations own their board and issuing ledger.
/// Passing this interface does not certify physical origin or truthful hardware.
pub trait BoardCapability {
    fn board(&self) -> &BoardSnapshot;
    fn accepts_context(&self, context: &CapabilityContext) -> bool;
    fn observe(
        &mut self,
        request: &s1::ReadRequest,
    ) -> std::result::Result<s1::Reading, s1::ObservationError>;
    fn evidence_is_issued(&self, reading: &s1::Reading) -> bool;
}
impl BoardSnapshot {
    fn check(&self) -> Result<()> {
        if self.outer > 15 || self.editable > 31 {
            Err(Problem::refused("invalid public board bits"))
        } else {
            Ok(())
        }
    }
    fn bits(&self) -> [bool; 4] {
        std::array::from_fn(|i| self.outer & (1 << i) != 0)
    }
}
/// Trusted test fixture, not protection against hostile native code. Its board
/// comes from the host fixture, independently of the source and invocation.
pub struct FixtureCapability {
    board: BoardSnapshot,
    chord: bool,
    issued: BTreeMap<u64, s1::Reading>,
}
impl FixtureCapability {
    pub fn new(board: BoardSnapshot, chord: bool) -> Result<Self> {
        board.check()?;
        Ok(Self {
            board,
            chord,
            issued: BTreeMap::new(),
        })
    }
    pub fn issued_count(&self) -> usize {
        self.issued.len()
    }
}
impl BoardCapability for FixtureCapability {
    fn board(&self) -> &BoardSnapshot {
        &self.board
    }
    fn accepts_context(&self, _: &CapabilityContext) -> bool {
        true
    }
    fn observe(
        &mut self,
        r: &s1::ReadRequest,
    ) -> std::result::Result<s1::Reading, s1::ObservationError> {
        if self.issued.contains_key(&r.binding.request_id) {
            return Err(s1::ObservationError::ReplayedRequest);
        }
        if self.issued.len() >= crate::MAX_ROWS {
            return Err(s1::ObservationError::Unavailable);
        }
        let reading = s1::Reading {
            request: r.clone(),
            value: r.offer.instrument.read(self.board.bits(), self.chord),
        };
        self.issued.insert(r.binding.request_id, reading.clone());
        Ok(reading)
    }
    fn evidence_is_issued(&self, r: &s1::Reading) -> bool {
        self.issued.get(&r.request.binding.request_id) == Some(r)
    }
}
struct Issuer<'a> {
    cap: &'a mut dyn BoardCapability,
    program: &'a s1::Program,
}
impl ObservationAuthority for Issuer<'_> {
    fn observe(
        &mut self,
        r: &s1::ReadRequest,
    ) -> std::result::Result<s1::Reading, s1::ObservationError> {
        if r.binding != self.program.binding(r.binding.request_id) {
            return Err(s1::ObservationError::ContextMismatch);
        }
        if !self.program.offers().contains(&r.offer) {
            return Err(s1::ObservationError::OfferNotAdmitted);
        }
        self.cap.observe(r)
    }
    fn evidence_is_issued(&self, r: &s1::Reading) -> bool {
        self.cap.evidence_is_issued(r)
    }
}
struct Ledger<'a>(&'a dyn BoardCapability);
impl ObservationAuthority for Ledger<'_> {
    fn observe(
        &mut self,
        _: &s1::ReadRequest,
    ) -> std::result::Result<s1::Reading, s1::ObservationError> {
        Err(s1::ObservationError::Unavailable)
    }
    fn evidence_is_issued(&self, r: &s1::Reading) -> bool {
        self.0.evidence_is_issued(r)
    }
}

pub(crate) fn check_boundary_types(board: &Ty, offers: &Ty, m: &mut Meter) -> Result<()> {
    m.charge(1)?;
    let Kind::Record {
        name: Some(n),
        entity: true,
        fields: b,
    } = &**board
    else {
        return Err(Problem::compile("C5 requires a Board entity"));
    };
    if n != "Board"
        || b.len() != 4
        || !matches!(b.get("id").map(|t|&**t),Some(Kind::Id(n)) if n=="Board")
        || !matches!(b.get("version").map(|t| &**t), Some(Kind::Nat))
        || !matches!(b.get("outer").map(|t| &**t), Some(Kind::Bits))
        || !matches!(b.get("editable").map(|t| &**t), Some(Kind::Mask))
    {
        return Err(Problem::compile(
            "C5 Board heading must be id/version/outer/editable",
        ));
    }
    let row = offers.row()?;
    let fs = row.fields()?;
    if matches!(&*row, Kind::Record { entity: true, .. })
        || fs.len() != 3
        || !matches!(fs.get("board").map(|t|&**t),Some(Kind::Id(n)) if n=="Board")
        || !matches!(fs.get("instrument").map(|t|&**t),Some(Kind::Enum(n,_)) if n=="Instrument")
        || !matches!(fs.get("price").map(|t| &**t), Some(Kind::Nat))
    {
        return Err(Problem::compile(
            "C5 offers require board/instrument/price heading",
        ));
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub struct Invocation<'a> {
    pub entry: &'a str,
    pub input_json: &'a str,
    pub request_id: u64,
    pub fuel: u64,
}
impl<'a> Invocation<'a> {
    pub fn new(entry: &'a str, input_json: &'a str, request_id: u64) -> Self {
        Self {
            entry,
            input_json,
            request_id,
            fuel: MAX_STEPS,
        }
    }
}
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Receipt {
    pub body: ReceiptBody,
    pub sha256: String,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReceiptBody {
    pub profile: String,
    pub contract_sha256: String,
    pub source_sha256: String,
    pub input_sha256: String,
    pub entry: String,
    pub request_id: u64,
    pub fuel: u64,
    pub work: Work,
    pub outcome: RunOutcome,
}
#[derive(Debug, Clone, Serialize)]
#[serde(tag = "kind", deny_unknown_fields)]
pub enum RunOutcome {
    Evaluated {
        value: Box<RawValue>,
    },
    C5 {
        lowered_source: String,
        record: s1::Record,
    },
}

// Serde's derived internally-tagged enum decoder buffers fields into Content,
// which cannot deserialize RawValue. Read the map directly from the JSON
// deserializer instead, retaining raw value bytes and strict variant fields.
impl<'de> Deserialize<'de> for RunOutcome {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        struct OutcomeVisitor;
        impl<'de> serde::de::Visitor<'de> for OutcomeVisitor {
            type Value = RunOutcome;
            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("an Evaluated or C5 outcome")
            }
            fn visit_map<A: serde::de::MapAccess<'de>>(
                self,
                mut map: A,
            ) -> std::result::Result<Self::Value, A::Error> {
                use serde::de::Error;
                let (mut kind, mut value, mut source, mut record) = (None, None, None, None);
                while let Some(key) = map.next_key::<String>()? {
                    match key.as_str() {
                        "kind" => {
                            if kind.is_some() {
                                return Err(A::Error::duplicate_field("kind"));
                            }
                            kind = Some(map.next_value::<String>()?);
                        }
                        "value" => {
                            if value.is_some() {
                                return Err(A::Error::duplicate_field("value"));
                            }
                            value = Some(map.next_value::<Box<RawValue>>()?);
                        }
                        "lowered_source" => {
                            if source.is_some() {
                                return Err(A::Error::duplicate_field("lowered_source"));
                            }
                            source = Some(map.next_value::<String>()?);
                        }
                        "record" => {
                            if record.is_some() {
                                return Err(A::Error::duplicate_field("record"));
                            }
                            record = Some(map.next_value::<s1::Record>()?);
                        }
                        _ => {
                            return Err(A::Error::unknown_field(
                                &key,
                                &["kind", "value", "lowered_source", "record"],
                            ))
                        }
                    }
                }
                match kind.as_deref() {
                    Some("Evaluated") if source.is_none() && record.is_none() => {
                        Ok(RunOutcome::Evaluated {
                            value: value.ok_or_else(|| A::Error::missing_field("value"))?,
                        })
                    }
                    Some("C5") if value.is_none() => Ok(RunOutcome::C5 {
                        lowered_source: source
                            .ok_or_else(|| A::Error::missing_field("lowered_source"))?,
                        record: record.ok_or_else(|| A::Error::missing_field("record"))?,
                    }),
                    None => Err(A::Error::missing_field("kind")),
                    _ => Err(A::Error::custom(
                        "unknown outcome kind or fields from a different variant",
                    )),
                }
            }
        }
        d.deserialize_map(OutcomeVisitor)
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Verification {
    EvaluationReplayed,
    AnswerChecked,
    ResidualChecked,
    NoAcceptedEvidence,
}

struct Bounded(Vec<u8>);
impl Write for Bounded {
    fn write(&mut self, b: &[u8]) -> io::Result<usize> {
        if b.len() > MAX_BYTES - self.0.len() {
            return Err(io::Error::other("receipt byte limit"));
        }
        self.0.extend_from_slice(b);
        Ok(b.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}
fn encoded<T: Serialize>(v: &T) -> Result<Vec<u8>> {
    let mut w = Bounded(vec![]);
    serde_json::to_writer(&mut w, v).map_err(|e| Problem::stopped(e.to_string()))?;
    Ok(w.0)
}
impl Receipt {
    /// Integrity only; semantic checking still recomputes lowering and checks
    /// origin. Public resealing is intentionally insufficient for acceptance.
    pub fn seal(body: ReceiptBody) -> Result<Self> {
        let sha256 = s1::digest(&encoded(&body)?);
        let r = Self { body, sha256 };
        encoded(&r)?;
        Ok(r)
    }
    pub fn to_json(&self) -> Result<String> {
        Ok(String::from_utf8(encoded(self)?).expect("JSON is UTF-8"))
    }
    pub fn parse(s: &str) -> Result<Self> {
        if s.len() > MAX_BYTES {
            return Err(Problem::stopped("receipt byte limit"));
        }
        // RawValue avoids expanding an untrusted evaluated value into a tree.
        // Cap nesting before serde; the extra frames are the receipt envelope.
        let (mut depth, mut string, mut escape) = (0usize, false, false);
        for b in s.bytes() {
            if string {
                if escape {
                    escape = false;
                } else if b == b'\\' {
                    escape = true;
                } else if b == b'"' {
                    string = false;
                }
            } else {
                match b {
                    b'"' => string = true,
                    b'{' | b'[' => {
                        depth += 1;
                        if depth > crate::MAX_DEPTH + 8 {
                            return Err(Problem::refused("receipt depth limit"));
                        }
                    }
                    b'}' | b']' => depth = depth.saturating_sub(1),
                    _ => (),
                }
            }
        }
        serde_json::from_str(s).map_err(|e| Problem::refused(format!("invalid receipt: {e}")))
    }
}
enum Prepared {
    Pure(String),
    Action {
        board: BoardSnapshot,
        source: String,
        program: s1::Program,
    },
}
fn prepare(module: &Module, inv: Invocation<'_>, m: &mut Meter) -> Result<Prepared> {
    m.charge(module.compile_steps)?;
    let sig = module
        .signatures
        .get(inv.entry)
        .ok_or_else(|| Problem::refused("unknown entry"))?;
    let input = value::read_json(inv.input_json, m)?;
    let object = input
        .as_object()
        .ok_or_else(|| Problem::refused("input must be a parameter object"))?;
    let public: Vec<_> = sig
        .params
        .iter()
        .filter(|(_, t)| !matches!(&**t, Kind::Cap))
        .collect();
    if object.len() != public.len() {
        return Err(Problem::refused(
            "input must contain exactly the public parameters; capabilities cannot be supplied",
        ));
    }
    let mut env = Env::new();
    let mut args = vec![];
    for (n, t) in public {
        let v = value::from_json(
            object
                .get(n)
                .ok_or_else(|| Problem::refused(format!("missing argument {n}")))?,
            t,
            0,
            m,
        )?;
        args.push(v.clone());
        env.insert(n.clone(), v);
    }
    let mut evaluator = Evaluator { module, meter: m };
    if sig.effects.is_none() {
        let v = evaluator.call(inv.entry, args, 0)?;
        let text = value::json(&v, evaluator.meter)?;
        evaluator.meter.charge(4096)?;
        evaluator.meter.work.serialization_bytes_reserved = 4096;
        return Ok(Prepared::Pure(text));
    }
    let Expr::Call(_, es) = &module.functions[inv.entry].body else {
        unreachable!()
    };
    let b = evaluator.eval(&es[0], &env, 0)?;
    let offers = evaluator.eval(&es[1], &env, 0)?;
    let budget = evaluator.eval(&es[3], &env, 0)?.nat()?;
    let (Value::Id(_, id), Value::Nat(version), Value::Bits(outer), Value::Mask(editable)) = (
        &*b.field("id")?,
        &*b.field("version")?,
        &*b.field("outer")?,
        &*b.field("editable")?,
    ) else {
        return Err(Problem::refused("invalid board value"));
    };
    let board = BoardSnapshot {
        id: *id,
        version: *version,
        outer: *outer,
        editable: *editable,
    };
    board.check()?;
    let mut prices = BTreeMap::new();
    for row in offers.rows()? {
        m.charge(1)?;
        let Value::Id(_, id) = &*row.field("board")? else {
            unreachable!()
        };
        if *id != board.id {
            return Err(Problem::refused(
                "offered instrument belongs to a different board",
            ));
        }
        let Value::Enum(_, index, _) = &*row.field("instrument")? else {
            unreachable!()
        };
        let price = row.field("price")?.nat()?;
        if prices.insert(*index, price).is_some() {
            return Err(Problem::refused("conflicting prices for one C5 instrument"));
        }
    }
    let mut source=format!("# S2 contract {}\n# S2 source {}\n# S2 input {}\n# S2 entry {}\nprofile omega.c5.v1\ncase board_{}\nversion {}\nouter",contract_digest(),module.source_hash,s1::digest(inv.input_json.as_bytes()),inv.entry,board.id,board.version);
    for bit in board.bits() {
        source.push_str(if bit { " 1" } else { " 0" });
    }
    source.push_str("\neditable");
    for (i, n) in s1::EDGE_NAMES.iter().enumerate() {
        if board.editable & (1 << i) != 0 {
            source.push(' ');
            source.push_str(n);
        }
    }
    source.push_str("\nrelation offers {\n");
    for (i, p) in prices {
        source.push_str(&format!(
            " {} {p}\n",
            ["chord", "left_face", "right_face", "outer_parity"][i]
        ));
    }
    source.push_str(&format!("}}\nbudget {budget}\nresolve cheapest\n"));
    m.charge(source.len() as u64)?;
    let program =
        s1::compile(&source).map_err(|e| Problem::refused(format!("S1 lowering: {e}")))?;
    // Reserve worst-case bounded terminal receipt serialization BEFORE reading.
    // Actual S1 evidence remains separately metered in record.payload.work.
    m.charge(65_536)?;
    m.work.serialization_bytes_reserved = 65_536;
    Ok(Prepared::Action {
        board,
        source,
        program,
    })
}

pub fn invoke(
    module: &Module,
    inv: Invocation<'_>,
    cap: Option<&mut FixtureCapability>,
) -> Result<Receipt> {
    invoke_with_capability(module, inv, cap.map(|c| c as &mut dyn BoardCapability))
}

pub fn invoke_with_capability(
    module: &Module,
    inv: Invocation<'_>,
    cap: Option<&mut dyn BoardCapability>,
) -> Result<Receipt> {
    let mut m = Meter::new(inv.fuel)?;
    let prepared = prepare(module, inv, &mut m).map_err(|mut e| {
        e.work = m.work.clone();
        e
    })?;
    let outcome = match prepared {
        Prepared::Pure(s) => RunOutcome::Evaluated {
            value: RawValue::from_string(s).expect("constructed canonical JSON"),
        },
        Prepared::Action {
            board,
            source,
            program,
        } => {
            let cap = cap.ok_or_else(|| {
                let mut e = Problem::refused("host capability required");
                e.work = m.work.clone();
                e
            })?;
            if cap.board() != &board
                || !cap.accepts_context(&CapabilityContext::for_invocation(module, inv))
            {
                let mut e = Problem::refused("capability board/version/state mismatch");
                e.work = m.work.clone();
                return Err(e);
            }
            let record = s1::execute(
                &program,
                inv.request_id,
                &mut Issuer {
                    cap,
                    program: &program,
                },
            );
            // S1's checker is independent of its parity planner. A bug here must
            // remain visible rather than inventing a new checked outcome.
            if s1::verify(&program, inv.request_id, &record, &Ledger(cap)).is_err() {
                let mut e = Problem::refused("S1 result failed independent checker");
                e.work = m.work.clone();
                return Err(e);
            }
            RunOutcome::C5 {
                lowered_source: source,
                record,
            }
        }
    };
    // Pure output reserves 4096 envelope bytes; the action reserved 64 KiB and
    // uses fixed-size S1 fields. No fallible metered work remains after a read.
    Ok(Receipt::seal(ReceiptBody {
        profile: crate::PROFILE.into(),
        contract_sha256: contract_digest(),
        source_sha256: module.source_hash.clone(),
        input_sha256: s1::digest(inv.input_json.as_bytes()),
        entry: inv.entry.into(),
        request_id: inv.request_id,
        fuel: inv.fuel,
        work: m.work,
        outcome,
    })
    .expect("preflighted bounded receipt"))
}

pub fn verify(
    module: &Module,
    inv: Invocation<'_>,
    receipt: &Receipt,
    cap: Option<&FixtureCapability>,
) -> Result<Verification> {
    verify_with_capability(module, inv, receipt, cap.map(|c| c as &dyn BoardCapability))
}

pub fn verify_with_capability(
    module: &Module,
    inv: Invocation<'_>,
    receipt: &Receipt,
    cap: Option<&dyn BoardCapability>,
) -> Result<Verification> {
    // Even callers constructing a Receipt directly must satisfy the byte bound.
    encoded(receipt)?;
    let b = &receipt.body;
    if b.profile != crate::PROFILE
        || b.contract_sha256 != contract_digest()
        || b.source_sha256 != module.source_hash
        || b.input_sha256 != s1::digest(inv.input_json.as_bytes())
        || b.entry != inv.entry
        || b.request_id != inv.request_id
        || b.fuel != inv.fuel
    {
        return Err(Problem::refused(
            "S2 contract/source/input/entry/request/fuel binding",
        ));
    }
    if receipt.sha256 != s1::digest(&encoded(b)?) {
        return Err(Problem::refused("S2 receipt digest"));
    }
    let mut m = Meter::new(inv.fuel)?;
    let prepared = prepare(module, inv, &mut m)?;
    if b.work != m.work {
        return Err(Problem::refused("S2 work does not match replay"));
    }
    match (prepared, &b.outcome) {
        (Prepared::Pure(s), RunOutcome::Evaluated { value }) if s == value.get() => {
            Ok(Verification::EvaluationReplayed)
        }
        (
            Prepared::Action {
                board,
                source,
                program,
            },
            RunOutcome::C5 {
                lowered_source,
                record,
            },
        ) => {
            if &source != lowered_source {
                return Err(Problem::refused(
                    "generated S1 source does not match lowering",
                ));
            }
            let cap = cap.ok_or_else(|| Problem::refused("issued-evidence authority required"))?;
            if cap.board() != &board
                || !cap.accepts_context(&CapabilityContext::for_invocation(module, inv))
            {
                return Err(Problem::refused("capability board/version/state mismatch"));
            }
            match s1::verify(&program, inv.request_id, record, &Ledger(cap))
                .map_err(|e| Problem::refused(format!("S1 evidence: {e}")))?
            {
                s1::Verification::AnswerChecked => Ok(Verification::AnswerChecked),
                s1::Verification::ResidualChecked => Ok(Verification::ResidualChecked),
                s1::Verification::NoAcceptedEvidence => Ok(Verification::NoAcceptedEvidence),
            }
        }
        _ => Err(Problem::refused(
            "outcome does not match recomputed evaluation/lowering",
        )),
    }
}
