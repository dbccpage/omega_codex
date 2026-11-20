use serde_json::{json, Value};
use std::{
    fs::{self, OpenOptions},
    io::Write,
    path::{Path, PathBuf},
};

const USD: u64 = 1_000_000_000;
const OPENAI_CAP: u64 = 25 * USD;
const FABLE_CAP: u64 = 20 * USD;
pub const OUTPUT_CAP: u64 = 128_000;
pub const COUNTED_OPENAI_CAP: u64 = 32_000;
const SLOTS: usize = 18;
const SCHEMA: &str = "omega-codex.first-things-campaign/2";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Model {
    Fable,
    Sol,
    Astra,
    Opus,
}

impl Model {
    pub fn parse(id: &str) -> Result<Self, String> {
        match id {
            "claude-fable-5-2" => Ok(Self::Fable),
            "gpt-6.1-sol" => Ok(Self::Sol),
            "gpt-6-astra" => Ok(Self::Astra),
            "claude-opus-5-5" => Ok(Self::Opus),
            _ => Err("model is outside the campaign allowlist".into()),
        }
    }

    pub fn id(self) -> &'static str {
        match self {
            Self::Fable => "claude-fable-5-2",
            Self::Sol => "gpt-6.1-sol",
            Self::Astra => "gpt-6-astra",
            Self::Opus => "claude-opus-5-5",
        }
    }

    fn slots(self) -> usize {
        match self {
            Self::Fable => 5,
            Self::Sol => 10,
            Self::Astra => 1,
            Self::Opus => 2,
        }
    }

    fn rates(self) -> (u64, u64) {
        // Integer nanodollars per token. No discounts are needed for the bound.
        match self {
            Self::Fable => (8_000, 40_000),
            Self::Sol => (2_000, 10_000),
            Self::Astra => (10_000, 50_000),
            Self::Opus => (4_000, 20_000),
        }
    }

    fn cost(self, input: u64, output: u64) -> Option<u64> {
        let (input_rate, output_rate) = self.rates();
        input
            .checked_mul(input_rate)?
            .checked_add(output.checked_mul(output_rate)?)
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Bound {
    model: Model,
    counted_input: Option<u64>,
    input: u64,
    output: u64,
    charge: u64,
}

impl Bound {
    pub fn new(model: Model, counted_input: Option<u64>, output: u64) -> Result<Self, String> {
        if !(1..=OUTPUT_CAP).contains(&output) {
            return Err(format!("campaign output limit must be 1..={OUTPUT_CAP}"));
        }
        let input = match (model, counted_input) {
            (Model::Fable | Model::Opus, None) => 1_000_000,
            (Model::Sol | Model::Astra, Some(tokens)) if tokens <= COUNTED_OPENAI_CAP => {
                tokens + tokens.div_ceil(4)
            }
            (Model::Sol | Model::Astra, _) => {
                return Err(format!(
                    "OpenAI requires a verified input count of at most {COUNTED_OPENAI_CAP}"
                ));
            }
            (Model::Fable | Model::Opus, Some(_)) => {
                return Err("Anthropic uses the full context reservation".into())
            }
        };
        let full_output = if matches!(model, Model::Fable | Model::Opus) {
            OUTPUT_CAP
        } else {
            output
        };
        Ok(Self {
            model,
            counted_input,
            input,
            output,
            charge: model
                .cost(input, full_output)
                .ok_or("campaign cost overflow")?,
        })
    }

    fn to_json(self, request_sha256: &str) -> Value {
        json!({
            "model": self.model.id(),
            "request_sha256": request_sha256,
            "counted_input_tokens": self.counted_input,
            "reserved_input_tokens": self.input,
            "max_output_tokens": self.output,
            "reserved_nanodollars": self.charge,
        })
    }

    fn from_json(row: &Value) -> Result<Self, String> {
        let model = Model::parse(row["model"].as_str().ok_or("invalid reservation model")?)?;
        let request_hash = row["request_sha256"]
            .as_str()
            .ok_or("missing reservation request hash")?;
        if request_hash.len() != 64 || !request_hash.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err("invalid reservation request hash".into());
        }
        let counted_input = if row["counted_input_tokens"].is_null() {
            None
        } else {
            Some(
                row["counted_input_tokens"]
                    .as_u64()
                    .ok_or("invalid input count")?,
            )
        };
        let bound = Self::new(
            model,
            counted_input,
            row["max_output_tokens"]
                .as_u64()
                .ok_or("invalid output cap")?,
        )?;
        if *row != bound.to_json(request_hash) {
            return Err("reservation does not match the campaign bounds".into());
        }
        Ok(bound)
    }
}

#[derive(Debug)]
pub struct Reservation {
    slot: usize,
    bound: Bound,
}

impl Reservation {
    pub fn slot(&self) -> usize {
        self.slot
    }

    pub fn reserved_nanodollars(&self) -> u64 {
        self.bound.charge
    }
}

#[derive(Default)]
struct Totals {
    counts: [usize; 4],
    pending: usize,
    spent: u64,
    reserved: u64,
    fable: u64,
    first_free: Option<usize>,
}

impl Totals {
    fn committed(&self) -> u64 {
        self.spent + self.reserved
    }

    fn openai_committed(&self) -> u64 {
        self.committed() - self.fable
    }

    fn check(&self, bound: Bound) -> Result<(), String> {
        let model = bound.model;
        if self.counts[model as usize] >= model.slots() {
            return Err(format!("campaign attempt limit reached for {}", model.id()));
        }
        if matches!(model, Model::Fable | Model::Opus) && self.fable + bound.charge > FABLE_CAP {
            return Err("Anthropic reservation would exceed its $20 cap".into());
        }
        if matches!(model, Model::Sol | Model::Astra)
            && self.openai_committed() + bound.charge > OPENAI_CAP
        {
            return Err("reservation would exceed the $25 OpenAI cap".into());
        }
        Ok(())
    }
}

fn read(path: &Path) -> Result<Option<Value>, String> {
    match fs::read(path) {
        Ok(bytes) => serde_json::from_slice(&bytes)
            .map(Some)
            .map_err(|_| "invalid campaign ledger JSON".into()),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(_) => Err("cannot read campaign ledger".into()),
    }
}

fn write_new(path: &Path, value: &Value) -> Result<(), String> {
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .map_err(|_| "cannot create campaign ledger row")?;
    serde_json::to_writer_pretty(&mut file, value)
        .map_err(|_| "cannot write campaign ledger row")?;
    writeln!(file).map_err(|_| "cannot finish campaign ledger row")?;
    file.sync_all()
        .map_err(|_| "cannot sync campaign ledger row".into())
}

fn header() -> Value {
    json!({
        "schema": SCHEMA,
        "openai_cap_nanodollars": OPENAI_CAP,
        "fable_cap_nanodollars": FABLE_CAP,
    })
}

struct Lock(PathBuf);

impl Drop for Lock {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

pub struct Ledger(PathBuf);

impl Ledger {
    pub fn initialize(path: &Path) -> Result<(), String> {
        fs::create_dir(path)
            .map_err(|_| "campaign initialization requires a new ledger directory")?;
        write_new(&path.join("campaign.json"), &header())
    }

    pub fn open(path: &Path) -> Result<Self, String> {
        let path =
            fs::canonicalize(path).map_err(|_| "cannot resolve campaign ledger directory")?;
        if read(&path.join("campaign.json"))? != Some(header()) {
            return Err("campaign ledger is absent or incompatible".into());
        }
        Ok(Self(path))
    }

    fn lock(&self) -> Result<Lock, String> {
        let path = self.0.join("campaign.lock");
        OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
            .map_err(|_| "campaign ledger busy or interrupted while being updated")?;
        Ok(Lock(path))
    }

    fn reservation(&self, slot: usize) -> PathBuf {
        self.0.join(format!("{slot:02}-reservation.json"))
    }

    fn settlement(&self, slot: usize) -> PathBuf {
        self.0.join(format!("{slot:02}-settlement.json"))
    }

    fn totals(&self) -> Result<Totals, String> {
        let mut totals = Totals::default();
        for slot in 1..=SLOTS {
            let reservation = read(&self.reservation(slot))?;
            let settlement = read(&self.settlement(slot))?;
            let Some(row) = reservation else {
                if settlement.is_some() {
                    return Err("campaign ledger has a settlement without a reservation".into());
                }
                totals.first_free.get_or_insert(slot);
                continue;
            };
            if totals.first_free.is_some() {
                return Err("campaign ledger has a missing reservation".into());
            }
            let bound = Bound::from_json(&row)?;
            totals.counts[bound.model as usize] += 1;
            let charge = if let Some(settled) = settlement {
                let charge = settled["charge_nanodollars"]
                    .as_u64()
                    .ok_or("invalid settlement charge")?;
                if settled["model"].as_str() != Some(bound.model.id())
                    || !matches!(usage(&Reservation { slot, bound }, &settled), Usage::Bounded(recomputed) if recomputed == charge)
                {
                    return Err("settlement does not match bounded usage".into());
                }
                totals.spent += charge;
                charge
            } else {
                totals.pending += 1;
                totals.reserved += bound.charge;
                bound.charge
            };
            if matches!(bound.model, Model::Fable | Model::Opus) {
                totals.fable += charge;
            }
        }
        if totals.openai_committed() > OPENAI_CAP
            || totals.fable > FABLE_CAP
            || [Model::Fable, Model::Sol, Model::Astra, Model::Opus]
                .into_iter()
                .any(|model| totals.counts[model as usize] > model.slots())
        {
            return Err("campaign ledger exceeds an authorized cap".into());
        }
        Ok(totals)
    }

    pub fn status(&self) -> Result<Value, String> {
        let _lock = self.lock()?;
        let totals = self.totals()?;
        Ok(json!({
            "spent_nanodollars_upper_bound": totals.spent,
            "outstanding_nanodollars": totals.reserved,
            "remaining_nanodollars": FABLE_CAP + OPENAI_CAP - totals.committed(),
            "fable_committed_nanodollars": totals.fable,
            "fable_remaining_nanodollars": FABLE_CAP - totals.fable,
            "openai_committed_nanodollars": totals.openai_committed(),
            "openai_remaining_nanodollars": OPENAI_CAP - totals.openai_committed(),
            "attempts": {
                "fable": totals.counts[Model::Fable as usize],
                "sol": totals.counts[Model::Sol as usize],
                "astra": totals.counts[Model::Astra as usize],
                "opus": totals.counts[Model::Opus as usize],
            },
            "outstanding": totals.pending,
            "halted": self.0.join("halt.json").exists(),
        }))
    }

    pub fn reserve(&self, bound: Bound, request_sha256: &str) -> Result<Reservation, String> {
        let _lock = self.lock()?;
        if self.0.join("halt.json").exists() {
            return Err("campaign halted by an observed usage or model mismatch".into());
        }
        let totals = self.totals()?;
        totals.check(bound)?;
        let slot = totals
            .first_free
            .ok_or("no campaign attempt slots remain")?;
        let row = bound.to_json(request_sha256);
        Bound::from_json(&row)?;
        write_new(&self.reservation(slot), &row)?;
        Ok(Reservation { slot, bound })
    }

    pub fn halt(&self, reservation: &Reservation, reason: &str) -> Result<(), String> {
        // Publish even when another process is briefly updating the ledger.
        let path = self.0.join("halt.json");
        if path.exists() {
            return Ok(());
        }
        write_new(
            &path,
            &json!({ "slot": reservation.slot, "reason": reason }),
        )
    }

    pub fn reserve_and_run<T>(
        &self,
        bound: Bound,
        request_sha256: &str,
        work: impl FnOnce(&Reservation) -> Result<T, String>,
    ) -> Result<(Reservation, T), String> {
        let reservation = self.reserve(bound, request_sha256)?;
        let result = work(&reservation)?;
        Ok((reservation, result))
    }

    pub fn settle(
        &self,
        reservation: &Reservation,
        reply: &Value,
        charge: u64,
    ) -> Result<(), String> {
        let _lock = self.lock()?;
        if reply["model"].as_str() != Some(reservation.bound.model.id())
            || !matches!(usage(reservation, reply), Usage::Bounded(recomputed) if recomputed == charge)
        {
            return Err("settlement does not match bounded usage".into());
        }
        write_new(
            &self.settlement(reservation.slot),
            &json!({
                "charge_nanodollars": charge,
                "model": reply["model"],
                "response_id": reply["id"],
                "usage": reply["usage"],
                "service_tier": reply["service_tier"],
            }),
        )
    }
}

pub enum Usage {
    Bounded(u64),
    Unknown,
    Breach(&'static str),
}

pub fn usage(reservation: &Reservation, reply: &Value) -> Usage {
    let bound = reservation.bound;
    let usage = &reply["usage"];
    let (Some(input), Some(output)) = (
        usage["input_tokens"].as_u64(),
        usage["output_tokens"].as_u64(),
    ) else {
        return Usage::Unknown;
    };
    let input = if matches!(bound.model, Model::Fable | Model::Opus) {
        let optional_count = |field: &str| {
            let value = &usage[field];
            if value.is_null() {
                Some(0)
            } else {
                value.as_u64()
            }
        };
        let (Some(write), Some(read)) = (
            optional_count("cache_creation_input_tokens"),
            optional_count("cache_read_input_tokens"),
        ) else {
            return Usage::Unknown;
        };
        if write > 0 {
            return Usage::Breach("unexpected cache write pricing");
        }
        let Some(input) = input.checked_add(read) else {
            return Usage::Breach("input usage overflow");
        };
        input
    } else {
        if !matches!(
            reply["service_tier"].as_str(),
            None | Some("default" | "standard")
        ) {
            return Usage::Breach("unexpected OpenAI service tier");
        }
        let writes = &usage["input_tokens_details"]["cache_write_tokens"];
        if !writes.is_null() {
            match writes.as_u64() {
                Some(0) => {}
                Some(_) => return Usage::Breach("unexpected OpenAI cache write pricing"),
                None => return Usage::Unknown,
            }
        }
        input
    };
    if input > bound.input || output > bound.output {
        return Usage::Breach("reported usage exceeds reserved input or output");
    }
    match bound.model.cost(input, output) {
        Some(charge) if charge <= bound.charge => Usage::Bounded(charge),
        _ => Usage::Breach("reported usage exceeds reserved amount"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU32, Ordering};

    const HASH: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";

    struct Fixture {
        ledger: Ledger,
    }

    impl Fixture {
        fn new() -> Self {
            static NEXT: AtomicU32 = AtomicU32::new(0);
            let path = std::env::temp_dir().join(format!(
                "omega-codex-review-test-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            Ledger::initialize(&path).expect("create unique mock campaign");
            Self {
                ledger: Ledger::open(&path).unwrap(),
            }
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            for path in fs::read_dir(&self.ledger.0).unwrap() {
                fs::remove_file(path.unwrap().path()).unwrap();
            }
            fs::remove_dir(&self.ledger.0).unwrap();
        }
    }

    fn mock_reply(model: Model, input: u64, output: u64) -> Value {
        json!({
            "id": "mock-reply",
            "model": model.id(),
            "usage": { "input_tokens": input, "output_tokens": output },
        })
    }

    #[test]
    fn model_and_token_caps_bound_exact_maximum_charges() {
        let fable = Bound::new(Model::Fable, None, 1).unwrap();
        assert_eq!(fable.charge, 13_120_000_000);
        let sol = Bound::new(Model::Sol, Some(32_000), 128_000).unwrap();
        assert_eq!(sol.input, 40_000);
        assert_eq!(sol.charge, 1_360_000_000);
        let astra = Bound::new(Model::Astra, Some(32_000), 128_000).unwrap();
        assert_eq!(astra.charge, 6_800_000_000);
        assert_eq!(10 * sol.charge + astra.charge, 20_400_000_000);
        assert_eq!(Bound::new(Model::Sol, Some(1), 1).unwrap().input, 2);
        assert!(Bound::new(Model::Sol, Some(32_001), 128_000).is_err());
        assert!(Bound::new(Model::Sol, None, 1).is_err());
        assert!(Bound::new(Model::Astra, Some(7), 128_001).is_err());
        assert!(Bound::new(Model::Fable, None, 0).is_err());
        assert!(Model::parse("gpt-6.1-sol-unapproved").is_err());
    }

    #[test]
    fn timeout_and_unknown_response_leave_reservations_on_disk() {
        let fixture = Fixture::new();
        let ledger = &fixture.ledger;
        assert!(Ledger::initialize(&ledger.0).is_err());
        let fable = Bound::new(Model::Fable, None, OUTPUT_CAP).unwrap();
        let result = ledger.reserve_and_run::<()>(fable, HASH, |slot| {
            let row = read(&ledger.reservation(slot.slot())).unwrap().unwrap();
            assert_eq!(row["reserved_nanodollars"], 13_120_000_000u64);
            assert_eq!(row["request_sha256"], HASH);
            Err("mock transport timeout".into())
        });
        assert_eq!(result.unwrap_err(), "mock transport timeout");
        let reopened = Ledger::open(&ledger.0).unwrap();
        assert_eq!(
            reopened.status().unwrap()["outstanding_nanodollars"],
            13_120_000_000u64
        );
        let cap = reopened.reserve_and_run::<()>(fable, HASH, |_| panic!("sent over Fable cap"));
        assert!(cap.unwrap_err().contains("$20"));
        let sol = Bound::new(Model::Sol, Some(4), OUTPUT_CAP).unwrap();
        let (slot, _reply) = reopened
            .reserve_and_run(sol, HASH, |_| Ok(json!({ "model": Model::Sol.id() })))
            .unwrap();
        assert!(matches!(usage(&slot, &Value::Null), Usage::Unknown));
        assert_eq!(reopened.status().unwrap()["outstanding"], 2);
    }

    #[test]
    fn settlement_releases_excess_reservation_but_never_reuses_attempts() {
        let fixture = Fixture::new();
        let ledger = &fixture.ledger;
        let fable = Bound::new(Model::Fable, None, OUTPUT_CAP).unwrap();
        for n in 1..=5 {
            let (slot, reply) = ledger
                .reserve_and_run(fable, HASH, |_| Ok(mock_reply(Model::Fable, 10, 20)))
                .unwrap();
            assert_eq!(slot.slot(), n);
            let Usage::Bounded(charge) = usage(&slot, &reply) else {
                panic!("expected usage");
            };
            assert_eq!(charge, 880_000);
            ledger.settle(&slot, &reply, charge).unwrap();
            assert!(ledger.settle(&slot, &reply, charge).is_err());
        }
        let status = ledger.status().unwrap();
        assert_eq!(status["outstanding_nanodollars"], 0);
        assert_eq!(status["spent_nanodollars_upper_bound"], 4_400_000);
        assert_eq!(status["attempts"]["fable"], 5);
        assert!(ledger
            .reserve(fable, HASH)
            .unwrap_err()
            .contains("attempt limit"));
    }

    #[test]
    fn separate_caps_allow_full_fable_and_all_openai_reservations() {
        let fixture = Fixture::new();
        let ledger = &fixture.ledger;
        let fable = Bound::new(Model::Fable, None, OUTPUT_CAP).unwrap();
        let sol = Bound::new(Model::Sol, Some(32_000), OUTPUT_CAP).unwrap();
        let astra = Bound::new(Model::Astra, Some(32_000), OUTPUT_CAP).unwrap();
        ledger.reserve(fable, HASH).unwrap();
        for _ in 0..10 {
            ledger.reserve(sol, HASH).unwrap();
        }
        ledger.reserve(astra, HASH).unwrap();
        let status = ledger.status().unwrap();
        assert_eq!(status["fable_committed_nanodollars"], 13_120_000_000u64);
        assert_eq!(status["fable_remaining_nanodollars"], 6_880_000_000u64);
        assert_eq!(status["openai_committed_nanodollars"], 20_400_000_000u64);
        assert_eq!(status["openai_remaining_nanodollars"], 4_600_000_000u64);
        assert_eq!(status["remaining_nanodollars"], 11_480_000_000u64);
        assert!(ledger
            .reserve(sol, HASH)
            .unwrap_err()
            .contains("attempt limit"));
        assert!(ledger
            .reserve(astra, HASH)
            .unwrap_err()
            .contains("attempt limit"));
        assert!(ledger.reserve(fable, HASH).unwrap_err().contains("$20"));
    }

    #[test]
    fn opus_and_fable_share_the_anthropic_cap() {
        let fixture = Fixture::new();
        let ledger = &fixture.ledger;
        let opus = Bound::new(Model::Opus, None, OUTPUT_CAP).unwrap();
        let fable = Bound::new(Model::Fable, None, OUTPUT_CAP).unwrap();
        assert_eq!(opus.charge, 6_560_000_000);
        ledger.reserve(opus, HASH).unwrap();
        ledger.reserve(fable, HASH).unwrap();
        assert!(ledger.reserve(opus, HASH).unwrap_err().contains("$20"));
        assert_eq!(
            ledger.status().unwrap()["fable_committed_nanodollars"],
            19_680_000_000u64
        );
    }

    #[test]
    fn openai_cap_rejects_overflow_independently_of_fable_capacity() {
        // The model/attempt limits bind earlier at the current rates. Exercise the
        // explicit provider cap with a synthetic aggregate at its boundary.
        let totals = Totals {
            reserved: OPENAI_CAP - 1,
            ..Totals::default()
        };
        let sol = Bound::new(Model::Sol, Some(1), 1).unwrap();
        let fable = Bound::new(Model::Fable, None, 1).unwrap();
        assert!(totals.check(sol).unwrap_err().contains("$25 OpenAI"));
        totals.check(fable).unwrap();
    }

    #[test]
    fn observed_breach_retains_reservation_and_halts_campaign() {
        let fixture = Fixture::new();
        let ledger = &fixture.ledger;
        let sol = Bound::new(Model::Sol, Some(4), OUTPUT_CAP).unwrap();
        let (slot, response) = ledger
            .reserve_and_run(sol, HASH, |_| Ok(mock_reply(Model::Sol, 6, 16)))
            .unwrap();
        let Usage::Breach(reason) = usage(&slot, &response) else {
            panic!("expected a breach");
        };
        ledger.halt(&slot, reason).unwrap();
        let status = ledger.status().unwrap();
        assert_eq!(status["halted"], true);
        assert_eq!(status["outstanding"], 1);
        assert!(ledger.reserve(sol, HASH).unwrap_err().contains("halted"));
    }

    #[test]
    fn openai_cache_write_never_settles_at_the_base_rate() {
        let fixture = Fixture::new();
        let sol = Bound::new(Model::Sol, Some(2048), OUTPUT_CAP).unwrap();
        let slot = fixture.ledger.reserve(sol, HASH).unwrap();
        let mut reply = mock_reply(Model::Sol, 2048, 16);
        reply["usage"]["input_tokens_details"]["cache_write_tokens"] = json!(1024);
        assert!(matches!(usage(&slot, &reply), Usage::Breach(_)));
        assert!(fixture.ledger.settle(&slot, &reply, 4_256_000).is_err());
        let status = fixture.ledger.status().unwrap();
        assert_eq!(status["outstanding"], 1);
        assert_eq!(status["spent_nanodollars_upper_bound"], 0);
    }

    #[test]
    fn concurrent_or_interrupted_ledger_update_fails_closed() {
        let fixture = Fixture::new();
        let ledger = &fixture.ledger;
        let fable = Bound::new(Model::Fable, None, OUTPUT_CAP).unwrap();
        let lock = ledger.lock().unwrap();
        assert!(ledger.reserve(fable, HASH).unwrap_err().contains("busy"));
        drop(lock);
        // A partial reservation can be present after a process interruption.
        fs::write(ledger.reservation(1), b"{").unwrap();
        assert!(ledger
            .reserve(fable, HASH)
            .unwrap_err()
            .contains("invalid campaign ledger JSON"));
    }
}
