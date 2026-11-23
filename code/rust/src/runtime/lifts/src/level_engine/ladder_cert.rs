//! The lift certifier for a reading ladder. AuthorityEffect: None.
//!
//! Port of the Level Engine's `ladder_cert.py`. Every condition of a stage
//! change is recomputed from the carrier's pinned evidence, never read from
//! the proposal. All sixteen step conditions are evaluated; nothing
//! short-circuits. The chain condition is evaluated over the steps in order,
//! and the certified depth is the longest licensed prefix of an unbroken
//! chain. The down map is the carrier's own; the same step is also certified
//! with the harness's partial restriction as a diagnostic, which never enters
//! the verdict or the depth.

use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigUint;
use num_traits::Zero;
use serde_json::{json, Map, Value};

use super::ladder::{
    big_json, carrier_forget, collisions, explore, full_tables, functional, harness_restrict,
    key_at, keys, leaves_digest, lift_table, minima, py_index, py_list, run, universe_size, Fault,
    Key, Leaf, Minimum, Out, Setting, Table,
};
use super::pyjson::{self, Refusal};
use super::pyval::{is_plain_int, is_py_int, py_bool, py_eq, py_int, py_repr, py_str, py_str_opt};

/// (condition, section, depth criterion, refusal code)
pub const CONDITIONS: [(&str, &str, &str, &str); 16] = [
    ("survivor", "5.1", "R2.2", "NO_CERTIFIED_SURVIVOR"),
    ("claims_fixed", "5.1", "R2.2", "CLAIM_FROZEN"),
    ("exhaustion", "5.2", "R2.4", "EXHAUSTION_NOT_CLOSED"),
    ("context_witness", "5.3", "R2.3", "NO_CONTEXT_WITNESS"),
    (
        "class_preregistered",
        "5.4",
        "R2.5",
        "CLASS_NOT_PREREGISTERED",
    ),
    ("minimal", "5.4", "R2.6", "NOT_MINIMAL_OVER_A_CLASS"),
    ("traceable", "5.5", "R2.5", "UNTRACEABLE"),
    ("resolved", "5.5", "R2.6", "NOT_RESOLVED"),
    ("preserved", "5.5", "R2.7", "NOT_PRESERVED"),
    ("rollback", "5.5", "R2.8", "RR-ROLLBACK"),
    ("non_descent", "5.5", "R2.8", "RR-NON-DESCENT"),
    ("nontrivial", "5.5", "R2.9", "RR-TRIVIAL-LIFT"),
    ("survival", "5.6", "R2.10", "SILENT_DRIFT"),
    ("authority", "5.7", "R2.13", "AUTHORITY_FIELD"),
    ("budget", "5.8", "R2.11", "BUDGET_NOT_DECREASING"),
    ("replay", "5.5", "R2.13", "REPLAY_MISMATCH"),
];
pub const CHAIN: (&str, &str, &str, &str) = ("chain", "5", "R2.1", "CHAIN_BROKEN");
const STOPS: [&str; 5] = [
    "continued",
    "saturated",
    "blocked",
    "self_reference_stop",
    "budget_exhausted",
];
const FORBIDDEN_FIELDS: [&str; 7] = [
    "licence",
    "license",
    "licensed",
    "execute",
    "execution",
    "activate",
    "activation",
];

fn condition_code(name: &str) -> Option<&'static str> {
    if name == CHAIN.0 {
        return Some(CHAIN.3);
    }
    CONDITIONS.iter().find(|c| c.0 == name).map(|c| c.3)
}

/// A down map the certifier can apply.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DownKind {
    /// The carrier's `Record.forget`.
    Forget,
    /// The harness's partial restriction at this source width.
    Partial(usize),
    /// A wrong map reading the next record entry (tests only).
    Shifted,
}

/// The certifier's maps. Production uses [`Hooks::default`]; the other
/// fields replace one map, as the Python tests did by monkeypatching.
#[derive(Debug, Clone)]
pub struct Hooks {
    carrier_down: Vec<(String, usize, usize, DownKind)>,
    explore_skip_first: bool,
    wrong_lift: bool,
    defaulting_restrict: bool,
}

impl Default for Hooks {
    fn default() -> Self {
        Self {
            carrier_down: vec![("forget".to_owned(), 1, 2, DownKind::Forget)],
            explore_skip_first: false,
            wrong_lift: false,
            defaulting_restrict: false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Condition {
    pub name: String,
    pub section: String,
    pub criterion: String,
    pub passed: bool,
    pub code: String,
    pub detail: String,
}

impl Condition {
    /// The record shape: `code` is `OK` when the condition passed.
    pub fn to_json(&self) -> Value {
        json!({"code": if self.passed { "OK" } else { self.code.as_str() }, "criterion": self.criterion,
               "detail": self.detail, "name": self.name, "passed": self.passed, "section": self.section})
    }

    /// The wire shape: the refusal code is kept whether or not it passed.
    pub fn to_wire(&self) -> Value {
        json!({"code": self.code, "criterion": self.criterion, "detail": self.detail, "name": self.name,
               "passed": self.passed, "section": self.section})
    }
}

#[derive(Debug, Clone)]
pub struct StepResult {
    pub step: String,
    pub variant: &'static str,
    pub conditions: Vec<Condition>,
    pub facts: Map<String, Value>,
}

impl StepResult {
    pub fn licensed(&self) -> bool {
        self.conditions.iter().all(|c| c.passed)
    }

    pub fn failed(&self) -> Vec<String> {
        self.conditions
            .iter()
            .filter(|c| !c.passed)
            .map(|c| c.code.clone())
            .collect()
    }

    pub fn to_wire(&self) -> Value {
        json!({"step": self.step, "variant": self.variant, "licensed": self.licensed(),
               "conditions": self.conditions.iter().map(Condition::to_wire).collect::<Vec<_>>(),
               "facts": Value::Object(self.facts.clone())})
    }
}

#[derive(Debug, Clone)]
pub struct Pinned {
    pub evidence: Value,
    pub lean_reports: BTreeMap<String, Vec<String>>,
    pub setting: Setting,
    pub class_doc: Value,
    pub class_sha256: String,
    pub preregistered_sha256: Option<String>,
}

impl Pinned {
    pub fn summary(&self) -> Value {
        json!({"setting": self.setting.to_json(), "class_sha256": self.class_sha256,
               "preregistered_sha256": self.preregistered_sha256})
    }
}

// ---------------------------------------------------------------- shapes

fn crash(detail: impl Into<String>) -> Fault {
    Fault::Crash(detail.into())
}

fn field<'a>(doc: &'a Value, name: &str) -> Out<&'a Value> {
    doc.get(name)
        .ok_or_else(|| crash(format!("KeyError: {name:?}")))
}

pub fn pointer<'a>(doc: &'a Value, path: &Value) -> Out<&'a Value> {
    let parts = path
        .as_array()
        .ok_or_else(|| crash("a pointer is a list"))?;
    let mut cur = doc;
    for part in parts {
        let next = match (part, cur) {
            (Value::String(key), Value::Object(fields)) => fields.get(key),
            (p, Value::Array(items)) if is_py_int(p) => py_int(p)
                .and_then(|i| usize::try_from(i).ok())
                .and_then(|i| items.get(i)),
            _ => None,
        };
        cur = next.ok_or_else(|| {
            Fault::refused(
                "POINTER",
                format!("no {} along {}", py_repr(part), py_repr(path)),
            )
        })?;
    }
    Ok(cur)
}

fn to_i64(value: &Value) -> Out<i64> {
    py_int(value)
        .and_then(|i| i64::try_from(i).ok())
        .or_else(|| value.as_str().and_then(|s| s.trim().parse().ok()))
        .ok_or_else(|| crash(format!("int() of {}", py_repr(value))))
}

pub fn ints(obj: &Value) -> Out<Vec<i64>> {
    let refuse = || Fault::refused("NOT_A_TAPE", "expected a list of data");
    let items = obj.as_array().ok_or_else(refuse)?;
    items
        .iter()
        .map(|x| {
            if is_plain_int(x) {
                x.as_i64().ok_or_else(refuse)
            } else {
                Err(refuse())
            }
        })
        .collect()
}

pub fn list(obj: &Value) -> Out<&Vec<Value>> {
    obj.as_array()
        .ok_or_else(|| Fault::refused("NOT_A_LIST", "expected a list"))
}

fn table_of(pairs: &Value) -> Out<Table> {
    let items = pairs
        .as_array()
        .ok_or_else(|| crash("a table is a list of pairs"))?;
    let mut out = Table::new();
    for item in items {
        let pair = item
            .as_array()
            .filter(|p| p.len() == 2)
            .ok_or_else(|| crash("a table row is a pair"))?;
        let key: Key = pair[0]
            .as_array()
            .ok_or_else(|| crash("a key is a list"))?
            .iter()
            .map(to_i64)
            .collect::<Out<_>>()?;
        let value = if pair[1].is_null() {
            None
        } else {
            Some(to_i64(&pair[1])?)
        };
        out.insert(key, value);
    }
    Ok(out)
}

fn exhibit_table(enablements: &Value) -> Out<Table> {
    let rows = enablements
        .as_array()
        .ok_or_else(|| crash("enablements are a list"))?;
    let mut out = Table::new();
    for row in rows {
        let row = row
            .as_array()
            .ok_or_else(|| crash("an enablement is a list"))?;
        let (last, key) = row
            .split_last()
            .ok_or_else(|| crash("an empty enablement"))?;
        out.insert(
            key.iter().map(to_i64).collect::<Out<_>>()?,
            Some(to_i64(last)?),
        );
    }
    Ok(out)
}

fn minimum_table(m: &Minimum) -> Table {
    m.iter().map(|(k, v)| (k.clone(), Some(*v))).collect()
}

fn minima_json(mins: &[Minimum]) -> Value {
    Value::Array(
        mins.iter()
            .map(|m| Value::Array(m.iter().map(|(k, v)| json!([k, v])).collect()))
            .collect(),
    )
}

/// The pinned claims: the setting and the class, read from the carrier's evidence.
pub fn load_pinned(
    props: &Value,
    evidence: Value,
    lean: &Value,
    class_doc: Value,
    class_text: &str,
    frozen: &Value,
) -> Out<Pinned> {
    let reports_raw = field(lean, "reports")?
        .as_object()
        .ok_or_else(|| crash("lean reports are a dict"))?;
    let mut lean_reports = BTreeMap::new();
    for (name, axioms) in reports_raw {
        let axioms = axioms
            .as_array()
            .ok_or_else(|| crash("an axiom report is a list"))?;
        lean_reports.insert(name.clone(), axioms.iter().map(py_str).collect());
    }
    let st = field(props, "setting")?;
    let n = pointer(&evidence, field(st, "n_pointer")?)?;
    let ops = pointer(&evidence, field(st, "ops_pointer")?)?;
    if !is_py_int(n) || !ops.is_array() {
        return Err(crash("the pinned setting is not a count and a list"));
    }
    let ops = ops
        .as_array()
        .into_iter()
        .flatten()
        .map(ints)
        .collect::<Out<Vec<_>>>()?;
    let setting = Setting::new(to_i64(n)?, ops)?;
    let pre = frozen
        .get("pre_registered")
        .cloned()
        .unwrap_or_else(|| json!({}));
    let pre = pre
        .as_object()
        .ok_or_else(|| crash("pre_registered is a dict"))?;
    let class_path = props.get("class");
    let entry = pre
        .values()
        .find(|v| v.is_object() && py_eq(v.get("path"), class_path));
    let preregistered_sha256 = match entry {
        Some(e) => Some(py_str(field(e, "sha256")?)),
        None => None,
    };
    Ok(Pinned {
        evidence,
        lean_reports,
        setting,
        class_doc,
        class_sha256: pyjson::sha256_tag(class_text.as_bytes()),
        preregistered_sha256,
    })
}

/// Widths by member name, with Python dict semantics (first position, last value).
fn widths(pinned: &Pinned) -> Out<Vec<(String, usize)>> {
    let members = field(&pinned.class_doc, "members")?
        .as_array()
        .ok_or_else(|| crash("members are a list"))?;
    let mut out: Vec<(String, usize)> = Vec::new();
    for m in members {
        let name = py_str(field(m, "name")?);
        let width = usize::try_from(to_i64(field(m, "key_width")?)?)
            .map_err(|_| crash("negative key width"))?;
        match out.iter_mut().find(|(n, _)| *n == name) {
            Some(slot) => slot.1 = width,
            None => out.push((name, width)),
        }
    }
    Ok(out)
}

fn width_of(ws_all: &[(String, usize)], name: &str) -> Option<usize> {
    ws_all.iter().find(|(n, _)| n == name).map(|(_, w)| *w)
}

// ---------------------------------------------------------------- the certifier

/// Which down map a step uses.
#[derive(Debug, Clone)]
enum Down {
    Harness(usize),
    Carrier(DownKind),
}

struct Cert<'a> {
    pinned: &'a Pinned,
    hooks: &'a Hooks,
    policy: &'a BTreeSet<String>,
}

struct StepCtx<'a> {
    props: &'a Value,
    steps: &'a [Value],
    index: usize,
    step: &'a Value,
    variant: &'static str,
    s: &'a Setting,
    ws_all: Vec<(String, usize)>,
    src: String,
    tgt: String,
    ws: usize,
    wt: usize,
    demand: Vec<i64>,
    fuel: i64,
}

impl Cert<'_> {
    fn explore(&self, w: usize, s: &Setting, start: i64, fuel: i64) -> Out<Vec<Leaf>> {
        let mut leaves = explore(w, s, start, fuel)?;
        if self.hooks.explore_skip_first && !leaves.is_empty() {
            leaves.remove(0);
        }
        Ok(leaves)
    }

    fn lift(&self, t: &Table, ws: usize, wt: usize, s: &Setting) -> Out<Table> {
        if !self.hooks.wrong_lift {
            return lift_table(t, ws, wt, s);
        }
        Ok(keys(wt, s)
            .into_iter()
            .filter_map(|k| {
                let head = k[..ws.min(k.len())].to_vec();
                t.get(&head).map(|v| (k, *v))
            })
            .collect())
    }

    fn restrict(&self, t: &Table, ws: usize, s: &Setting) -> Out<Table> {
        if !self.hooks.defaulting_restrict {
            return harness_restrict(t, ws, s);
        }
        let mut out = Table::new();
        for (k, v) in t {
            out.entry(super::ladder::py_tail(k, ws)).or_insert(*v);
        }
        Ok(out)
    }

    fn apply_down(&self, down: &Down, t: &Table, s: &Setting) -> Out<Table> {
        match down {
            Down::Harness(ws) => self.restrict(t, *ws, s),
            Down::Carrier(DownKind::Forget) => Ok(carrier_forget(t, s)),
            Down::Carrier(DownKind::Partial(ws)) => harness_restrict(t, *ws, s),
            Down::Carrier(DownKind::Shifted) => Ok((0..s.n)
                .map(|x| (vec![x], t.get(&vec![x, (x + 1) % s.n]).copied().flatten()))
                .collect()),
        }
    }

    fn down_for(&self, c: &StepCtx<'_>) -> Option<Down> {
        if c.variant == "harness" {
            return Some(Down::Harness(c.ws));
        }
        let name = c.step.get("down_map")?.as_str()?;
        let (_, src_w, tgt_w, kind) = self.hooks.carrier_down.iter().find(|(n, ..)| n == name)?;
        ((*src_w, *tgt_w) == (c.ws, c.wt)).then(|| Down::Carrier(kind.clone()))
    }

    fn census_agrees(&self, evidence: &Value) -> Out<bool> {
        let lad = pointer(evidence, &json!(["depth_two", "ladder"]))?;
        if !lad.is_object() {
            return Err(crash("the census ladder is a dict"));
        }
        let ops = list(field(lad, "ops_in_index_order")?)?
            .iter()
            .map(ints)
            .collect::<Out<Vec<_>>>()?;
        let s2 = Setting::new(2, ops)?;
        let fuel = to_i64(field(lad, "fuel")?)?;
        let mut below: BTreeSet<Vec<i64>> = BTreeSet::new();
        let mut ok = true;
        for (w, row) in [1usize, 2, 3].into_iter().zip(list(field(lad, "rows")?)?) {
            let mut tapes: BTreeSet<Vec<i64>> = BTreeSet::new();
            for st in 0..s2.n {
                for lf in self.explore(w, &s2, st, fuel)? {
                    tapes.insert(lf.tape);
                }
            }
            if ok {
                let realised = py_eq(
                    Some(&json!(tapes.len())),
                    Some(field(row, "tapes_realised")?),
                );
                let mut all_functional = true;
                for t in &tapes {
                    if !functional(t, w)? {
                        all_functional = false;
                        break;
                    }
                }
                ok = realised && all_functional;
            }
            if w > 1 {
                if ok {
                    let mut breaking = Vec::new();
                    for t in &tapes {
                        if !functional(t, w - 1)? {
                            breaking.push(t.clone());
                        }
                    }
                    ok = py_eq(
                        Some(&json!(breaking)),
                        Some(field(row, "tapes_breaking_the_ceiling_below")?),
                    );
                }
                if ok {
                    let fresh: Vec<Vec<i64>> = tapes.difference(&below).cloned().collect();
                    ok = py_eq(
                        Some(&json!(fresh)),
                        Some(field(row, "tapes_the_depth_below_cannot_realise")?),
                    );
                }
            }
            below = tapes;
        }
        Ok(ok)
    }

    fn certify_step(&self, props: &Value, index: usize, variant: &'static str) -> Out<StepResult> {
        let steps = field(props, "steps")?
            .as_array()
            .ok_or_else(|| crash("steps are a list"))?;
        let step = steps
            .get(index)
            .ok_or_else(|| crash("step index out of range"))?;
        if !step.is_object() {
            return Err(crash("a step is a dict"));
        }
        let ws_all = widths(self.pinned)?;
        let src = py_str(field(step, "source")?);
        let tgt = py_str(field(step, "target")?);
        let ws = width_of(&ws_all, &src).unwrap_or(0);
        let wt = width_of(&ws_all, &tgt).unwrap_or(0);
        let demand = ints(pointer(
            &self.pinned.evidence,
            field(step, "demand_pointer")?,
        )?)?;
        if demand.is_empty() {
            return Err(crash("IndexError: an empty demand"));
        }
        let fuel = demand.len() as i64 - 1;
        let c = StepCtx {
            props,
            steps,
            index,
            step,
            variant,
            s: &self.pinned.setting,
            ws_all,
            src,
            tgt,
            ws,
            wt,
            demand,
            fuel,
        };
        let mut res: Vec<Condition> = Vec::new();
        let mut facts = Map::new();
        facts.insert("demand".into(), json!(c.demand));
        facts.insert("source".into(), json!(c.src));
        facts.insert("target".into(), json!(c.tgt));
        facts.insert("source_key_width".into(), json!(c.ws));
        facts.insert("target_key_width".into(), json!(c.wt));

        let leaves = if ws > 0 {
            self.explore(ws, c.s, c.demand[0], fuel)?
        } else {
            Vec::new()
        };
        let covered: BigUint = leaves.iter().map(|l| l.weight.clone()).sum();
        let size = if ws > 0 {
            universe_size(ws, c.s)?
        } else {
            BigUint::zero()
        };
        let realizers: BigUint = leaves
            .iter()
            .filter(|l| l.tape == c.demand)
            .map(|l| l.weight.clone())
            .sum();
        facts.insert(
            "same_level_search".into(),
            json!({
            "closed": covered == size && !size.is_zero(), "covered": big_json(&covered),
            "leaves": leaves.len(), "leaves_sha256": leaves_digest(&leaves)?,
            "move_universe_size": big_json(&size), "realizers": big_json(&realizers)}),
        );

        self.certify_51(&mut res, &mut facts, &c, &realizers, &size)?;
        record(
            &mut res,
            "exhaustion",
            covered == size
                && !size.is_zero()
                && py_eq(step.get("move_universe_size"), Some(&big_json(&size))),
            format!(
                "covered {covered} of {size}; declared {}",
                py_str_opt(step.get("move_universe_size"))
            ),
        );
        let found = self.certify_53(&mut res, &mut facts, &c)?;
        let (mins, answer) = self.certify_54(&mut res, &mut facts, &c)?;
        self.certify_traceable(&mut res, &c, &answer)?;
        self.certify_resolved(&mut res, &c, &answer)?;
        let (old_tapes, pres_ok) = self.certify_preserved(&mut res, &mut facts, &c, &size)?;
        let (down, old_cases, old_programs) = self.certify_rollback(&mut res, &c, &leaves)?;
        self.certify_non_descent(
            &mut res,
            &mut facts,
            &c,
            &mins,
            down.as_ref(),
            old_cases,
            &old_programs,
        )?;
        self.certify_nontrivial(&mut res, &mut facts, &c, found, &answer)?;
        self.certify_56(&mut res, &mut facts, &c, &old_tapes, pres_ok)?;
        let auth_ok = py_eq(props.get("authority_effect"), Some(&json!("None")))
            && !has_forbidden(step)
            && !has_forbidden(props);
        record(
            &mut res,
            "authority",
            auth_ok,
            if auth_ok {
                "no licence, execution or activation field"
            } else {
                "an authority field"
            }
            .to_owned(),
        );
        let bb = step.get("budget_before");
        let ba = step.get("budget_after");
        let bud_ok = match (
            bb.filter(|v| is_plain_int(v)).and_then(py_int),
            ba.filter(|v| is_plain_int(v)).and_then(py_int),
        ) {
            (Some(b), Some(a)) => {
                a >= num_bigint::BigInt::zero()
                    && a < b
                    && step
                        .get("stop")
                        .and_then(Value::as_str)
                        .is_some_and(|s| STOPS.contains(&s))
            }
            _ => false,
        };
        record(
            &mut res,
            "budget",
            bud_ok,
            format!(
                "{} -> {}, stop {}",
                py_str_opt(bb),
                py_str_opt(ba),
                py_str_opt(step.get("stop"))
            ),
        );
        self.certify_replay(&mut res, &c)?;

        let mut lean = Vec::new();
        let names = match step.get("lean") {
            Some(v) => list(v)?.clone(),
            None => Vec::new(),
        };
        for name in names {
            let name = py_str(&name);
            let ax = self.pinned.lean_reports.get(&name);
            lean.push(json!({"axioms": ax, "name": name,
                             "within_policy": ax.is_some_and(|a| a.iter().all(|x| self.policy.contains(x)))}));
        }
        facts.insert("lean".into(), Value::Array(lean));
        Ok(StepResult {
            step: py_str(field(step, "id")?),
            variant,
            conditions: res,
            facts,
        })
    }

    fn certify_51(
        &self,
        res: &mut Vec<Condition>,
        facts: &mut Map<String, Value>,
        c: &StepCtx<'_>,
        realizers: &BigUint,
        size: &BigUint,
    ) -> Out<()> {
        let mut dual_ok = false;
        if let Some(Value::Array(dw)) = c.step.get("dual_witness") {
            if dw.len() == 2 && c.ws > 0 {
                let (i, j) = (to_i64(&dw[0])?, to_i64(&dw[1])?);
                if 0 <= i && i < j && j < c.demand.len() as i64 - 1 {
                    let (i, j) = (i as usize, j as usize);
                    dual_ok = key_at(&c.demand, i, c.ws)? == key_at(&c.demand, j, c.ws)?
                        && c.demand[i + 1] != c.demand[j + 1];
                }
            }
        }
        let duals: Vec<Value> = if c.ws > 0 {
            collisions(&c.demand, c.ws)?
                .into_iter()
                .map(|(i, j)| json!([i, j]))
                .collect()
        } else {
            Vec::new()
        };
        facts.insert("dual_witnesses".into(), Value::Array(duals));
        record(res, "survivor", realizers.is_zero() && dual_ok && !size.is_zero(),
               format!("{realizers} programs of {size} write the demand; declared dual witness replays: {}",
                       py_bool(dual_ok)));
        let n_decl = pointer(c.props, &json!(["setting", "n"]))?;
        if !is_py_int(n_decl) {
            return Err(crash("the declared setting count is not an integer"));
        }
        let ops = list(pointer(c.props, &json!(["setting", "ops"]))?)?
            .iter()
            .map(ints)
            .collect::<Out<Vec<_>>>()?;
        let declared = Setting::new(to_i64(n_decl)?, ops)?;
        let claims_ok = ints(field(c.step, "demand")?)? == c.demand && &declared == c.s;
        record(
            res,
            "claims_fixed",
            claims_ok,
            if claims_ok {
                "declared demand and setting equal the pinned evidence"
            } else {
                "the proposal rewrites the demand or the setting"
            }
            .to_owned(),
        );
        Ok(())
    }

    fn certify_53(
        &self,
        res: &mut Vec<Condition>,
        facts: &mut Map<String, Value>,
        c: &StepCtx<'_>,
    ) -> Out<Option<(usize, usize)>> {
        let (ws, wt, demand) = (c.ws, c.wt, &c.demand);
        let mut ctx_ok = false;
        if let Some(cw @ Value::Object(_)) = c.step.get("context_witness") {
            if ws > 0 && wt > 0 {
                if let (Some(Value::Array(pos)), Some(off)) =
                    (cw.get("positions"), cw.get("separating_offset"))
                {
                    if pos.len() == 2 && is_py_int(off) {
                        let (i, j) = (to_i64(&pos[0])?, to_i64(&pos[1])?);
                        let off = to_i64(off)?;
                        if 0 <= i
                            && i < j
                            && j < demand.len() as i64 - 1
                            && 0 <= off
                            && off < wt as i64
                        {
                            let (i, j) = (i as usize, j as usize);
                            let (ki, kj) = (key_at(demand, i, wt)?, key_at(demand, j, wt)?);
                            let diff: Vec<i64> = (0..wt)
                                .filter(|t| ki[*t] != kj[*t])
                                .map(|t| (wt - 1 - t) as i64)
                                .collect();
                            ctx_ok = key_at(demand, i, ws)? == key_at(demand, j, ws)?
                                && demand[i + 1] != demand[j + 1]
                                && diff == vec![off]
                                && off >= ws as i64;
                        }
                    }
                }
            }
        }
        let mut found = None;
        if ws > 0 && wt > 0 {
            for (i, j) in collisions(demand, ws)? {
                if key_at(demand, i, wt)? != key_at(demand, j, wt)? {
                    found = Some((i, j));
                    break;
                }
            }
        }
        let witness = match found {
            None => Value::Null,
            Some((i, j)) => {
                json!({"context": format!("the entry {ws} back"), "x": key_at(demand, i, wt)?,
                                   "y": key_at(demand, j, wt)?, "positions": [i, j]})
            }
        };
        facts.insert("context_witness".into(), witness);
        record(
            res,
            "context_witness",
            ctx_ok,
            if ctx_ok {
                "the declared pair is collapsed at the source and separated by the new entry"
            } else {
                "the declared pair does not recompute as a context witness"
            }
            .to_owned(),
        );
        Ok(found)
    }

    fn certify_54(
        &self,
        res: &mut Vec<Condition>,
        facts: &mut Map<String, Value>,
        c: &StepCtx<'_>,
    ) -> Out<(Vec<Minimum>, Table)> {
        let (ws, wt) = (c.ws, c.wt);
        let mut members = c.ws_all.clone();
        members.sort_by_key(|(_, w)| *w);
        let distinct: BTreeSet<usize> = members.iter().map(|(_, w)| *w).collect();
        let pinned = self.pinned;
        let cls_ok = pinned.preregistered_sha256.as_deref() == Some(pinned.class_sha256.as_str())
            && width_of(&c.ws_all, &c.src).is_some()
            && width_of(&c.ws_all, &c.tgt).is_some()
            && distinct.len() == members.len();
        record(
            res,
            "class_preregistered",
            cls_ok,
            format!(
                "class {} pre-registered as {}",
                pinned.class_sha256,
                pinned.preregistered_sha256.as_deref().unwrap_or("None")
            ),
        );
        let mins = if wt > 0 {
            minima(wt, c.s, &c.demand)?
        } else {
            Vec::new()
        };
        let mut between_fail = true;
        for (_, w) in members.iter().filter(|(_, w)| ws < *w && *w < wt) {
            if !minima(*w, c.s, &c.demand)?.is_empty() {
                between_fail = false;
                break;
            }
        }
        let answer = table_of(field(c.step, "answer")?)?;
        let cost: i64 = mins.first().map(|m| m.len() as i64).unwrap_or(-1);
        let mut probes = Vec::new();
        for (name, w) in members.iter().filter(|(_, w)| *w > wt) {
            probes.push(
                json!({"member": name, "writes_the_demand": !minima(*w, c.s, &c.demand)?.is_empty(),
                               "refused": "NONMINIMAL_EXTENSION"}),
            );
        }
        facts.insert(
            "minimal_extension".into(),
            json!({
            "cost": cost, "tied_minima": mins.len(),
            "tied_minima_sha256": pyjson::digest_of(&minima_json(&mins))?,
            "nonminimal_probe": probes}),
        );
        let min_ok = !mins.is_empty()
            && wt > ws
            && between_fail
            && py_eq(c.step.get("tied_minima"), Some(&json!(mins.len())))
            && answer.len() as i64 == cost
            && answer.values().all(Option::is_some);
        record(
            res,
            "minimal",
            min_ok,
            format!(
                "{} tied minima of cost {cost}; answer cost {}",
                mins.len(),
                answer.len()
            ),
        );
        Ok((mins, answer))
    }

    fn certify_traceable(
        &self,
        res: &mut Vec<Condition>,
        c: &StepCtx<'_>,
        answer: &Table,
    ) -> Out<()> {
        let new_offsets: Vec<i64> = (c.ws as i64..c.wt as i64).collect();
        let reads_new = match self.restrict(answer, c.ws, c.s) {
            Ok(_) => false,
            Err(e) if e.is_non_descent() => true,
            Err(e) => return Err(e),
        };
        let offset = c.step.get("new_entry_offset");
        let in_offsets = offset.and_then(py_int).is_some_and(|o| {
            new_offsets
                .iter()
                .any(|x| num_bigint::BigInt::from(*x) == o)
        });
        let cw = c.step.get("context_witness");
        let tr_ok = in_offsets
            && new_offsets.len() == 1
            && reads_new
            && cw.is_some_and(Value::is_object)
            && py_eq(cw.and_then(|w| w.get("separating_offset")), offset);
        record(
            res,
            "traceable",
            tr_ok,
            format!(
                "new entry offsets {}; the answer reads it: {}",
                py_list(&new_offsets),
                py_bool(reads_new)
            ),
        );
        Ok(())
    }

    fn certify_resolved(
        &self,
        res: &mut Vec<Condition>,
        c: &StepCtx<'_>,
        answer: &Table,
    ) -> Out<()> {
        let written = if c.wt > 0 {
            match run(answer, c.wt, c.s, c.demand[0], c.fuel, true) {
                Ok(t) => t,
                Err(Fault::Refused(_)) => Vec::new(),
                Err(e) => return Err(e),
            }
        } else {
            Vec::new()
        };
        record(
            res,
            "resolved",
            written == c.demand,
            format!("the answer writes {}", py_list(&written)),
        );
        Ok(())
    }

    fn certify_preserved(
        &self,
        res: &mut Vec<Condition>,
        facts: &mut Map<String, Value>,
        c: &StepCtx<'_>,
        size: &BigUint,
    ) -> Out<(BTreeSet<Vec<i64>>, bool)> {
        let mut cov = BigUint::zero();
        let mut ok = c.ws > 0 && c.wt > c.ws;
        let mut old_tapes = BTreeSet::new();
        if ok {
            for start in 0..c.s.n {
                for lf in self.explore(c.ws, c.s, start, c.fuel)? {
                    cov += &lf.weight;
                    old_tapes.insert(lf.tape.clone());
                    let same = match self
                        .lift(&lf.table(), c.ws, c.wt, c.s)
                        .and_then(|t| run(&t, c.wt, c.s, start, c.fuel, true))
                    {
                        Ok(t) => t == lf.tape,
                        Err(Fault::Refused(_)) => false,
                        Err(e) => return Err(e),
                    };
                    ok = ok && same;
                }
            }
        }
        ok = ok && cov == BigUint::from(c.s.n as u64) * size;
        let sorted: Vec<&Vec<i64>> = old_tapes.iter().collect();
        facts.insert("protected".into(), json!({"distinct_old_tapes": old_tapes.len(),
            "programs_by_start": big_json(&cov), "tapes_sha256": pyjson::digest_of(&json!(sorted))?}));
        record(
            res,
            "preserved",
            ok,
            format!("{cov} source programs by start checked against their lifts"),
        );
        Ok((old_tapes, ok))
    }

    fn certify_rollback(
        &self,
        res: &mut Vec<Condition>,
        c: &StepCtx<'_>,
        leaves: &[Leaf],
    ) -> Out<(Option<Down>, u64, BigUint)> {
        let down = if c.ws > 0 && c.wt > 0 {
            self.down_for(c)
        } else {
            None
        };
        let (mut cases, mut programs) = (0u64, BigUint::zero());
        let mut ok = down.is_some();
        if let Some(d) = &down {
            let tables: Vec<(Table, BigUint)> = match full_tables(c.ws, c.s) {
                Ok(ts) => ts.into_iter().map(|t| (t, BigUint::from(1u8))).collect(),
                Err(Fault::Refused(_)) => leaves
                    .iter()
                    .map(|l| (l.table(), l.weight.clone()))
                    .collect(),
                Err(e) => return Err(e),
            };
            for (t, weight) in tables {
                cases += 1;
                programs += weight;
                let lifted = self.lift(&t, c.ws, c.wt, c.s)?;
                match self.apply_down(d, &lifted, c.s) {
                    Ok(back) => ok = ok && back == t,
                    Err(e) if e.is_non_descent() => ok = false,
                    Err(e) => return Err(e),
                }
            }
        }
        let detail = if ok {
            format!("d(u(x)) = x on {cases} old images standing for {programs} programs")
        } else if down.is_none() {
            "no carrier down map for this step".to_owned()
        } else {
            "d(u(x)) differs from x".to_owned()
        };
        record(res, "rollback", ok, detail);
        Ok((down, cases, programs))
    }

    #[allow(clippy::too_many_arguments)]
    fn certify_non_descent(
        &self,
        res: &mut Vec<Condition>,
        facts: &mut Map<String, Value>,
        c: &StepCtx<'_>,
        mins: &[Minimum],
        down: Option<&Down>,
        cases: u64,
        programs: &BigUint,
    ) -> Out<()> {
        let mut terms: Vec<Table> = mins.iter().map(minimum_table).collect();
        terms.push(exhibit_table(pointer(
            &self.pinned.evidence,
            field(c.step, "exhibit_pointer")?,
        )?)?);
        let (mut refused, mut defaulted) = (0u64, 0u64);
        if let Some(d) = down {
            for t in &terms {
                match self.apply_down(d, t, c.s) {
                    Ok(_) => defaulted += 1,
                    Err(e) if e.is_non_descent() => refused += 1,
                    Err(e) => return Err(e),
                }
            }
        }
        let map = if c.variant == "carrier" {
            c.step.get("down_map").cloned().unwrap_or(Value::Null)
        } else {
            json!("harness_partial_restriction")
        };
        facts.insert(
            "down_rule".into(),
            json!({"map": map, "old_image_identity_cases": cases,
            "old_image_programs": big_json(programs), "new_terms": terms.len(),
            "non_descent_refusals": refused, "defaulted": defaulted}),
        );
        let detail = if down.is_some() {
            format!("{refused} new terms refused, {defaulted} given an old meaning")
        } else {
            "no down map, so no new term is refused".to_owned()
        };
        record(
            res,
            "non_descent",
            down.is_some() && refused > 0 && defaulted == 0,
            detail,
        );
        Ok(())
    }

    fn certify_nontrivial(
        &self,
        res: &mut Vec<Condition>,
        facts: &mut Map<String, Value>,
        c: &StepCtx<'_>,
        found: Option<(usize, usize)>,
        answer: &Table,
    ) -> Out<()> {
        let price =
            json!({"enablements": answer.len(), "key_width_added": c.wt as i64 - c.ws as i64});
        let mut acts = false;
        if let Some((i, j)) = found {
            let oi = answer.get(&key_at(&c.demand, i, c.wt)?).copied().flatten();
            let oj = answer.get(&key_at(&c.demand, j, c.wt)?).copied().flatten();
            if let (Some(oi), Some(oj)) = (oi, oj) {
                let row_i = &c.s.ops[py_index(c.s.ops.len(), oi)?];
                let row_j = &c.s.ops[py_index(c.s.ops.len(), oj)?];
                acts = row_i[py_index(row_i.len(), c.demand[i])?]
                    != row_j[py_index(row_j.len(), c.demand[j])?];
            }
        }
        let ok = acts && py_eq(c.step.get("price"), Some(&price)) && !answer.is_empty();
        facts.insert("price".into(), price.clone());
        record(
            res,
            "nontrivial",
            ok,
            format!(
                "acts differently on the collapsed pair: {}; price {}",
                py_bool(acts),
                py_repr(&price)
            ),
        );
        Ok(())
    }

    fn certify_56(
        &self,
        res: &mut Vec<Condition>,
        facts: &mut Map<String, Value>,
        c: &StepCtx<'_>,
        old_tapes: &BTreeSet<Vec<i64>>,
        pres_ok: bool,
    ) -> Out<()> {
        let (ws, wt) = (c.ws, c.wt);
        let mut computed: BTreeMap<String, String> = BTreeMap::new();
        if ws > 0 && wt > 0 {
            let mut old_ceiling = true;
            for t in old_tapes {
                if !functional(t, ws)? {
                    old_ceiling = false;
                    break;
                }
            }
            let class = if functional(&c.demand, ws)? {
                "preserved"
            } else if old_ceiling && functional(&c.demand, wt)? {
                "refined"
            } else {
                "invalidated"
            };
            computed.insert(format!("ceiling_{}", c.src), class.to_owned());
            computed.insert(
                format!("tapes_{}", c.src),
                if pres_ok { "preserved" } else { "invalidated" }.to_owned(),
            );
        }
        let upto = if ws > 0 && wt > 0 { c.index } else { 0 };
        for prev in &c.steps[..upto] {
            if !prev.is_object() {
                return Err(crash("a step is a dict"));
            }
            let pd = ints(pointer(
                &self.pinned.evidence,
                field(prev, "demand_pointer")?,
            )?)?;
            let pw = width_of(&c.ws_all, &py_str(field(prev, "target")?)).unwrap_or(0);
            let ok = if pw != ws {
                false
            } else {
                let start = *pd
                    .first()
                    .ok_or_else(|| crash("IndexError: an empty demand"))?;
                let attempt = table_of(field(prev, "answer")?)
                    .and_then(|t| self.lift(&t, pw, wt, c.s))
                    .and_then(|t| run(&t, wt, c.s, start, pd.len() as i64 - 1, true));
                match attempt {
                    Ok(t) => t == pd,
                    Err(Fault::Refused(_)) => false,
                    Err(e) => return Err(e),
                }
            };
            computed.insert(
                format!("demand_{}", py_str(field(prev, "id")?)),
                if ok { "preserved" } else { "invalidated" }.to_owned(),
            );
        }
        let mut declared: BTreeMap<String, String> = BTreeMap::new();
        let olds = match c.step.get("old_certificates") {
            Some(v) => list(v)?.clone(),
            None => Vec::new(),
        };
        for cert in olds.iter().filter(|v| v.is_object()) {
            declared.insert(py_str(field(cert, "id")?), py_str(field(cert, "class")?));
        }
        let shown = Value::Object(
            computed
                .iter()
                .map(|(k, v)| (k.clone(), json!(v)))
                .collect(),
        );
        facts.insert("survival".into(), shown.clone());
        record(
            res,
            "survival",
            declared == computed,
            format!("computed {}", py_repr(&shown)),
        );
        Ok(())
    }

    fn certify_replay(&self, res: &mut Vec<Condition>, c: &StepCtx<'_>) -> Out<()> {
        let exhibit = exhibit_table(pointer(
            &self.pinned.evidence,
            field(c.step, "exhibit_pointer")?,
        )?)?;
        let tape = if c.wt > 0 {
            run(&exhibit, c.wt, c.s, c.demand[0], c.fuel, false)?
        } else {
            Vec::new()
        };
        let census_ok = self.census_agrees(&self.pinned.evidence)?;
        record(
            res,
            "replay",
            tape == c.demand && census_ok,
            format!(
                "the carrier's exhibit writes {}; the mirror's census agrees: {}",
                py_list(&tape),
                py_bool(census_ok)
            ),
        );
        Ok(())
    }

    fn chain(&self, props: &Value) -> Out<Condition> {
        let steps = list(field(props, "steps")?)?;
        let mut ok = !steps.is_empty();
        let mut notes: Vec<String> = Vec::new();
        let mut demands: Vec<Vec<i64>> = Vec::new();
        for (k, st) in steps.iter().enumerate() {
            if !st.is_object() {
                return Err(crash("a step is a dict"));
            }
            demands.push(ints(pointer(
                &self.pinned.evidence,
                field(st, "demand_pointer")?,
            )?)?);
            if k == 0 {
                if !py_eq(st.get("budget_before"), props.get("budget_initial")) {
                    ok = false;
                    notes.push("the first step does not start from the declared budget".to_owned());
                }
                continue;
            }
            let prev = &steps[k - 1];
            if !py_eq(st.get("source"), prev.get("target")) {
                ok = false;
                notes.push(format!(
                    "{} does not start where {} ends",
                    py_str(field(st, "id")?),
                    py_str(field(prev, "id")?)
                ));
            }
            if !py_eq(st.get("budget_before"), prev.get("budget_after")) {
                ok = false;
                notes.push(format!(
                    "{} does not start from {}'s remaining budget",
                    py_str(field(st, "id")?),
                    py_str(field(prev, "id")?)
                ));
            }
        }
        let distinct: BTreeSet<&Vec<i64>> = demands.iter().collect();
        if distinct.len() != demands.len() {
            ok = false;
            notes.push("one residual licenses two steps".to_owned());
        }
        for (k, st) in steps.iter().enumerate() {
            let last = k == steps.len() - 1;
            if py_eq(st.get("stop"), Some(&json!("continued"))) == last {
                ok = false;
                notes.push(format!(
                    "{} has the wrong stop for its place",
                    py_str(field(st, "id")?)
                ));
            }
        }
        let detail = if notes.is_empty() {
            "unbroken".to_owned()
        } else {
            notes.join("; ")
        };
        Ok(Condition {
            name: CHAIN.0.into(),
            section: CHAIN.1.into(),
            criterion: CHAIN.2.into(),
            passed: ok,
            code: CHAIN.3.into(),
            detail,
        })
    }
}

fn has_forbidden(doc: &Value) -> bool {
    doc.as_object()
        .is_some_and(|o| o.keys().any(|k| FORBIDDEN_FIELDS.contains(&k.as_str())))
}

fn record(res: &mut Vec<Condition>, name: &str, ok: bool, detail: String) {
    let (_, section, criterion, code) = CONDITIONS
        .iter()
        .copied()
        .find(|c| c.0 == name)
        .expect("a known condition");
    res.push(Condition {
        name: name.into(),
        section: section.into(),
        criterion: criterion.into(),
        passed: ok,
        code: code.into(),
        detail,
    });
}

// ---------------------------------------------------------------- the ladder

#[derive(Debug, Clone)]
pub struct LadderResult {
    pub steps: Vec<StepResult>,
    pub diagnostics: Vec<StepResult>,
    pub chain: Condition,
    pub depth: usize,
}

impl LadderResult {
    pub fn to_wire(&self) -> Value {
        json!({"steps": self.steps.iter().map(StepResult::to_wire).collect::<Vec<_>>(),
               "diagnostics": self.diagnostics.iter().map(StepResult::to_wire).collect::<Vec<_>>(),
               "chain": self.chain.to_wire(), "depth": self.depth})
    }
}

pub fn certify_ladder_with(
    props: &Value,
    pinned: &Pinned,
    policy: &BTreeSet<String>,
    hooks: &Hooks,
) -> Out<LadderResult> {
    let cert = Cert {
        pinned,
        hooks,
        policy,
    };
    let n = list(field(props, "steps")?)?.len();
    let steps = (0..n)
        .map(|k| cert.certify_step(props, k, "carrier"))
        .collect::<Out<Vec<_>>>()?;
    let diagnostics = (0..n)
        .map(|k| cert.certify_step(props, k, "harness"))
        .collect::<Out<Vec<_>>>()?;
    let chain = cert.chain(props)?;
    let depth = steps
        .iter()
        .take_while(|r| r.licensed() && chain.passed)
        .count();
    Ok(LadderResult {
        steps,
        diagnostics,
        chain,
        depth,
    })
}

pub fn certify_ladder(
    props: &Value,
    pinned: &Pinned,
    policy: &BTreeSet<String>,
) -> Out<LadderResult> {
    certify_ladder_with(props, pinned, policy, &Hooks::default())
}

/// One step of one variant, certified alone.
pub fn certify_step(
    props: &Value,
    index: usize,
    pinned: &Pinned,
    policy: &BTreeSet<String>,
    variant: &str,
) -> Out<StepResult> {
    let variant = if variant == "harness" {
        "harness"
    } else {
        "carrier"
    };
    Cert {
        pinned,
        hooks: &Hooks::default(),
        policy,
    }
    .certify_step(props, index, variant)
}

pub fn chain(props: &Value, pinned: &Pinned) -> Out<Condition> {
    Cert {
        pinned,
        hooks: &Hooks::default(),
        policy: &BTreeSet::new(),
    }
    .chain(props)
}

pub fn census_agrees(pinned: &Pinned, evidence: &Value) -> Out<bool> {
    Cert {
        pinned,
        hooks: &Hooks::default(),
        policy: &BTreeSet::new(),
    }
    .census_agrees(evidence)
}

/// The per-condition outcomes, in the shape the frozen expectations use.
pub fn verdicts(result: &LadderResult) -> Value {
    let one = |r: &StepResult| -> Value {
        Value::Object(
            r.conditions
                .iter()
                .map(|c| {
                    (
                        c.name.clone(),
                        json!(if c.passed { "PASS" } else { c.code.as_str() }),
                    )
                })
                .collect(),
        )
    };
    json!({
        "chain": if result.chain.passed { "PASS" } else { result.chain.code.as_str() },
        "depth": result.depth,
        "diagnostic": result.diagnostics.iter().map(|r| (r.step.clone(), one(r))).collect::<Map<_, _>>(),
        "steps": result.steps.iter().map(|r| (r.step.clone(), one(r))).collect::<Map<_, _>>(),
    })
}

/// Every difference from the frozen expectations, named with the code.
pub fn drift(result: &LadderResult, expected: &Value) -> Out<Vec<String>> {
    let got = verdicts(result);
    let empty = json!({});
    let mut out = Vec::new();
    for part in ["steps", "diagnostic"] {
        let want = expected.get(part).unwrap_or(&empty);
        let have = &got[part];
        let (Some(want), Some(have)) = (want.as_object(), have.as_object()) else {
            return Err(crash("expectations are dicts"));
        };
        let names: BTreeSet<&String> = want.keys().chain(have.keys()).collect();
        for step in names {
            let w = want.get(step).unwrap_or(&empty);
            let h = have.get(step).unwrap_or(&empty);
            let (Some(wo), Some(ho)) = (w.as_object(), h.as_object()) else {
                return Err(crash("expectations are dicts"));
            };
            let conds: BTreeSet<&String> = wo.keys().chain(ho.keys()).collect();
            for name in conds {
                let (wv, hv) = (wo.get(name), ho.get(name));
                if !py_eq(wv, hv) {
                    let code = match hv {
                        Some(v) if !v.is_null() && v != "PASS" => py_str(v),
                        _ => condition_code(name)
                            .map(str::to_owned)
                            .unwrap_or_else(|| name.clone()),
                    };
                    out.push(format!("LIFT_VERDICT_DRIFT {part}:{step}:{name}: expected {}, computed {} ({code})",
                                     py_str_opt(wv), py_str_opt(hv)));
                }
            }
        }
    }
    if !py_eq(expected.get("chain"), got.get("chain")) {
        out.push(format!(
            "LIFT_VERDICT_DRIFT chain: expected {}, computed {} ({})",
            py_str_opt(expected.get("chain")),
            py_str(&got["chain"]),
            CHAIN.3
        ));
    }
    if !py_eq(expected.get("depth"), got.get("depth")) {
        out.push(format!(
            "LIFT_VERDICT_DRIFT depth: expected {}, computed {}",
            py_str_opt(expected.get("depth")),
            py_str(&got["depth"])
        ));
    }
    Ok(out)
}

/// The printed rows of `lift check`: each step's verdict, the chain and the depth.
pub fn report_lines(result: &LadderResult) -> Vec<String> {
    let mut lines = Vec::new();
    for (label, rows) in [
        ("carrier down map", &result.steps),
        ("harness restriction, diagnostic", &result.diagnostics),
    ] {
        for r in rows {
            let failing: Vec<&str> = r
                .conditions
                .iter()
                .filter(|c| !c.passed)
                .map(|c| c.name.as_str())
                .collect();
            let failing = if failing.is_empty() {
                "-".to_owned()
            } else {
                failing.join(",")
            };
            lines.push(format!(
                "{} ({label}): licensed={} conditions failing={failing}",
                r.step,
                py_bool(r.licensed())
            ));
        }
    }
    lines.push(format!(
        "chain: {} ({})",
        if result.chain.passed {
            "PASS"
        } else {
            result.chain.code.as_str()
        },
        result.chain.detail
    ));
    lines.push(format!("computed depth D = {}", result.depth));
    lines
}

pub fn refusal_text(fault: &Fault) -> String {
    match fault {
        Fault::Refused(Refusal { code, detail }) if detail.is_empty() => code.clone(),
        other => other.to_string(),
    }
}

#[cfg(test)]
mod tests;
