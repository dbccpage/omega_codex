//! Independent finite oracle for AdmissionReplay.
//!
//! It replays a walk exported by the Lean side: a state is
//! `{data, forms, instances, requirements}`, an event admits a datum, a form of
//! some arity, or an instance of a declared form on declared data. The oracle
//! recomputes each step, the two proposed costs and the separation report, and
//! compares them with the exported rows. It checks the rows it is given against
//! this replay; it does not check the Lean definitions themselves.

use crate::pyjson::J;
use std::collections::BTreeSet;

/// Why a check stopped.
#[derive(Debug, Clone, PartialEq)]
pub enum CheckError {
    /// A requirement of the oracle does not hold (the row is rejected).
    Rejected(String),
    /// The input does not have the expected shape (a missing key or a wrong type).
    Malformed(String),
}

impl std::fmt::Display for CheckError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            CheckError::Rejected(m) => write!(f, "{m}"),
            CheckError::Malformed(m) => write!(f, "malformed input: {m}"),
        }
    }
}

type Check<T> = Result<T, CheckError>;

pub fn require(condition: bool, message: &str) -> Check<()> {
    if condition { Ok(()) } else { Err(CheckError::Rejected(message.to_string())) }
}

fn key<'a>(v: &'a J, k: &str) -> Check<&'a J> {
    v.get(k).ok_or_else(|| CheckError::Malformed(format!("missing key '{k}'")))
}

fn int(v: &J) -> Check<i64> {
    v.as_i64().ok_or_else(|| CheckError::Malformed(format!("not an integer: {}", v.repr())))
}

fn arr(v: &J) -> Check<&Vec<J>> {
    v.as_arr().ok_or_else(|| CheckError::Malformed(format!("not a list: {}", v.repr())))
}

fn ints(v: &J) -> Check<Vec<i64>> {
    arr(v)?.iter().map(int).collect()
}

fn pair(a: i64, b: i64) -> J {
    J::Arr(vec![J::int(a), J::int(b)])
}

fn state(n: i64, forms: Vec<i64>, instances: Vec<J>, requirements: Vec<J>) -> J {
    J::obj(vec![
        ("data", J::int(n)),
        ("forms", J::Arr(forms.into_iter().map(J::int).collect())),
        ("instances", J::Arr(instances)),
        ("requirements", J::Arr(requirements)),
    ])
}

/// One event applied to a state: the next state, or `None` when it is refused.
pub fn step(st: &J, event: &J) -> Check<Option<J>> {
    let mut out = st.clone();
    match key(event, "kind")?.as_str() {
        Some("datum") => {
            let n = int(key(&out, "data")?)?;
            out.set("data", J::int(n + 1));
        }
        Some("form") => {
            let arity = int(key(event, "arity")?)?;
            if arity < 1 {
                return Ok(None);
            }
            match out.get_mut("forms") {
                Some(J::Arr(forms)) => forms.push(J::int(arity)),
                _ => return Err(CheckError::Malformed("state has no forms list".into())),
            }
        }
        Some("instance") => {
            let f = int(key(event, "form")?)?;
            let args = key(event, "args")?;
            let forms = ints(key(&out, "forms")?)?;
            let data = int(key(&out, "data")?)?;
            if !(0 <= f && (f as usize) < forms.len()) {
                return Ok(None);
            }
            let values = ints(args)?;
            if values.len() as i64 != forms[f as usize] || values.iter().any(|x| !(0 <= *x && *x < data)) {
                return Ok(None);
            }
            let instance = J::Arr(vec![J::int(f), args.clone()]);
            match out.get_mut("instances") {
                Some(J::Arr(list)) => {
                    if !list.contains(&instance) {
                        list.push(instance);
                    }
                }
                _ => return Err(CheckError::Malformed("state has no instances list".into())),
            }
        }
        _ => return Err(CheckError::Rejected("Unknown event".into())),
    }
    Ok(Some(out))
}

/// The pairs of data told apart by some one-or-more-hole context of a declared form.
///
/// Contexts are enumerated here, with `-1` marking a hole; two data are separated
/// when the sets of contexts that accept them differ.
pub fn separated(st: &J) -> Check<Vec<[i64; 2]>> {
    let data = int(key(st, "data")?)?;
    let forms = ints(key(st, "forms")?)?;
    let mut instances: BTreeSet<(i64, Vec<i64>)> = BTreeSet::new();
    for inst in arr(key(st, "instances")?)? {
        let parts = arr(inst)?;
        if parts.len() != 2 {
            return Err(CheckError::Malformed(format!("instance is not a pair: {}", inst.repr())));
        }
        instances.insert((int(&parts[0])?, ints(&parts[1])?));
    }
    let mut profiles: Vec<BTreeSet<(i64, Vec<i64>)>> = vec![BTreeSet::new(); data.max(0) as usize];
    for (f, arity) in forms.iter().enumerate() {
        let arity = (*arity).max(0) as usize;
        // Every context in {-1, 0, .., data-1}^arity, as an odometer.
        let mut context = vec![-1i64; arity];
        loop {
            if context.contains(&-1) {
                for (datum, profile) in profiles.iter_mut().enumerate() {
                    let args: Vec<i64> =
                        context.iter().map(|x| if *x == -1 { datum as i64 } else { *x }).collect();
                    if instances.contains(&(f as i64, args)) {
                        profile.insert((f as i64, context.clone()));
                    }
                }
            }
            let mut advanced = false;
            for pos in (0..arity).rev() {
                if context[pos] + 1 < data {
                    context[pos] += 1;
                    for later in context.iter_mut().skip(pos + 1) {
                        *later = -1;
                    }
                    advanced = true;
                    break;
                }
            }
            if !advanced {
                break;
            }
        }
    }
    let mut out = Vec::new();
    for x in 0..data.max(0) {
        for y in (x + 1)..data {
            if profiles[x as usize] != profiles[y as usize] {
                out.push([x, y]);
            }
        }
    }
    Ok(out)
}

fn pairs_json(pairs: &[[i64; 2]]) -> J {
    J::Arr(pairs.iter().map(|p| pair(p[0], p[1])).collect())
}

/// Replay one exported row and compare every exported field with the replay.
pub fn verify_case(row: &J) -> Check<()> {
    let mut current: Option<J> = Some(key(row, "initial")?.clone());
    let mut attempts = Vec::new();
    let events = arr(key(row, "events")?)?;
    for event in events {
        let before = current.clone().expect("loop stops at a refusal");
        let result = step(&before, event)?;
        attempts.push(J::obj(vec![
            ("event", event.clone()),
            ("before", before),
            ("result", result.clone().unwrap_or(J::Null)),
            ("accepted", J::Bool(result.is_some())),
        ]));
        current = result;
        if current.is_none() {
            break;
        }
    }
    require(*key(row, "attempts")? == J::Arr(attempts), "attempt trace mismatch")?;
    let current_json = current.clone().unwrap_or(J::Null);
    for field in ["result", "wdp_replay", "rooted_replay"] {
        require(*key(row, field)? == current_json, &format!("{field} mismatch"))?;
    }
    require(*key(row, "proposed_item_cost")? == J::int(events.len() as i64), "item cost mismatch")?;
    let mut arity_cost = 0;
    for e in events {
        if let Some(a) = e.get("arity") {
            arity_cost += int(a)?;
        }
    }
    require(*key(row, "proposed_arity_cost")? == J::int(arity_cost), "arity cost mismatch")?;
    let expected = match &current {
        None => J::Null,
        Some(st) => pairs_json(&separated(st)?),
    };
    require(*key(row, "separated")? == expected, "separation report mismatch")
}

fn contains_pair(list: &J, p: &J) -> Check<bool> {
    Ok(arr(list)?.contains(p))
}

/// Check a whole exported walk: the declared bounded population (5 starts times
/// 73 event words of length at most two = 365 rows), 13 named fixtures and the two
/// reading prefixes. Returns the counts.
pub fn verify_walk(walk: &J) -> Check<J> {
    let bounded = arr(key(walk, "bounded")?)?;
    let fixture_rows = arr(key(walk, "fixtures")?)?;
    require(bounded.len() == 365, "bounded population size")?;
    require(fixture_rows.len() == 13, "fixture population size")?;
    // Guard the declared population, not merely the answers in producer rows.
    let datum = || J::obj(vec![("kind", J::str("datum"))]);
    let form = |a: i64| J::obj(vec![("kind", J::str("form")), ("arity", J::int(a))]);
    let instance = |f: i64, args: Vec<i64>| {
        J::obj(vec![
            ("kind", J::str("instance")),
            ("form", J::int(f)),
            ("args", J::Arr(args.into_iter().map(J::int).collect())),
        ])
    };
    let alphabet = vec![
        datum(),
        form(0),
        form(1),
        form(2),
        instance(0, vec![]),
        instance(0, vec![0]),
        instance(0, vec![2]),
        instance(1, vec![0]),
    ];
    let unary = || vec![J::Arr(vec![J::int(0), J::Arr(vec![J::int(0)])])];
    let starts = vec![
        state(0, vec![], vec![], vec![]),
        state(2, vec![], vec![], vec![pair(0, 1)]),
        state(3, vec![], vec![], vec![pair(1, 2)]),
        state(2, vec![1], unary(), vec![pair(0, 1)]),
        state(3, vec![1], unary(), vec![pair(0, 1)]),
    ];
    let mut words: Vec<Vec<J>> = vec![vec![]];
    words.extend(alphabet.iter().map(|e| vec![e.clone()]));
    for a in &alphabet {
        for b in &alphabet {
            words.push(vec![a.clone(), b.clone()]);
        }
    }
    let mut population_ok = bounded.len() == starts.len() * words.len();
    let mut rows = bounded.iter();
    for s in &starts {
        for es in &words {
            if let Some(r) = rows.next() {
                population_ok &= key(r, "initial")? == s && *key(r, "events")? == J::Arr(es.clone());
            }
        }
    }
    require(population_ok, "bounded population coverage")?;
    for row in bounded.iter().chain(fixture_rows) {
        verify_case(row)?;
    }
    let prefixes = arr(key(walk, "prefixes")?)?;
    let mut readings = Vec::new();
    for p in prefixes {
        readings.push(key(p, "reading")?.clone());
    }
    require(readings == vec![J::str("L"), J::str("F")], "reading coverage")?;
    for (p, (count, pr)) in prefixes.iter().zip([(2i64, pair(0, 1)), (3, pair(1, 2))]) {
        require(*key(p, "literal_supply")? == J::str("<>"), "root token changed")?;
        require(*key(p, "after_supply")? == starts[0], "supply admitted data")?;
        let trace = key(p, "data_trace")?;
        require(*key(trace, "initial")? == starts[0], "nonempty root")?;
        require(
            *key(trace, "events")? == J::Arr((0..count).map(|_| datum()).collect()),
            "datum prefix changed",
        )?;
        verify_case(trace)?;
        require(*key(trace, "result")? == state(count, vec![], vec![], vec![]), "datum initialization")?;
        require(*key(p, "supplied_requirement")? == pr, "requirement changed")?;
        require(
            *key(p, "requirement_is_Item4_event")? == J::Bool(false),
            "requirement smuggled into Item4",
        )?;
        require(
            *key(p, "after_requirement")? == state(count, vec![], vec![], vec![pr.clone()]),
            "demand initialization",
        )?;
    }
    let mut names: Vec<&J> = Vec::new();
    for r in fixture_rows {
        let name = key(r, "name")?;
        if !names.contains(&name) {
            names.push(name);
        }
    }
    require(names.len() == 13, "duplicate fixture names")?;
    let fixture = |name: &str| -> Check<&J> {
        fixture_rows
            .iter()
            .rev()
            .find(|r| r.get("name").and_then(|n| n.as_str()) == Some(name))
            .ok_or_else(|| CheckError::Malformed(format!("no fixture named '{name}'")))
    };
    for (name, pr) in [("L-left", pair(0, 1)), ("L-right", pair(0, 1)), ("F-left", pair(1, 2)), ("F-right", pair(1, 2))]
    {
        let row = fixture(name)?;
        require(contains_pair(key(row, "separated")?, &pr)?, "unary response did not separate")?;
        require(
            *key(row, "proposed_item_cost")? == J::int(2) && *key(row, "proposed_arity_cost")? == J::int(1),
            "unary price",
        )?;
    }
    for name in ["reversed", "zero-arity", "wrong-arity", "outside-carrier", "undeclared-form"] {
        require(key(fixture(name)?, "result")?.is_null(), &format!("expected refusal: {name}"))?;
    }
    require(
        key(fixture("duplicate")?, "result")? == key(fixture("L-left")?, "result")?,
        "duplicate endpoint",
    )?;
    require(*key(fixture("duplicate")?, "proposed_item_cost")? == J::int(3), "duplicate occurrence lost")?;
    let idle = fixture("accepted-idle")?;
    require(key(idle, "result")? == key(idle, "initial")?, "idle accepted")?;
    let recollapse = fixture("recollapse")?;
    require(!contains_pair(key(recollapse, "separated")?, &pair(0, 2))?, "recollapse control lost")?;
    require(separated(key(recollapse, "initial")?)? == vec![[0, 1], [0, 2]], "control initial")?;
    require(
        *key(fixture("fresh-preserves")?, "separated")? == pairs_json(&[[0, 1], [0, 2], [1, 2]]),
        "fresh preservation",
    )?;
    let refused = bounded.iter().filter(|r| r.get("result").is_some_and(|x| x.is_null())).count() as i64;
    Ok(J::obj(vec![
        ("bounded_cases", J::int(365)),
        ("fixtures", J::int(13)),
        ("reading_prefixes", J::int(2)),
        ("accepted_bounded", J::int(bounded.len() as i64 - refused)),
        ("refused_bounded", J::int(refused)),
    ]))
}

/// Five one-edit mutants of the fixtures, each of which `verify_case` must
/// reject. Returns, per mutant, the reason it was rejected; a mutant that
/// passes is an error.
pub fn mutation_controls(walk: &J) -> Check<J> {
    let fixture_rows = arr(key(walk, "fixtures")?)?;
    let row = |name: &str| -> Check<J> {
        fixture_rows
            .iter()
            .rev()
            .find(|r| r.get("name").and_then(|n| n.as_str()) == Some(name))
            .cloned()
            .ok_or_else(|| CheckError::Malformed(format!("no fixture named '{name}'")))
    };
    let malformed = |what: &str| CheckError::Malformed(what.to_string());
    let mut mutants: Vec<(&str, J)> = Vec::new();

    let mut r = row("L-left")?;
    match r.get_mut("events") {
        Some(J::Arr(events)) => events.reverse(),
        _ => return Err(malformed("L-left has no events list")),
    }
    mutants.push(("event-order", r));

    let mut r = row("L-left")?;
    match r.get_mut("events") {
        Some(J::Arr(events)) if events.len() > 1 => events[1].set("args", J::Arr(vec![J::int(2)])),
        _ => return Err(malformed("L-left has fewer than two events")),
    }
    mutants.push(("argument", r));

    let mut r = row("outside-carrier")?;
    let initial = key(&r, "initial")?.clone();
    r.set("result", initial);
    mutants.push(("refusal-as-idle", r));

    let mut r = row("fresh-preserves")?;
    r.set("separated", J::Arr(vec![pair(0, 1)]));
    mutants.push(("retained-report", r));

    let mut r = row("duplicate")?;
    r.set("proposed_item_cost", J::int(2));
    mutants.push(("occurrence-cost", r));

    let mut results = Vec::new();
    for (name, mutant) in &mutants {
        match verify_case(mutant) {
            Err(CheckError::Rejected(reason)) => {
                results.push((*name, J::obj(vec![("rejected", J::Bool(true)), ("reason", J::Str(reason))])));
            }
            Err(other) => return Err(other),
            Ok(()) => return Err(CheckError::Rejected(format!("Surviving mutation: {name}"))),
        }
    }
    Ok(J::obj(results))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pyjson::parse;

    fn row_for(initial: J, events: Vec<J>) -> J {
        // An honest row: every exported field is produced by the replay itself, so
        // this only exercises the mutation side (a changed field must be noticed).
        let mut current = Some(initial.clone());
        let mut attempts = Vec::new();
        for e in &events {
            let before = current.clone().unwrap();
            let result = step(&before, e).unwrap();
            attempts.push(J::obj(vec![
                ("event", e.clone()),
                ("before", before),
                ("result", result.clone().unwrap_or(J::Null)),
                ("accepted", J::Bool(result.is_some())),
            ]));
            current = result;
            if current.is_none() {
                break;
            }
        }
        let result = current.clone().unwrap_or(J::Null);
        let sep = current.as_ref().map(|s| pairs_json(&separated(s).unwrap())).unwrap_or(J::Null);
        let arity: i64 = events.iter().filter_map(|e| e.get("arity").and_then(|a| a.as_i64())).sum();
        J::obj(vec![
            ("initial", initial),
            ("events", J::Arr(events.clone())),
            ("attempts", J::Arr(attempts)),
            ("result", result.clone()),
            ("wdp_replay", result.clone()),
            ("rooted_replay", result),
            ("proposed_item_cost", J::int(events.len() as i64)),
            ("proposed_arity_cost", J::int(arity)),
            ("separated", sep),
        ])
    }

    #[test]
    fn step_admits_and_refuses() {
        let s0 = state(2, vec![], vec![], vec![]);
        let s1 = step(&s0, &parse(r#"{"kind":"form","arity":1}"#).unwrap()).unwrap().unwrap();
        assert_eq!(s1, state(2, vec![1], vec![], vec![]));
        assert_eq!(step(&s0, &parse(r#"{"kind":"form","arity":0}"#).unwrap()).unwrap(), None);
        let inst = parse(r#"{"kind":"instance","form":0,"args":[1]}"#).unwrap();
        assert_eq!(step(&s0, &inst).unwrap(), None, "undeclared form");
        let s2 = step(&s1, &inst).unwrap().unwrap();
        assert_eq!(step(&s2, &inst).unwrap().unwrap(), s2, "a repeated instance is kept once");
        assert_eq!(step(&s1, &parse(r#"{"kind":"instance","form":0,"args":[2]}"#).unwrap()).unwrap(), None);
        assert_eq!(step(&s1, &parse(r#"{"kind":"instance","form":0,"args":[]}"#).unwrap()).unwrap(), None);
        assert!(matches!(step(&s0, &parse(r#"{"kind":"other"}"#).unwrap()), Err(CheckError::Rejected(_))));
    }

    #[test]
    fn separation_by_unary_and_binary_contexts() {
        let unary = parse(r#"{"data":3,"forms":[1],"instances":[[0,[0]]],"requirements":[]}"#).unwrap();
        assert_eq!(separated(&unary).unwrap(), vec![[0, 1], [0, 2]]);
        // R(0,1) only: the context (hole, 1) accepts 0, (0, hole) accepts 1, nothing accepts 2.
        let binary = parse(r#"{"data":3,"forms":[2],"instances":[[0,[0,1]]],"requirements":[]}"#).unwrap();
        assert_eq!(separated(&binary).unwrap(), vec![[0, 1], [0, 2], [1, 2]]);
        // R(0,0) is seen by the two-hole context as well.
        let diagonal = parse(r#"{"data":2,"forms":[2],"instances":[[0,[0,0]]],"requirements":[]}"#).unwrap();
        assert_eq!(separated(&diagonal).unwrap(), vec![[0, 1]]);
        let empty = parse(r#"{"data":2,"forms":[1,2],"instances":[],"requirements":[]}"#).unwrap();
        assert_eq!(separated(&empty).unwrap(), Vec::<[i64; 2]>::new());
    }

    #[test]
    fn changed_rows_are_rejected() {
        let events = vec![
            parse(r#"{"kind":"form","arity":1}"#).unwrap(),
            parse(r#"{"kind":"instance","form":0,"args":[0]}"#).unwrap(),
        ];
        let row = row_for(state(2, vec![], vec![], vec![pair(0, 1)]), events);
        verify_case(&row).unwrap();
        assert_eq!(*row.get("separated").unwrap(), pairs_json(&[[0, 1]]));
        for (field, value, reason) in [
            ("proposed_item_cost", J::int(1), "item cost mismatch"),
            ("proposed_arity_cost", J::int(0), "arity cost mismatch"),
            ("separated", J::Arr(vec![]), "separation report mismatch"),
            ("result", J::Null, "result mismatch"),
            ("rooted_replay", J::Null, "rooted_replay mismatch"),
            ("attempts", J::Arr(vec![]), "attempt trace mismatch"),
        ] {
            let mut bad = row.clone();
            bad.set(field, value);
            assert_eq!(verify_case(&bad), Err(CheckError::Rejected(reason.into())));
        }
        let mut refused = row.clone();
        if let Some(J::Arr(events)) = refused.get_mut("events") {
            events.reverse();
        }
        assert_eq!(verify_case(&refused), Err(CheckError::Rejected("attempt trace mismatch".into())));
        let mut short = row.clone();
        if let J::Obj(m) = &mut short {
            m.retain(|(k, _)| k != "separated");
        }
        assert!(matches!(verify_case(&short), Err(CheckError::Malformed(_))));
    }

    #[test]
    fn a_walk_of_the_wrong_size_is_rejected() {
        let walk = parse(r#"{"bounded":[],"fixtures":[],"prefixes":[]}"#).unwrap();
        assert_eq!(verify_walk(&walk), Err(CheckError::Rejected("bounded population size".into())));
    }
}
