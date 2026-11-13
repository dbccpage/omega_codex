//! Exact finite check: the adaptive witness-acquisition minimax V(K, T), its explicit
//! no-solution result, the fixed-suite cost, and the fiber criterion for policies.
//!
//! A fixture (JSON-shaped, [`J`]) lists models (at most 12), the actions each model
//! permits, and deterministic tests (at most 10), each with a positive integer cost and a
//! total outcome table. TASK "action": reach a residual family with a common permitted
//! action; TASK "identity": reach a residual family of one model. COMPARISON CLASS:
//! adaptive policy trees that never repeat a test along a path (adaptive), or test subsets
//! paid in full (fixed). COST MEASURE: worst case over the models of the summed prices of
//! the tests on the path (adaptive), or the summed prices of the subset (fixed). No prior.
//!
//! What is computed:
//!  1. The recurrence V(K, T) = 0 if K is terminal, else the minimum over informative t of
//!     c(t) + max over nonempty outcomes of V(K_{t,o}, T \ {t}); an empty minimum is
//!     NO_SOLUTION (`None`), never a large number. Ties broken by test name.
//!  2. A brute force over every non-repeating adaptive tree (uninformative tests included),
//!     compared with the recurrence on two censuses: A (3 models, action sets from subsets
//!     of {a, b}, two binary tests, three price pairs, both targets: 24576 instances) and
//!     B (4 models with singleton actions, three binary tests priced 1, 2, 3: 4096).
//!     The brute force and the recurrence share `compile` (validation), `split`, `terminal`
//!     and `common`; a fault in those would not show as a disagreement.
//!  3. The full-signature certificate: NO_SOLUTION exactly when some class of models with
//!     equal outcomes on every test is not terminal, on every census instance.
//!  4. The fixed-suite cost by exhaustive subsets, adaptive <= fixed on every census instance.
//!  5. The fiber criterion against brute-force policy enumeration on 585 cases.
//!  6. The two-model closed form on 144 cases.
//!  7. Two fixtures (three-way-v1; four models) with their values.
//!  8. A policy-tree replay that does not call the solver.
//!
//! Refusal controls: each tampered input must be refused with its code.
//!
//! Source of the definitions: CW at revision 15df75f8c153e30a7f5902447fef7e310ed10b2d
//! (written anew; nothing of it is read at run time).
//!
//! A pass shows the equalities above at the census bounds only. It does not show anything
//! for more models or tests than enumerated, any expected-cost or regret statement,
//! anything about unreliable or repeated tests, or optimality of a replayed tree (the
//! replay checks feasibility and cost). Omega counterpart: DAG node DER-117.

use crate::jobj;
use crate::pyjson::J;
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const SOURCE: &str = "CW@15df75f8c153e30a7f5902447fef7e310ed10b2d";
pub const NO_SOLUTION: &str = "NO_SOLUTION";
pub const MAX_MODELS: usize = 12;
pub const MAX_TESTS: usize = 10;

/// A cost, or `None` for NO_SOLUTION.
pub type Value = Option<i64>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal {
    pub code: String,
    pub detail: String,
}

impl Refusal {
    pub fn new(code: &str, detail: &str) -> Refusal {
        Refusal { code: code.to_string(), detail: detail.to_string() }
    }
}

fn require(cond: bool, code: &str, detail: &str) -> Result<(), Refusal> {
    if cond {
        Ok(())
    } else {
        Err(Refusal::new(code, detail))
    }
}

/// A policy tree: a leaf names its residual models and (for the action task) an action;
/// a node names a test and one subtree per outcome.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tree {
    Leaf { models: Vec<String>, action: Option<String> },
    Node { test: String, children: Vec<(String, Tree)> },
}

impl Tree {
    pub fn child_mut(&mut self, outcome: &str) -> Option<&mut Tree> {
        match self {
            Tree::Node { children, .. } => children.iter_mut().find(|(o, _)| o == outcome).map(|(_, t)| t),
            Tree::Leaf { .. } => None,
        }
    }
    pub fn root_test(&self) -> Option<&str> {
        match self {
            Tree::Node { test, .. } => Some(test),
            Tree::Leaf { .. } => None,
        }
    }
}

// ------------------------------------------------------------------ fixture validation
/// A validated fixture: models in listed order, tests sorted by name, outcomes by model index.
struct Fx {
    models: Vec<String>,
    actions: Vec<BTreeSet<String>>,
    tests: Vec<(String, i64, Vec<String>)>,
}

fn distinct_strings(items: &[J]) -> Option<Vec<String>> {
    let v: Vec<String> = items.iter().map(|x| x.as_str().map(str::to_string)).collect::<Option<_>>()?;
    let set: BTreeSet<&String> = v.iter().collect();
    (set.len() == v.len()).then_some(v)
}

fn keys_equal(obj: &[(String, J)], models: &[String]) -> bool {
    let a: BTreeSet<&str> = obj.iter().map(|(k, _)| k.as_str()).collect();
    let b: BTreeSet<&str> = models.iter().map(String::as_str).collect();
    a == b
}

fn compile(f: &J) -> Result<Fx, Refusal> {
    let models = f["models"].as_arr().and_then(distinct_strings).filter(|m| (1..=MAX_MODELS).contains(&m.len()));
    let models = models.ok_or_else(|| Refusal::new("R_MODELS", ""))?;
    let acts = f["actions"].as_obj().filter(|a| keys_equal(a, &models)).ok_or_else(|| Refusal::new("R_ACTION_TABLE", ""))?;
    let mut actions = Vec::new();
    for m in &models {
        let a = f["actions"][m.as_str()].as_arr().and_then(distinct_strings).ok_or_else(|| Refusal::new("R_ACTION_TABLE", ""))?;
        actions.push(a.into_iter().collect());
    }
    let _ = acts;
    let tests_obj = f["tests"].as_obj().ok_or_else(|| Refusal::new("R_OUTCOME_TABLE", ""))?;
    require(tests_obj.len() <= MAX_TESTS, "R_TOO_MANY_TESTS", "")?;
    let mut tests = Vec::new();
    for (name, t) in tests_obj {
        let cost = match &t["cost"] {
            J::Int(c) if *c > 0 && *c <= i64::MAX as i128 => *c as i64,
            other => return Err(Refusal::new("R_COST_NOT_POSITIVE", &format!("{name}: {other:?}"))),
        };
        let out = t["outcomes"].as_obj().filter(|o| keys_equal(o, &models));
        let out = out.ok_or_else(|| Refusal::new("R_OUTCOME_TABLE", name))?;
        let mut row = Vec::new();
        for m in &models {
            let v = out.iter().find(|(k, _)| k == m).and_then(|(_, v)| v.as_str());
            row.push(v.ok_or_else(|| Refusal::new("R_OUTCOME_TABLE", name))?.to_string());
        }
        tests.push((name.clone(), cost, row));
    }
    tests.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(Fx { models, actions, tests })
}

/// `validate(f)`: refuse a malformed fixture with its code.
pub fn validate(f: &J) -> Result<(), Refusal> {
    compile(f).map(|_| ())
}

fn common(fx: &Fx, k: &[usize]) -> BTreeSet<String> {
    let Some((first, rest)) = k.split_first() else { return BTreeSet::new() };
    let mut s = fx.actions[*first].clone();
    for m in rest {
        s = s.intersection(&fx.actions[*m]).cloned().collect();
    }
    s
}

fn terminal(fx: &Fx, k: &[usize], target: &str) -> bool {
    if target == "action" {
        !common(fx, k).is_empty()
    } else {
        k.len() == 1
    }
}

/// The residual partition of `k` by the outcome of test `t`, outcomes in sorted order.
fn split(fx: &Fx, k: &[usize], t: usize) -> Vec<(String, Vec<usize>)> {
    let mut parts: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for &m in k {
        parts.entry(fx.tests[t].2[m].clone()).or_default().push(m);
    }
    parts.into_iter().collect()
}

fn names(fx: &Fx, k: &[usize]) -> Vec<String> {
    k.iter().map(|&m| fx.models[m].clone()).collect()
}

// ------------------------------------------------------------------ 1. the recurrence
type Memo = HashMap<(Vec<usize>, Vec<usize>), (Value, Option<Tree>)>;

fn visit(fx: &Fx, target: &str, k: &[usize], remaining: &[usize], memo: &mut Memo) -> (Value, Option<Tree>) {
    let key = (k.to_vec(), remaining.to_vec());
    if let Some(hit) = memo.get(&key) {
        return hit.clone();
    }
    let result = if terminal(fx, k, target) {
        let action = if target == "action" { common(fx, k).into_iter().next() } else { None };
        (Some(0), Some(Tree::Leaf { models: names(fx, k), action }))
    } else {
        // `remaining` is in name order, so the first strictly cheaper candidate wins ties by name.
        let mut best: Option<(i64, Tree)> = None;
        for &t in remaining {
            let parts = split(fx, k, t);
            if parts.len() < 2 {
                continue;
            }
            let rest: Vec<usize> = remaining.iter().copied().filter(|&x| x != t).collect();
            let children: Vec<(String, (Value, Option<Tree>))> =
                parts.iter().map(|(o, sub)| (o.clone(), visit(fx, target, sub, &rest, memo))).collect();
            if children.iter().any(|(_, v)| v.0.is_none()) {
                continue;
            }
            let worst = children.iter().filter_map(|(_, v)| v.0).max().unwrap_or(0);
            let cost = fx.tests[t].1 + worst;
            if best.as_ref().map_or(true, |b| cost < b.0) {
                let children = children.into_iter().filter_map(|(o, v)| v.1.map(|tree| (o, tree))).collect();
                best = Some((cost, Tree::Node { test: fx.tests[t].0.clone(), children }));
            }
        }
        match best {
            Some((cost, tree)) => (Some(cost), Some(tree)),
            None => (None, None),
        }
    };
    memo.insert(key, result.clone());
    result
}

/// `(value, tree)`: the minimax value (or `None` for NO_SOLUTION) and a policy tree attaining it.
pub fn solve(f: &J, target: &str) -> Result<(Value, Option<Tree>), Refusal> {
    let fx = compile(f)?;
    require(target == "action" || target == "identity", "R_TARGET", "")?;
    let k: Vec<usize> = (0..fx.models.len()).collect();
    let all: Vec<usize> = (0..fx.tests.len()).collect();
    Ok(visit(&fx, target, &k, &all, &mut Memo::new()))
}

// ------------------------------------------------------------------ 2. brute-force trees
enum BTree {
    Stop,
    Node(usize, Vec<(String, BTree)>),
}

/// Every non-repeating adaptive tree on residual `k`.
fn all_trees(fx: &Fx, k: &[usize], remaining: &[usize]) -> Vec<BTree> {
    let mut out = vec![BTree::Stop];
    for &t in remaining {
        let parts = split(fx, k, t);
        let rest: Vec<usize> = remaining.iter().copied().filter(|&x| x != t).collect();
        // Cartesian product of the subtree choices, one per outcome.
        let mut combos: Vec<Vec<(String, BTree)>> = vec![Vec::new()];
        for (o, sub) in &parts {
            let mut next = Vec::new();
            for prefix in &combos {
                for choice in all_trees(fx, sub, &rest) {
                    let mut row: Vec<(String, BTree)> = prefix.iter().map(|(o, b)| (o.clone(), clone_btree(b))).collect();
                    row.push((o.clone(), choice));
                    next.push(row);
                }
            }
            combos = next;
        }
        out.extend(combos.into_iter().map(|c| BTree::Node(t, c)));
    }
    out
}

fn clone_btree(b: &BTree) -> BTree {
    match b {
        BTree::Stop => BTree::Stop,
        BTree::Node(t, c) => BTree::Node(*t, c.iter().map(|(o, s)| (o.clone(), clone_btree(s))).collect()),
    }
}

/// Worst cost of the tree on residual `k`, or `None` when some leaf is not terminal.
fn tree_eval(fx: &Fx, tree: &BTree, k: &[usize], target: &str) -> Option<i64> {
    match tree {
        BTree::Stop => terminal(fx, k, target).then_some(0),
        BTree::Node(t, children) => {
            let mut worst = 0;
            for (o, sub) in split(fx, k, *t) {
                let child = &children.iter().find(|(c, _)| *c == o)?.1;
                worst = worst.max(tree_eval(fx, child, &sub, target)?);
            }
            Some(fx.tests[*t].1 + worst)
        }
    }
}

/// `(minimum over all trees, number of trees enumerated)`.
pub fn brute_force(f: &J, target: &str) -> Result<(Value, u64), Refusal> {
    let fx = compile(f)?;
    let k: Vec<usize> = (0..fx.models.len()).collect();
    let all: Vec<usize> = (0..fx.tests.len()).collect();
    let mut best: Value = None;
    let mut count = 0u64;
    for tree in all_trees(&fx, &k, &all) {
        count += 1;
        if let Some(v) = tree_eval(&fx, &tree, &k, target) {
            if best.map_or(true, |b| v < b) {
                best = Some(v);
            }
        }
    }
    Ok((best, count))
}

// ------------------------------------------------------------------ 3, 4. certificate, fixed
fn signature_classes(fx: &Fx) -> Vec<Vec<usize>> {
    let mut groups: Vec<(Vec<&String>, Vec<usize>)> = Vec::new();
    for m in 0..fx.models.len() {
        let sig: Vec<&String> = fx.tests.iter().map(|t| &t.2[m]).collect();
        match groups.iter_mut().find(|(s, _)| *s == sig) {
            Some((_, g)) => g.push(m),
            None => groups.push((sig, vec![m])),
        }
    }
    groups.into_iter().map(|(_, g)| g).collect()
}

/// The first full-signature class that is not terminal, if any.
pub fn impossible_class(f: &J, target: &str) -> Result<Option<Vec<String>>, Refusal> {
    let fx = compile(f)?;
    Ok(signature_classes(&fx).into_iter().find(|k| !terminal(&fx, k, target)).map(|k| names(&fx, &k)))
}

/// Accept an impossibility certificate: a non-terminal set of models no test separates.
pub fn check_certificate(f: &J, cert: Option<&[String]>, target: &str) -> Result<bool, Refusal> {
    let fx = compile(f)?;
    let cert = cert.ok_or_else(|| Refusal::new("R_CERTIFICATE", "not a set of models"))?;
    let idx: Option<Vec<usize>> = cert.iter().map(|c| fx.models.iter().position(|m| m == c)).collect();
    let distinct = cert.iter().collect::<BTreeSet<_>>().len() == cert.len();
    let idx = idx.filter(|i| !i.is_empty() && distinct).ok_or_else(|| Refusal::new("R_CERTIFICATE", "not a set of models"))?;
    require(!terminal(&fx, &idx, target), "R_CERTIFICATE", "class is terminal")?;
    for (name, _, out) in &fx.tests {
        let seen: BTreeSet<&String> = idx.iter().map(|&m| &out[m]).collect();
        require(seen.len() == 1, "R_CERTIFICATE", &format!("separated by {name}"))?;
    }
    Ok(true)
}

/// The cheapest test subset whose joint outcome classes are all terminal.
pub fn fixed_cost(f: &J, target: &str) -> Result<Value, Refusal> {
    let fx = compile(f)?;
    let mut best: Value = None;
    for mask in 0u32..(1u32 << fx.tests.len()) {
        let sel: Vec<usize> = (0..fx.tests.len()).filter(|i| mask >> i & 1 == 1).collect();
        let mut groups: BTreeMap<Vec<&String>, Vec<usize>> = BTreeMap::new();
        for m in 0..fx.models.len() {
            groups.entry(sel.iter().map(|&t| &fx.tests[t].2[m]).collect()).or_default().push(m);
        }
        if groups.values().all(|g| terminal(&fx, g, target)) {
            let c: i64 = sel.iter().map(|&t| fx.tests[t].1).sum();
            if best.map_or(true, |b| c < b) {
                best = Some(c);
            }
        }
    }
    Ok(best)
}

fn combinations(n: usize, r: usize) -> Vec<Vec<usize>> {
    fn rec(start: usize, n: usize, r: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == r {
            out.push(cur.clone());
            return;
        }
        for i in start..n {
            cur.push(i);
            rec(i + 1, n, r, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    rec(0, n, r, &mut Vec::new(), &mut out);
    out
}

/// The minimal sets of models with no common action (conflict hyperedges), by size then order.
pub fn conflicts(f: &J) -> Result<Vec<Vec<String>>, Refusal> {
    let fx = compile(f)?;
    let mut edges: Vec<Vec<usize>> = Vec::new();
    for n in 1..=fx.models.len() {
        for k in combinations(fx.models.len(), n) {
            if common(&fx, &k).is_empty() && !edges.iter().any(|e| e.iter().all(|m| k.contains(m))) {
                edges.push(k);
            }
        }
    }
    Ok(edges.iter().map(|e| names(&fx, e)).collect())
}

// ------------------------------------------------------------------ 8. tree replay
fn walk(fx: &Fx, node: &Tree, k: &[usize], used: &[String], target: &str) -> Result<i64, Refusal> {
    match node {
        Tree::Leaf { models, action } => {
            require(*models == names(fx, k), "R_TREE_RESIDUAL", "")?;
            if target == "action" {
                require(action.as_ref().is_some_and(|a| common(fx, k).contains(a)), "R_TREE_LEAF", "")?;
            } else {
                require(k.len() == 1 && action.is_none(), "R_TREE_LEAF", "")?;
            }
            Ok(0)
        }
        Tree::Node { test, children } => {
            let t = fx.tests.iter().position(|x| &x.0 == test);
            let t = t.ok_or_else(|| Refusal::new("R_TREE_BRANCHES", "unknown test"))?;
            require(!used.contains(test), "R_TREE_REPEAT", "")?;
            let parts = split(fx, k, t);
            require(parts.len() > 1, "R_TREE_BRANCHES", "uninformative test")?;
            let have: BTreeSet<&String> = children.iter().map(|(o, _)| o).collect();
            let want: BTreeSet<&String> = parts.iter().map(|(o, _)| o).collect();
            require(have == want, "R_TREE_BRANCHES", "")?;
            let mut used2 = used.to_vec();
            used2.push(test.clone());
            let mut worst = 0;
            for (o, sub) in &parts {
                let child = &children.iter().find(|(c, _)| c == o).expect("branch present").1;
                worst = worst.max(walk(fx, child, sub, &used2, target)?);
            }
            Ok(fx.tests[t].1 + worst)
        }
    }
}

/// Feasibility and cost of a policy tree, without the solver.
pub fn replay(f: &J, tree: &Tree, reported_cost: i64, target: &str) -> Result<bool, Refusal> {
    let fx = compile(f)?;
    let k: Vec<usize> = (0..fx.models.len()).collect();
    let cost = walk(&fx, tree, &k, &[], target)?;
    require(reported_cost == cost, "R_TREE_COST", &format!("{reported_cost} != {cost}"))?;
    Ok(true)
}

// ------------------------------------------------------------------ fixtures
fn table(models: &[&str], values: &[&str]) -> J {
    J::Obj(models.iter().zip(values).map(|(m, v)| (m.to_string(), J::s(*v))).collect())
}

fn test_def(cost: i64, models: &[&str], values: &[&str]) -> J {
    jobj! { "cost" => cost, "outcomes" => table(models, values) }
}

pub fn institution() -> J {
    let ms = ["m1", "m2", "m3"];
    jobj! {
        "id" => "three-way-v1",
        "models" => ms.to_vec(),
        "actions" => jobj! { "m1" => vec!["a", "b"], "m2" => vec!["b", "c"], "m3" => vec!["a", "c"] },
        "tests" => jobj! {
            "t1" => test_def(1, &ms, &["0", "1", "1"]),
            "t2" => test_def(10, &ms, &["0", "0", "1"]),
        },
    }
}

pub fn four_models() -> J {
    let ms = ["00", "01", "10", "11"];
    jobj! {
        "models" => ms.to_vec(),
        "actions" => J::Obj(ms.iter().map(|m| (m.to_string(), J::from(vec![*m]))).collect()),
        "tests" => jobj! {
            "root" => test_def(1, &ms, &["0", "0", "1", "1"]),
            "left" => test_def(1, &ms, &["0", "1", "0", "0"]),
            "right" => test_def(1, &ms, &["0", "0", "0", "1"]),
        },
    }
}

fn constant_test() -> J {
    test_def(1, &["m1", "m2", "m3"], &["0", "0", "0"])
}

// ------------------------------------------------------------------ 5. fiber criterion
/// Action sets are bit masks over {0, 1}. True when every label fiber has a common action.
fn sufficient(labels: &[usize], actions: &[u8]) -> bool {
    (0..2).all(|d| {
        let fiber: Vec<u8> = labels.iter().zip(actions).filter(|(l, _)| **l == d).map(|(_, a)| *a).collect();
        fiber.is_empty() || fiber.iter().fold(0b11u8, |s, a| s & a) != 0
    })
}

/// `(cases, disagreements)` between the fiber criterion and brute-force policy enumeration.
pub fn policy_census() -> (u64, u64) {
    let (mut cases, mut disagreements) = (0u64, 0u64);
    for n in 0..4usize {
        for lcode in 0..(1usize << n) {
            let labels: Vec<usize> = (0..n).map(|p| lcode >> p & 1).collect();
            for scode in 0..(1usize << (2 * n)) {
                let actions: Vec<u8> = (0..n).map(|p| (scode >> (2 * p) & 3) as u8).collect();
                let exists = (0..4usize).any(|pol| {
                    (0..n).all(|p| {
                        let chosen = pol >> labels[p] & 1;
                        actions[p] >> chosen & 1 == 1
                    })
                });
                if sufficient(&labels, &actions) != exists {
                    disagreements += 1;
                }
                cases += 1;
            }
        }
    }
    (cases, disagreements)
}

// ------------------------------------------------------------------ 6. two-model form
/// `(cases, disagreements)` between the recurrence and the two-model closed form.
pub fn two_model_census() -> Result<(u64, u64), Refusal> {
    let act_choices: [&[&str]; 3] = [&["a"], &["b"], &["a", "b"]];
    let (mut cases, mut disagreements) = (0u64, 0u64);
    for a0 in act_choices {
        for a1 in act_choices {
            for code in 0..16usize {
                let v: Vec<&str> = (0..4).map(|i| if code >> (3 - i) & 1 == 1 { "1" } else { "0" }).collect();
                let ms = ["x", "y"];
                let f = jobj! {
                    "models" => ms.to_vec(),
                    "actions" => jobj! { "x" => a0.to_vec(), "y" => a1.to_vec() },
                    "tests" => jobj! { "u" => test_def(2, &ms, &v[..2]), "v" => test_def(5, &ms, &v[2..]) },
                };
                let mut sep = Vec::new();
                if v[0] != v[1] {
                    sep.push(2i64);
                }
                if v[2] != v[3] {
                    sep.push(5);
                }
                let expected: Value = if a0.iter().any(|a| a1.contains(a)) { Some(0) } else { sep.into_iter().min() };
                if solve(&f, "action")?.0 != expected {
                    disagreements += 1;
                }
                cases += 1;
            }
        }
    }
    Ok((cases, disagreements))
}

// ------------------------------------------------------------------ 2-4. the census
pub const PRICE_PAIRS: [(i64, i64); 3] = [(1, 1), (1, 10), (3, 2)];

#[derive(Default)]
struct Tally {
    instances: u64,
    brute_disagreements: u64,
    certificate_disagreements: u64,
    fixed_below_adaptive: u64,
    adaptive_strictly_cheaper: u64,
    no_solution: u64,
    trees_enumerated: u64,
}

impl Tally {
    fn one(&mut self, f: &J, target: &str) -> Result<(), Refusal> {
        self.instances += 1;
        let (v, tree) = solve(f, target)?;
        let (b, cnt) = brute_force(f, target)?;
        self.trees_enumerated += cnt;
        if v != b {
            self.brute_disagreements += 1;
        }
        if v.is_none() != impossible_class(f, target)?.is_some() {
            self.certificate_disagreements += 1;
        }
        let fx = fixed_cost(f, target)?;
        match (v, tree) {
            (Some(v), Some(tree)) => {
                replay(f, &tree, v, target)?;
                match fx {
                    None => self.fixed_below_adaptive += 1,
                    Some(fx) if fx < v => self.fixed_below_adaptive += 1,
                    Some(fx) if v < fx => self.adaptive_strictly_cheaper += 1,
                    Some(_) => {}
                }
            }
            _ => {
                self.no_solution += 1;
                if fx.is_some() {
                    self.fixed_below_adaptive += 1;
                }
            }
        }
        Ok(())
    }

    fn to_json(&self) -> J {
        jobj! {
            "instances" => self.instances,
            "brute_disagreements" => self.brute_disagreements,
            "certificate_disagreements" => self.certificate_disagreements,
            "fixed_below_adaptive" => self.fixed_below_adaptive,
            "adaptive_strictly_cheaper" => self.adaptive_strictly_cheaper,
            "no_solution" => self.no_solution,
            "trees_enumerated" => self.trees_enumerated,
        }
    }
}

fn column(code: usize, len: usize) -> Vec<&'static str> {
    (0..len).map(|i| if code >> (len - 1 - i) & 1 == 1 { "1" } else { "0" }).collect()
}

/// Census A: 3 models, action sets from the subsets of {a, b}, two binary tests, three
/// price pairs, both targets. `fixed_below_adaptive` also counts instances where exactly
/// one of the two costs is NO_SOLUTION.
pub fn census() -> Result<J, Refusal> {
    let ms = ["m1", "m2", "m3"];
    let action_sets: [&[&str]; 4] = [&[], &["a"], &["b"], &["a", "b"]];
    let mut tally = Tally::default();
    for acode in 0..64usize {
        let acts: Vec<J> = (0..3).map(|i| J::from(action_sets[acode >> (2 * (2 - i)) & 3].to_vec())).collect();
        let actions = J::Obj(ms.iter().zip(acts).map(|(m, a)| (m.to_string(), a)).collect());
        for c1 in 0..8usize {
            for c2 in 0..8usize {
                for (p1, p2) in PRICE_PAIRS {
                    let f = jobj! {
                        "models" => ms.to_vec(),
                        "actions" => actions.clone(),
                        "tests" => jobj! {
                            "t1" => test_def(p1, &ms, &column(c1, 3)),
                            "t2" => test_def(p2, &ms, &column(c2, 3)),
                        },
                    };
                    for target in ["action", "identity"] {
                        tally.one(&f, target)?;
                    }
                }
            }
        }
    }
    Ok(tally.to_json())
}

/// Census B: four models 00..11 with singleton actions, every ordered triple of binary
/// outcome columns for three tests priced 1, 2 and 3.
pub fn census_four() -> Result<J, Refusal> {
    let ms = ["00", "01", "10", "11"];
    let actions = J::Obj(ms.iter().map(|m| (m.to_string(), J::from(vec![*m]))).collect());
    let mut tally = Tally::default();
    for code in 0..4096usize {
        let tests = J::Obj(
            (0..3usize)
                .map(|i| (format!("t{i}"), test_def(i as i64 + 1, &ms, &column(code >> (4 * (2 - i)) & 15, 4))))
                .collect(),
        );
        let f = jobj! { "models" => ms.to_vec(), "actions" => actions.clone(), "tests" => tests };
        tally.one(&f, "action")?;
    }
    Ok(tally.to_json())
}

// ------------------------------------------------------------------ refusal controls
pub struct ControlRow {
    pub name: String,
    pub expected: Option<String>,
    pub raised: Option<String>,
}

fn with_tests(f: &J, edit: impl Fn(&mut Vec<(String, J)>)) -> J {
    let mut out = f.clone();
    if let J::Obj(items) = &mut out {
        for (k, v) in items.iter_mut() {
            if k == "tests" {
                if let J::Obj(tests) = v {
                    edit(tests);
                }
            }
        }
    }
    out
}

/// One row per control: the name, the code it must be refused with (or none for the one
/// control that must be accepted), and the code actually raised.
pub fn refusal_controls() -> Result<Vec<ControlRow>, Refusal> {
    let mut rows = Vec::new();
    let mut attempt = |name: &str, code: Option<&str>, result: Result<(), Refusal>| {
        rows.push(ControlRow {
            name: name.to_string(),
            expected: code.map(str::to_string),
            raised: result.err().map(|r| r.code),
        });
    };
    let strs = |v: &[&str]| -> Vec<String> { v.iter().map(|s| s.to_string()).collect() };

    let base = institution();
    // A zero, a negative, a boolean and a non-integer cost; only a positive integer is a price.
    let bad_costs = [("0", J::Int(0)), ("-1", J::Int(-1)), ("True", J::Bool(true)), ("1.5", J::Num("1.5".into()))];
    for (shown, bad) in bad_costs {
        let f = with_tests(&base, |tests| tests[0].1.set("cost", bad.clone()));
        attempt(&format!("cost_{shown}"), Some("R_COST_NOT_POSITIVE"), solve(&f, "action").map(|_| ()));
    }
    let f = with_tests(&base, |tests| {
        let kept: Vec<(String, J)> = tests[1].1["outcomes"].as_obj().unwrap_or(&[]).iter().filter(|(m, _)| m != "m3").cloned().collect();
        tests[1].1.set("outcomes", J::Obj(kept));
    });
    attempt("partial_outcome_table", Some("R_OUTCOME_TABLE"), solve(&f, "action").map(|_| ()));
    let mut f = base.clone();
    f.set("models", J::arr((0..13).map(|i| format!("m{i}"))));
    attempt("thirteen_models", Some("R_MODELS"), solve(&f, "action").map(|_| ()));
    let f = with_tests(&base, |tests| {
        for i in 0..9 {
            tests.push((format!("x{i}"), constant_test()));
        }
    });
    attempt("eleven_tests", Some("R_TOO_MANY_TESTS"), solve(&f, "action").map(|_| ()));
    let mut f = base.clone();
    f.set("actions", jobj! { "m1" => vec!["a", "b"], "m3" => vec!["a", "c"] });
    attempt("action_table_missing_model", Some("R_ACTION_TABLE"), solve(&f, "action").map(|_| ()));

    let (v, tree) = solve(&base, "action")?;
    let (v, tree) = (v.ok_or_else(|| Refusal::new("R_CONTROL", "no action value"))?, tree.ok_or_else(|| Refusal::new("R_CONTROL", "no action tree"))?);
    let mut t = tree.clone();
    if let Some(Tree::Leaf { models, .. }) = t.child_mut("1") {
        *models = strs(&["m2"]);
    }
    attempt("tree_wrong_residual", Some("R_TREE_RESIDUAL"), replay(&base, &t, v, "action").map(|_| ()));
    let mut t = tree.clone();
    if let Tree::Node { children, .. } = &mut t {
        children.retain(|(o, _)| o != "0");
    }
    attempt("tree_dropped_branch", Some("R_TREE_BRANCHES"), replay(&base, &t, v, "action").map(|_| ()));
    let mut t = tree.clone();
    if let Some(Tree::Leaf { action, .. }) = t.child_mut("1") {
        *action = Some("b".to_string());
    }
    attempt("tree_leaf_action_not_common", Some("R_TREE_LEAF"), replay(&base, &t, v, "action").map(|_| ()));
    attempt("tree_understated_cost", Some("R_TREE_COST"), replay(&base, &tree, 0, "action").map(|_| ()));

    let (vi, ti) = solve(&base, "identity")?;
    let (vi, ti) = (vi.ok_or_else(|| Refusal::new("R_CONTROL", "no identity value"))?, ti.ok_or_else(|| Refusal::new("R_CONTROL", "no identity tree"))?);
    let mut t = ti.clone();
    if let Some(Tree::Node { test, children }) = t.child_mut("1") {
        let name = test.clone();
        if let Some(slot) = children.iter_mut().find(|(o, _)| o == "0") {
            let old = slot.1.clone();
            slot.1 = Tree::Node { test: name, children: vec![("0".to_string(), old)] };
        }
    }
    attempt("tree_repeated_test", Some("R_TREE_REPEAT"), replay(&base, &t, vi, "identity").map(|_| ()));
    let fc = with_tests(&base, |tests| tests.push(("constant".to_string(), constant_test())));
    let t = Tree::Node { test: "constant".to_string(), children: vec![("0".to_string(), ti.clone())] };
    attempt("tree_uninformative_test", Some("R_TREE_BRANCHES"), replay(&fc, &t, vi + 1, "identity").map(|_| ()));

    let mut f = base.clone();
    f.set("tests", jobj! { "constant" => constant_test() });
    let class = impossible_class(&f, "action")?;
    attempt("certificate_valid_control_accepted", None, check_certificate(&f, class.as_deref(), "action").map(|_| ()));
    attempt(
        "certificate_separated_members",
        Some("R_CERTIFICATE"),
        check_certificate(&base, Some(&strs(&["m1", "m2"])), "identity").map(|_| ()),
    );
    attempt(
        "certificate_terminal_class",
        Some("R_CERTIFICATE"),
        check_certificate(&f, Some(&strs(&["m1", "m2"])), "action").map(|_| ()),
    );
    Ok(rows)
}

pub fn expected() -> J {
    jobj! {
        "institution" => jobj! {
            "action" => 1, "identity" => 11, "fixed_action" => 1, "fixed_identity" => 11,
            "conflicts" => vec![vec!["m1", "m2", "m3"]], "action_root_test" => "t1",
        },
        "four_models" => jobj! { "adaptive" => 2, "fixed" => 3 },
        "policy_census" => jobj! { "cases" => 585, "disagreements" => 0 },
        "two_model" => jobj! { "cases" => 144, "disagreements" => 0 },
        "census" => jobj! {
            "instances" => 24576, "brute_disagreements" => 0, "certificate_disagreements" => 0,
            "fixed_below_adaptive" => 0, "adaptive_strictly_cheaper" => 0,
            "no_solution" => 15576, "trees_enumerated" => 196608,
        },
        "census_four" => jobj! {
            "instances" => 4096, "brute_disagreements" => 0, "certificate_disagreements" => 0,
            "fixed_below_adaptive" => 0, "adaptive_strictly_cheaper" => 576,
            "no_solution" => 2416, "trees_enumerated" => 488704,
        },
        "refusals_refused" => 16,
    }
}

fn value_json(v: Value) -> J {
    match v {
        Some(c) => J::Int(c as i128),
        None => J::s(NO_SOLUTION),
    }
}

pub fn compute() -> Result<J, Refusal> {
    let inst = institution();
    let (va, ta) = solve(&inst, "action")?;
    let (vi, _) = solve(&inst, "identity")?;
    let fm = four_models();
    let pc = policy_census();
    let tm = two_model_census()?;
    Ok(jobj! {
        "institution" => jobj! {
            "action" => value_json(va),
            "identity" => value_json(vi),
            "fixed_action" => value_json(fixed_cost(&inst, "action")?),
            "fixed_identity" => value_json(fixed_cost(&inst, "identity")?),
            "conflicts" => conflicts(&inst)?,
            "action_root_test" => ta.as_ref().and_then(Tree::root_test),
        },
        "four_models" => jobj! {
            "adaptive" => value_json(solve(&fm, "action")?.0),
            "fixed" => value_json(fixed_cost(&fm, "action")?),
        },
        "policy_census" => jobj! { "cases" => pc.0, "disagreements" => pc.1 },
        "two_model" => jobj! { "cases" => tm.0, "disagreements" => tm.1 },
        "census" => census()?,
        "census_four" => census_four()?,
    })
}

/// Compare `compute()` (or a supplied result) with `expected`, run the refusal controls,
/// and return the report. A refusal raised while computing is itself reported as a failure.
pub fn run_checks_with(expected: &J, computed: Option<&J>, compute_fn: impl FnOnce() -> Result<J, Refusal>) -> J {
    let fail = |code: String| {
        jobj! {
            "ok" => false,
            "mismatches" => vec![jobj! { "count" => "compute", "got" => code, "expected" => J::Null }],
            "label" => LABEL, "source" => SOURCE, "results" => J::Obj(vec![]),
        }
    };
    let mut got = match computed {
        Some(c) => c.clone(),
        None => match compute_fn() {
            Ok(c) => c,
            Err(r) => return fail(r.code),
        },
    };
    let rows = match refusal_controls() {
        Ok(rows) => rows,
        Err(r) => return fail(r.code),
    };
    let mut mism: Vec<J> = Vec::new();
    for key in ["institution", "four_models", "policy_census", "two_model", "census", "census_four"] {
        for (k, e) in expected[key].as_obj().unwrap_or(&[]) {
            let g = &got[key][k.as_str()];
            if g != e {
                mism.push(jobj! { "count" => format!("{key}.{k}"), "got" => g.clone(), "expected" => e.clone() });
            }
        }
    }
    let mut refused = 0i128;
    for row in &rows {
        if row.raised != row.expected {
            mism.push(jobj! {
                "count" => format!("refusal:{}", row.name),
                "got" => row.raised.clone(), "expected" => row.expected.clone(),
            });
        } else if row.expected.is_some() {
            refused += 1;
        }
    }
    if J::Int(refused) != expected["refusals_refused"] {
        mism.push(jobj! { "count" => "refusals_refused", "got" => refused, "expected" => expected["refusals_refused"].clone() });
    }
    let refusals: Vec<J> = rows
        .iter()
        .map(|r| jobj! { "name" => r.name.clone(), "expected" => r.expected.clone(), "raised" => r.raised.clone() })
        .collect();
    got.set("refusals", J::Arr(refusals));
    jobj! { "ok" => mism.is_empty(), "mismatches" => mism, "label" => LABEL, "source" => SOURCE, "results" => got }
}

pub fn run_checks() -> J {
    run_checks_with(&expected(), None, compute)
}

/// Print the report as one sorted-key JSON line, then PASS or FAIL; return the exit code.
pub fn main_with(out: &mut dyn std::io::Write) -> i32 {
    let r = run_checks();
    let ok = r["ok"] == J::Bool(true);
    let _ = writeln!(out, "{}", r.dumps(None, true));
    let _ = writeln!(out, "{}", if ok { "PASS" } else { "FAIL" });
    if ok {
        0
    } else {
        1
    }
}
