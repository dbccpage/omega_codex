//! Institutional vs actor perception divergence on a finite actors/institutions DAG.
//!
//! Std-only and exact (integers). Statements mirror `lean4/Divergence.lean`;
//! assumptions A1..A8 are listed in `documentation/programme/perception_divergence.md`.
//! AuthorityEffect: None.
//!
//! Provenance: the decoder-or-collision certificate follows the pattern of
//! `dbccpage/local_green_global_red_lggr` `code/rust/src/descent.rs` (report map,
//! query map, collision on a shared fiber). No code was copied; that module is
//! serde_json-based, this one is std-only.

pub mod bhw;
pub mod challenger;
pub mod kuran;

use std::collections::BTreeMap;

/// Signal / report level, `0..k`.
pub type Level = u8;

/// Evidence-pooling rule (A1).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Pool {
    Max,
    Min,
    /// Lower median.
    Median,
}

impl Pool {
    pub fn apply(self, xs: &[Level]) -> Level {
        assert!(!xs.is_empty(), "pool over empty input");
        let mut v = xs.to_vec();
        v.sort_unstable();
        match self {
            Pool::Max => v[v.len() - 1],
            Pool::Min => v[0],
            Pool::Median => v[(v.len() - 1) / 2],
        }
    }
}

/// Normalization-of-deviance threshold after a flight history (A6):
/// each flight with observed level `o` and no failure sets `theta := max(theta, o + 1)`.
/// Returns the full trace, `trace[0] = theta0`.
pub fn normalize(theta0: Level, history: &[Level]) -> Vec<Level> {
    let mut t = vec![theta0];
    for &o in history {
        let last = *t.last().unwrap();
        t.push(last.max(o.saturating_add(1)));
    }
    t
}

/// Reclassification (A5): a level inside the experience base is reported as 0.
pub fn reclass(theta: Level, s: Level) -> Level {
    if s < theta { 0 } else { s }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Kind {
    /// Holds a private signal; a source node.
    Actor { signal: Level },
    /// Pools incoming reports, then reclassifies with `theta`.
    /// `theta` is declared; `theta0` and `history` are the record that must justify it.
    Institution { pool: Pool, theta: Level, theta0: Level, history: Vec<Level> },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Node {
    pub id: String,
    pub kind: Kind,
}

/// Reporting channel: `map[s]` is what the receiver hears when the sender reports `s` (A5).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Edge {
    pub from: usize,
    pub to: usize,
    pub map: Vec<Level>,
}

impl Edge {
    pub fn identity(from: usize, to: usize, k: Level) -> Self {
        Edge { from, to, map: (0..k).collect() }
    }
}

#[derive(Debug, Clone)]
pub struct Dag {
    /// Number of signal levels K.
    pub k: Level,
    /// Belief exponent per level (A3): failure probability `10^(-belief[s])`.
    pub belief: Vec<i64>,
    /// How the analyst pools raw actor evidence for the reference belief (A1).
    pub evidence_pool: Pool,
    pub nodes: Vec<Node>,
    pub edges: Vec<Edge>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Local {
    Green,
    Red(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Residual {
    pub node: String,
    pub report: Level,
    pub pooled: Level,
    pub institutional_exp: i64,
    pub pooled_exp: i64,
    /// `institutional_exp - pooled_exp`; positive = institution believes it is safer
    /// than its own actors' pooled evidence says, in orders of magnitude.
    pub residual: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Descent {
    /// Report level -> pooled exponent; the residual is repairable from reports alone.
    Decoder(BTreeMap<Level, i64>),
    /// Two upstream signal assignments with equal report and different pooled belief.
    Collision { left: Vec<Level>, right: Vec<Level>, report: Level, exps: (i64, i64) },
}

/// Upper bound on brute-force enumeration (`k^actors`).
pub const ENUM_LIMIT: u64 = 1 << 22;

impl Dag {
    /// Structural validity: ranges, acyclicity, actors are sources, institutions have input.
    pub fn validate(&self) -> Result<Vec<usize>, String> {
        let n = self.nodes.len();
        if self.belief.len() != self.k as usize {
            return Err("belief table length must equal k".into());
        }
        let mut indeg = vec![0usize; n];
        for (i, e) in self.edges.iter().enumerate() {
            if e.from >= n || e.to >= n {
                return Err(format!("edge {i} endpoint out of range"));
            }
            if e.map.len() != self.k as usize || e.map.iter().any(|&x| x >= self.k) {
                return Err(format!("edge {i} channel is not a map on 0..k"));
            }
            indeg[e.to] += 1;
        }
        for (i, node) in self.nodes.iter().enumerate() {
            match &node.kind {
                Kind::Actor { signal } => {
                    if *signal >= self.k {
                        return Err(format!("actor {} signal out of range", node.id));
                    }
                    if indeg[i] != 0 {
                        return Err(format!("actor {} has incoming edges", node.id));
                    }
                }
                Kind::Institution { .. } => {
                    if indeg[i] == 0 {
                        return Err(format!("institution {} has no input", node.id));
                    }
                }
            }
        }
        // Kahn topological order.
        let mut order = Vec::with_capacity(n);
        let mut stack: Vec<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
        let mut d = indeg.clone();
        while let Some(u) = stack.pop() {
            order.push(u);
            for e in self.edges.iter().filter(|e| e.from == u) {
                d[e.to] -= 1;
                if d[e.to] == 0 {
                    stack.push(e.to);
                }
            }
        }
        if order.len() != n {
            return Err("graph has a cycle".into());
        }
        Ok(order)
    }

    fn actors(&self) -> Vec<usize> {
        (0..self.nodes.len()).filter(|&i| matches!(self.nodes[i].kind, Kind::Actor { .. })).collect()
    }

    fn signals(&self) -> Vec<Level> {
        self.nodes
            .iter()
            .map(|n| match n.kind {
                Kind::Actor { signal } => signal,
                _ => 0,
            })
            .collect()
    }

    /// Report level at every node for a given signal vector (indexed by node).
    pub fn evaluate_with(&self, order: &[usize], signals: &[Level]) -> Vec<Level> {
        let mut out = vec![0; self.nodes.len()];
        for &u in order {
            out[u] = match &self.nodes[u].kind {
                Kind::Actor { .. } => signals[u],
                Kind::Institution { pool, theta, .. } => {
                    let incoming: Vec<Level> = self
                        .edges
                        .iter()
                        .filter(|e| e.to == u)
                        .map(|e| e.map[out[e.from] as usize])
                        .collect();
                    reclass(*theta, pool.apply(&incoming))
                }
            };
        }
        out
    }

    pub fn evaluate(&self) -> Result<Vec<Level>, String> {
        let order = self.validate()?;
        Ok(self.evaluate_with(&order, &self.signals()))
    }

    /// Actors with a directed path to `node`.
    pub fn upstream_actors(&self, node: usize) -> Vec<usize> {
        let mut seen = vec![false; self.nodes.len()];
        let mut stack = vec![node];
        while let Some(u) = stack.pop() {
            for e in self.edges.iter().filter(|e| e.to == u) {
                if !seen[e.from] {
                    seen[e.from] = true;
                    stack.push(e.from);
                }
            }
        }
        self.actors().into_iter().filter(|&a| seen[a]).collect()
    }

    fn pooled_at(&self, node: usize, signals: &[Level]) -> Level {
        let ups: Vec<Level> = self.upstream_actors(node).iter().map(|&a| signals[a]).collect();
        self.evidence_pool.apply(&ups)
    }

    /// Residual at every institution (A4).
    pub fn residuals(&self) -> Result<Vec<Residual>, String> {
        let order = self.validate()?;
        let sig = self.signals();
        let rep = self.evaluate_with(&order, &sig);
        Ok((0..self.nodes.len())
            .filter(|&i| matches!(self.nodes[i].kind, Kind::Institution { .. }))
            .map(|i| {
                let pooled = self.pooled_at(i, &sig);
                let ie = self.belief[rep[i] as usize];
                let pe = self.belief[pooled as usize];
                Residual {
                    node: self.nodes[i].id.clone(),
                    report: rep[i],
                    pooled,
                    institutional_exp: ie,
                    pooled_exp: pe,
                    residual: ie - pe,
                }
            })
            .collect())
    }

    /// Local checks per edge: channel is order-preserving and never inflates severity,
    /// and the receiver's declared theta is exactly what its record justifies.
    pub fn local_checks(&self) -> Result<Vec<(String, String, Local)>, String> {
        self.validate()?;
        Ok(self.edges
            .iter()
            .map(|e| {
                let mono = e.map.windows(2).all(|w| w[0] <= w[1]);
                let shading = e.map.iter().enumerate().all(|(s, &r)| r as usize <= s);
                let verdict = if !mono {
                    Local::Red("channel not order-preserving".into())
                } else if !shading {
                    Local::Red("channel inflates severity".into())
                } else {
                    match &self.nodes[e.to].kind {
                        Kind::Institution { theta, theta0, history, .. } => {
                            let j = *normalize(*theta0, history).last().unwrap();
                            if j == *theta {
                                Local::Green
                            } else {
                                Local::Red(format!("theta {theta} not justified by record ({j})"))
                            }
                        }
                        Kind::Actor { .. } => Local::Red("edge into actor".into()),
                    }
                };
                (self.nodes[e.from].id.clone(), self.nodes[e.to].id.clone(), verdict)
            })
            .collect())
    }

    /// Visit every assignment of upstream actor signals for `node` (`k^a` of them,
    /// bounded by `ENUM_LIMIT`), passing `(local signals, node report, pooled exponent)`.
    /// The visitor returns `false` to stop early.
    fn for_each_assignment<F>(&self, node: usize, mut visit: F) -> Result<(), String>
    where
        F: FnMut(&[Level], Level, i64) -> bool,
    {
        let order = self.validate()?;
        let ups = self.upstream_actors(node);
        let total = (self.k as u64).checked_pow(ups.len() as u32).unwrap_or(u64::MAX);
        if total > ENUM_LIMIT {
            return Err(format!("{total} assignments exceed ENUM_LIMIT"));
        }
        let mut sig = self.signals();
        let mut local = vec![0; ups.len()];
        for code in 0..total {
            let mut c = code;
            for (j, &a) in ups.iter().enumerate() {
                local[j] = (c % self.k as u64) as Level;
                sig[a] = local[j];
                c /= self.k as u64;
            }
            let rep = self.evaluate_with(&order, &sig)[node];
            // Upstream set is fixed for this node, so pool the local vector directly.
            let exp = self.belief[self.evidence_pool.apply(&local) as usize];
            if !visit(&local, rep, exp) {
                break;
            }
        }
        Ok(())
    }

    /// Decoder-or-collision at `node` over all upstream signal assignments.
    /// Collision => no rule reading only this node's report can zero the residual
    /// (Lean: `zero_residual_iff`).
    pub fn descent(&self, node: usize) -> Result<Descent, String> {
        let mut seen: BTreeMap<Level, (Vec<Level>, i64)> = BTreeMap::new();
        let mut hit = None;
        self.for_each_assignment(node, |local, rep, exp| match seen.get(&rep) {
            Some((left, e0)) if *e0 != exp => {
                hit = Some(Descent::Collision {
                    left: left.clone(),
                    right: local.to_vec(),
                    report: rep,
                    exps: (*e0, exp),
                });
                false
            }
            Some(_) => true,
            None => {
                seen.insert(rep, (local.to_vec(), exp));
                true
            }
        })?;
        Ok(hit.unwrap_or_else(|| Descent::Decoder(seen.into_iter().map(|(r, (_, e))| (r, e)).collect())))
    }

    /// Irreducible worst-case residual at `node`: `ceil(max fiber spread / 2)`
    /// (Lean: `collision_lower_bound`). The midpoint rule attains it.
    pub fn irreducible(&self, node: usize) -> Result<i64, String> {
        let mut range: BTreeMap<Level, (i64, i64)> = BTreeMap::new();
        self.for_each_assignment(node, |_, rep, exp| {
            let r = range.entry(rep).or_insert((exp, exp));
            r.0 = r.0.min(exp);
            r.1 = r.1.max(exp);
            true
        })?;
        let spread = range.values().map(|(lo, hi)| hi - lo).max().unwrap_or(0);
        Ok((spread + 1) / 2)
    }

    pub fn index(&self, id: &str) -> Option<usize> {
        self.nodes.iter().position(|n| n.id == id)
    }
}
