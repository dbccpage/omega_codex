//! Host elimination rule over a finite hypothesis space.
//!
//! Each hypothesis predicts an outcome for every check and has a contract verdict.
//! Observations eliminate hypotheses whose prediction disagrees. The host accepts
//! only if every surviving hypothesis passes, rejects only if every one fails, defers
//! on a mix, and reports a model mismatch if none survives.
//!
//! DAG nodes and claim IDs: LGGR-C32, LGGR-C33, LGGR-C34.
//! The cost selector below is an executable policy over supplied finite data;
//! it makes no optimal-policy or empirical-performance claim.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Decision {
    Accept,
    Reject,
    Defer,
    ModelMismatch,
}

pub struct Space {
    /// predicted[h][c]: outcome of check c under hypothesis h.
    pub predicted: Vec<Vec<u8>>,
    /// verdict[h]: does the system meet its contract under hypothesis h.
    pub verdict: Vec<bool>,
}

impl Space {
    /// Port of the finite selection rule from learn/recipes/check_selector.py.
    /// Choose an affordable check separating the first opposite-verdict pair,
    /// maximizing worst-case eliminated pairs per cost. Ties use cost then name.
    /// Scores use exact rationals. Invalid/ragged/non-Boolean inputs are rejected.
    pub fn select_check(&self, obs: &[(usize, u8)], checks: &[(&str, u64)], remaining: u64)
        -> Result<Option<usize>, &'static str>
    {
        if self.predicted.len() != self.verdict.len()
            || self.predicted.iter().any(|r| r.len() != checks.len() || r.iter().any(|v| *v > 1))
            || checks.iter().any(|(_, cost)| *cost == 0)
            || obs.iter().any(|(c, v)| *c >= checks.len() || *v > 1)
        { return Err("invalid finite selection table"); }
        let names: std::collections::BTreeSet<_> = checks.iter().map(|(name, _)| *name).collect();
        if names.len() != checks.len() { return Err("duplicate check name"); }
        let observed: std::collections::BTreeSet<_> = obs.iter().map(|(c, _)| *c).collect();
        if observed.len() != obs.len() { return Err("duplicate observation"); }
        let alive = self.alive(obs);
        let Some(&first) = alive.first() else { return Ok(None); };
        let Some(&opposite) = alive.iter().find(|h| self.verdict[**h] != self.verdict[first]) else { return Ok(None); };
        let before = self.verdict_pairs(&alive);
        let mut best: Option<(num_rational::BigRational, u64, &str, usize)> = None;
        for (c, &(name, cost)) in checks.iter().enumerate() {
            if observed.contains(&c) || cost > remaining || self.predicted[first][c] == self.predicted[opposite][c] { continue; }
            let worst = (0..=1).map(|v| {
                let group: Vec<_> = alive.iter().copied().filter(|h| self.predicted[*h][c] == v).collect();
                self.verdict_pairs(&group)
            }).max().unwrap();
            let score = num_rational::BigRational::new((before - worst).into(), cost.into());
            let key = (-score, cost, name, c);
            if best.as_ref().map_or(true, |b| &key < b) { best = Some(key); }
        }
        Ok(best.map(|(_, _, _, c)| c))
    }

    pub fn alive(&self, obs: &[(usize, u8)]) -> Vec<usize> {
        (0..self.verdict.len()).filter(|h| obs.iter().all(|(c, r)| self.predicted[*h][*c] == *r)).collect()
    }

    pub fn host_rule(&self, obs: &[(usize, u8)]) -> Decision {
        let alive = self.alive(obs);
        if alive.is_empty() {
            return Decision::ModelMismatch;
        }
        let pass = alive.iter().filter(|h| self.verdict[**h]).count();
        if pass == alive.len() {
            Decision::Accept
        } else if pass == 0 {
            Decision::Reject
        } else {
            Decision::Defer
        }
    }

    /// Accept/reject pairs still alive: the LGGR selector's quantity to drive to zero.
    pub fn verdict_pairs(&self, alive: &[usize]) -> usize {
        let p = alive.iter().filter(|h| self.verdict[**h]).count();
        p * (alive.len() - p)
    }
}
