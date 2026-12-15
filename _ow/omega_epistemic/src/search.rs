//! Search over reasoning histories: retention versus elimination.
//!
//! Recovered principle (omega_engines everett.rs / multipath_iterator):
//! alternatives are not collapsed to the most plausible one; a structured
//! collection of worlds is retained. Here the candidate pool models the
//! retained reasoning paths (the leaves of the implicit reasoning tree).
//! Each candidate carries a two-bit *protected signature* (its answers to
//! the protected probes) and a utility. Evaluating a candidate costs one
//! unit of budget.
//!
//! Strategies compared under matched evaluation budgets:
//!
//! * `beam` — evaluate the highest-utility candidates (classical beam).
//! * `retention` — scan in utility order but SKIP candidates whose protected
//!   signature is already covered by an evaluated candidate (renormalization
//!   consistent pruning: candidates with identical protected answers give
//!   identical answers to every protected query, so evaluating one of them
//!   suffices; the skip is recorded as a prune receipt). A candidate whose
//!   signature class is unique is therefore always evaluated when reached.
//! * `spectral` — principal-eigenvector ranking of the utility-similarity
//!   graph (classical spectral ranking baseline).
//!
//! The diversity ranking uses trace distance between signature-densities
//! (orthogonal signatures are maximally distinct): a classical use of the
//! density representation. No quantum speedup is claimed anywhere.

use crate::rng::Rng;

#[derive(Clone, Debug)]
pub struct CandidatePath {
    pub id: usize,
    pub utility: f64,
    /// Protected signature: the candidate's answers to the two protected probes.
    pub sig: (bool, bool),
    pub is_target: bool,
}

#[derive(Clone, Debug)]
pub struct SearchReport {
    pub strategy: &'static str,
    pub found_target: bool,
    pub evaluations: usize,
    pub pruned: Vec<(usize, String)>,
}

/// Generate a candidate pool. In the stressed family the target (the unique
/// counterexample signature) has low utility; in the random family its
/// utility is drawn like everyone else's.
pub fn gen_pool(seed: u64, n: usize, stressed: bool) -> Vec<CandidatePath> {
    let mut rng = Rng::new(seed);
    let target = (rng.next_below(n as u64)) as usize;
    let mut pool = Vec::with_capacity(n);
    for id in 0..n {
        let is_target = id == target;
        let sig = if is_target {
            (true, false)
        } else {
            match rng.next_below(3) {
                0 => (false, false),
                1 => (false, true),
                _ => (true, true),
            }
        };
        let utility = if is_target && stressed {
            0.1
        } else {
            0.2 + 0.8 * rng.next_f64()
        };
        pool.push(CandidatePath { id, utility, sig, is_target });
    }
    pool
}

/// Classical beam: evaluate the top-utility candidates within the budget.
pub fn beam_search(pool: &[CandidatePath], budget: usize) -> SearchReport {
    let mut sorted: Vec<&CandidatePath> = pool.iter().collect();
    sorted.sort_by(|a, b| b.utility.partial_cmp(&a.utility).unwrap());
    let mut found = false;
    let mut evals = 0usize;
    let mut pruned = Vec::new();
    for c in &sorted {
        if evals >= budget {
            break;
        }
        evals += 1;
        if c.is_target {
            found = true;
        }
    }
    for c in sorted.iter().skip(budget.min(sorted.len())) {
        pruned.push((c.id, format!("beam budget: utility {:.3} below cut", c.utility)));
    }
    SearchReport { strategy: "beam", found_target: found, evaluations: evals, pruned }
}

/// Retention search: scan in utility order; evaluate the first candidate of
/// each signature class; skip (and receipt) the dominated rest.
pub fn retention_search(pool: &[CandidatePath], budget: usize) -> SearchReport {
    let mut sorted: Vec<&CandidatePath> = pool.iter().collect();
    sorted.sort_by(|a, b| b.utility.partial_cmp(&a.utility).unwrap());
    let mut covered: std::collections::HashSet<(bool, bool)> = std::collections::HashSet::new();
    let mut found = false;
    let mut evals = 0usize;
    let mut pruned = Vec::new();
    let mut representative: std::collections::HashMap<(bool, bool), usize> =
        std::collections::HashMap::new();
    for c in sorted {
        if covered.contains(&c.sig) {
            let rep = representative[&c.sig];
            pruned.push((
                c.id,
                format!(
                    "dominated: same protected signature {:?} as candidate {} (utility {:.3} >= {:.3}); identical protected answers, evaluation skipped",
                    c.sig, rep, pool[rep].utility, c.utility
                ),
            ));
            continue;
        }
        if evals >= budget {
            continue; // budget exhausted: candidate remains unevaluated (recorded below)
        }
        evals += 1;
        covered.insert(c.sig);
        representative.insert(c.sig, c.id);
        if c.is_target {
            found = true;
        }
    }
    SearchReport { strategy: "retention", found_target: found, evaluations: evals, pruned }
}

/// Spectral ranking: principal eigenvector of the similarity graph
/// W_ij = (1 + |u_i - u_j|)^-1 * (2 if sig_i != sig_j else 1), power iteration.
pub fn spectral_search(pool: &[CandidatePath], budget: usize) -> SearchReport {
    let n = pool.len();
    let mut w = vec![vec![0.0f64; n]; n];
    for i in 0..n {
        for j in 0..n {
            if i == j {
                continue;
            }
            let util_gap = (pool[i].utility - pool[j].utility).abs();
            let sig_factor = if pool[i].sig == pool[j].sig { 1.0 } else { 2.0 };
            w[i][j] = sig_factor / (1.0 + util_gap);
        }
    }
    let mut v = vec![1.0 / n as f64; n];
    for _ in 0..60 {
        let mut next = vec![0.0f64; n];
        for i in 0..n {
            for j in 0..n {
                next[i] += w[i][j] * v[j];
            }
        }
        let norm: f64 = next.iter().map(|x| x * x).sum::<f64>().sqrt();
        if norm == 0.0 {
            break;
        }
        for x in next.iter_mut() {
            *x /= norm;
        }
        v = next;
    }
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&a, &b| v[b].partial_cmp(&v[a]).unwrap());
    let mut found = false;
    let mut evals = 0usize;
    for &id in &order {
        if evals >= budget {
            break;
        }
        evals += 1;
        if pool[id].is_target {
            found = true;
        }
    }
    SearchReport { strategy: "spectral", found_target: found, evaluations: evals, pruned: Vec::new() }
}

/// Diversity ranking over candidates using trace distance between
/// signature-densities: score = utility + lambda * min-distinctness.
/// Signatures are 4-dim basis states; trace distance is 1 iff the
/// signatures differ (orthogonal supports), 0 iff equal.
pub fn diversity_rank(pool: &[CandidatePath], evaluated: &[usize], lambda: f64) -> Vec<(usize, f64)> {
    let idx = |s: (bool, bool)| (s.0 as usize) * 2 + s.1 as usize;
    let mut out = Vec::new();
    for c in pool {
        let ic = idx(c.sig);
        let min_d = evaluated
            .iter()
            .map(|&e| if idx(pool[e].sig) == ic { 0.0 } else { 1.0 })
            .fold(f64::INFINITY, f64::min);
        let distinct = if min_d == f64::INFINITY { 1.0 } else { min_d };
        out.push((c.id, c.utility + lambda * distinct));
    }
    out
}

/// Run the benchmark over many seeded instances.
/// Returns (stressed: beam, retention, spectral; random: beam, retention, spectral).
pub fn benchmark_families(seeds: u64, instances: u64, n: usize, budget: usize) -> ((u64, u64, u64), (u64, u64, u64)) {
    let mut s = (0u64, 0u64, 0u64);
    let mut r = (0u64, 0u64, 0u64);
    for i in 0..instances {
        let seed = seeds.wrapping_add(i.wrapping_mul(7919));
        let stressed = gen_pool(seed, n, true);
        let random = gen_pool(seed ^ 0x5DEECE66, n, false);
        if beam_search(&stressed, budget).found_target {
            s.0 += 1;
        }
        if retention_search(&stressed, budget).found_target {
            s.1 += 1;
        }
        if spectral_search(&stressed, budget).found_target {
            s.2 += 1;
        }
        if beam_search(&random, budget).found_target {
            r.0 += 1;
        }
        if retention_search(&random, budget).found_target {
            r.1 += 1;
        }
        if spectral_search(&random, budget).found_target {
            r.2 += 1;
        }
    }
    (s, r)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retention_finds_unique_counterexample_beam_misses() {
        let pool = gen_pool(7, 64, true);
        let ret = retention_search(&pool, 8);
        assert!(ret.found_target, "retention must find the unique-signature target");
        let beam = beam_search(&pool, 8);
        assert!(!beam.found_target, "beam must miss the low-utility target");
        // every prune in retention cites a protected-signature domination
        for (_, reason) in &ret.pruned {
            assert!(reason.contains("same protected signature"));
        }
        // retention spent at most one evaluation per signature class (<= 4)
        assert!(ret.evaluations <= 4, "one per class, got {}", ret.evaluations);
    }

    #[test]
    fn budget_is_respected() {
        let pool = gen_pool(11, 64, true);
        let rep = retention_search(&pool, 2);
        assert!(rep.evaluations <= 2);
        let rep2 = beam_search(&pool, 2);
        assert!(rep2.evaluations <= 2);
    }

    #[test]
    fn determinism() {
        let a = gen_pool(3, 32, true);
        let b = gen_pool(3, 32, true);
        assert_eq!(
            a.iter().map(|c| (c.utility, c.sig, c.is_target)).collect::<Vec<_>>(),
            b.iter().map(|c| (c.utility, c.sig, c.is_target)).collect::<Vec<_>>()
        );
    }

    #[test]
    fn diversity_rank_prefers_uncovered_signatures() {
        let pool = gen_pool(5, 16, false);
        // evaluate candidate 0 first
        let scores = diversity_rank(&pool, &[0], 0.5);
        let s0 = scores.iter().find(|(id, _)| *id == 0).unwrap().1;
        let s0_sig = pool[0].sig;
        for (id, score) in &scores {
            if *id == 0 {
                assert!((score - pool[0].utility).abs() < 1e-9);
                continue;
            }
            if pool[*id].sig == s0_sig {
                assert!((score - pool[*id].utility).abs() < 1e-9, "same signature: no bonus");
            } else {
                assert!((score - pool[*id].utility - 0.5).abs() < 1e-9, "distinct signature: bonus");
            }
        }
        let _ = s0;
    }
}
