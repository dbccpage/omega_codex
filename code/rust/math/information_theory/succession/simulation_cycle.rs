//! DER-127 (L57-SIMULATION-CYCLE-COLLAPSE-COUNTER-ENCODING).
//!
//! Lean module mirrored on finite instances:
//! `fm/lean/Math/WitnessedDifference/SimulationCycleCollapse.lean` (`run_append`, `reach_trans`,
//! `mu_run`, `core_run_of_mu_le`, `cycle_core`, `swap_core`, `strict_reach_antisymm`,
//! `strict_no_return_run`, `run_trHist`, `trHist_append`, `lift_reach`, `lift_cycle_core`,
//! `acyclic_of_core_injective`, `counter_core_injective`, `counter_acyclic`, `toggle_cycle`,
//! `toggle_core_collapse`, `counter_encoding`, `toggle_counter_encoding`,
//! `acyclic_needs_core_injective`, `cycle_core_needs_keep`, `cycle_core_needs_mono`,
//! `rot_period_four`, `rot_cycle`, `rot_period_exact`, `rot_core_collapse`,
//! `replay_obs`, `obs_on_cycle`, `toggle_no_faithful_obs`, `toggle_obs_sim_regHost`,
//! `obs_const_needs_faithful`, `host_obs_const_on_cycle`).
//!
//! Legacy source: new, no legacy Rust source. The Lean module is a core-only reconstruction
//! of 19L57G1@217130a `research/native_bridge/lean/ResearchNativeBridge/{Path,Sim,Observe}.lean`
//! and `research/domain_adapters`; the local 19L57G1 checkout (45bb098) was not read.
//!
//! Layer: structural obstruction. A host whose measure never falls and whose core is kept
//! whenever the measure is kept gives every state on a cycle the same core; a simulation
//! into such a host cannot keep the states of a source cycle apart in the core. The register
//! host shows the encoding can still be injective outside the core. The universal statements
//! are checked on all one-letter hosts with three states and all simulations of the toggle
//! into them with translations of length at most 2. A mirror, not a proof.

/// A finite total machine: `f[state][event]`.
pub type Machine = Vec<Vec<usize>>;

/// `run f l s`.
pub fn run(f: &Machine, l: &[usize], s: usize) -> usize {
    l.iter().fold(s, |x, &e| f[x][e])
}

/// `Reach f`: reflexive-transitive reachability, as a matrix.
pub fn reach(f: &Machine) -> Vec<Vec<bool>> {
    let n = f.len();
    let mut r: Vec<Vec<bool>> = (0..n).map(|s| (0..n).map(|t| s == t || f[s].contains(&t)).collect()).collect();
    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                if r[i][k] && r[k][j] {
                    r[i][j] = true;
                }
            }
        }
    }
    r
}

/// The two laws of `MonotoneHost`: `mono` and `keep`.
pub fn is_monotone_host(f: &Machine, mu: &[u64], core: &[usize]) -> bool {
    (0..f.len()).all(|s| {
        f[s].iter().all(|&t| mu[s] <= mu[t] && (mu[t] != mu[s] || core[t] == core[s]))
    })
}

/// A `Sim g f`: an encoding and a translation of each source step into a target word.
#[derive(Clone, Debug)]
pub struct Sim {
    pub enc: Vec<usize>,
    /// `tr[s][e]`.
    pub tr: Vec<Vec<Vec<usize>>>,
}

impl Sim {
    /// The law `comm`: `run f (tr s e) (enc s) = enc (g s e)`.
    pub fn commutes(&self, g: &Machine, f: &Machine) -> bool {
        (0..g.len()).all(|s| (0..g[s].len()).all(|e| run(f, &self.tr[s][e], self.enc[s]) == self.enc[g[s][e]]))
    }

    /// `trHist m s l`.
    pub fn tr_hist(&self, g: &Machine, s: usize, l: &[usize]) -> Vec<usize> {
        let mut out = Vec::new();
        let mut at = s;
        for &e in l {
            out.extend(&self.tr[at][e]);
            at = g[at][e];
        }
        out
    }
}

/// `toggle`: the two-state flip with one event (`false = 0`, `true = 1`).
pub fn toggle() -> Machine {
    vec![vec![1], vec![0]]
}

/// `rot p () = (-p.2, p.1)`.
pub fn rot(p: (i64, i64)) -> (i64, i64) {
    (-p.1, p.0)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hosts() -> Vec<(Machine, Vec<u64>, Vec<usize>)> {
        let mut out = Vec::new();
        for fm in 0..27usize {
            let f: Machine = (0..3).map(|s| vec![fm / 3usize.pow(s) % 3]).collect();
            for mm in 0..27u64 {
                let mu = vec![mm % 3, mm / 3 % 3, mm / 9];
                for cm in 0..8usize {
                    let core: Vec<usize> = (0..3).map(|s| cm >> s & 1).collect();
                    if is_monotone_host(&f, &mu, &core) {
                        out.push((f.clone(), mu.clone(), core));
                    }
                }
            }
        }
        out
    }

    #[test]
    fn cycles_of_a_monotone_host_share_a_core() {
        let hs = hosts();
        assert!(hs.len() > 100);
        for (f, mu, core) in &hs {
            let r = reach(f);
            for s in 0..3 {
                for t in 0..3 {
                    if r[s][t] {
                        // mu_run
                        assert!(mu[s] <= mu[t]);
                        // core_run_of_mu_le
                        if mu[t] <= mu[s] {
                            assert_eq!(core[t], core[s]);
                        }
                        // cycle_core
                        if r[t][s] {
                            assert_eq!(core[t], core[s]);
                        }
                    }
                }
                // swap_core
                if f[f[s][0]][0] == s {
                    assert_eq!(core[f[s][0]], core[s]);
                }
            }
            // strict_reach_antisymm / strict_no_return_run cannot have a hypothesis on a
            // finite one-letter machine: some state must return, so mu is not strict.
            assert!(!(0..3).all(|s| mu[s] < mu[f[s][0]]));
        }
    }

    #[test]
    fn every_simulation_of_the_toggle_collapses_the_core() {
        let g = toggle();
        let words: [Vec<usize>; 3] = [vec![], vec![0], vec![0, 0]];
        let mut sims = 0;
        for (f, _mu, core) in hosts() {
            for em in 0..9usize {
                for tm in 0..9usize {
                    let m = Sim {
                        enc: vec![em % 3, em / 3],
                        tr: vec![vec![words[tm % 3].clone()], vec![words[tm / 3].clone()]],
                    };
                    if !m.commutes(&g, &f) {
                        continue;
                    }
                    sims += 1;
                    // toggle_core_collapse / lift_cycle_core
                    assert_eq!(core[m.enc[1]], core[m.enc[0]]);
                    // lift_reach: the two encodings reach each other in the host
                    let r = reach(&f);
                    assert!(r[m.enc[0]][m.enc[1]] && r[m.enc[1]][m.enc[0]]);
                    for l in [vec![], vec![0], vec![0, 0], vec![0, 0, 0]] {
                        for s in 0..2 {
                            // run_trHist
                            assert_eq!(run(&f, &m.tr_hist(&g, s, &l), m.enc[s]), m.enc[run(&g, &l, s)]);
                            // trHist_append
                            let (a, b) = l.split_at(l.len() / 2);
                            assert_eq!(
                                m.tr_hist(&g, s, &l),
                                [m.tr_hist(&g, s, a), m.tr_hist(&g, run(&g, a, s), b)].concat()
                            );
                        }
                    }
                }
            }
        }
        assert!(sims > 0);
    }

    #[test]
    fn toggle_fixtures_show_each_hypothesis_is_needed() {
        let g = toggle();
        // toggle_cycle
        let r = reach(&g);
        assert!(r[1][0] && r[0][1]);
        // cycle_core_needs_keep: mu constant, core = id; mono holds, keep fails, cores differ
        assert!(!is_monotone_host(&g, &[0, 0], &[0, 1]));
        let flat = [0u64, 0];
        assert!((0..2).all(|s| flat[s] <= flat[g[s][0]]));
        // cycle_core_needs_mono: mu = (0, 1), core = id; keep holds vacuously, mono fails
        let (mu, core) = ([0u64, 1], [0usize, 1]);
        assert!((0..2).all(|s| mu[g[s][0]] != mu[s] || core[g[s][0]] == core[s]));
        assert!(!(0..2).all(|s| mu[s] <= mu[g[s][0]]));
        // With a constant core the toggle is itself a monotone host.
        assert!(is_monotone_host(&g, &[0, 0], &[0, 0]));
    }

    #[test]
    fn register_host_encodes_injectively_outside_the_core() {
        // regStep (c, _) w = (c, w); mu = 0; core = first component. Restricted to
        // registers {0, 1}: states (c, w) as 2c + w, events w in {0, 1}.
        let f: Machine = (0..4).map(|s| vec![s / 2 * 2, s / 2 * 2 + 1]).collect();
        let core: Vec<usize> = (0..4).map(|s| s / 2).collect();
        assert!(is_monotone_host(&f, &[0; 4], &core));
        // regSim toggle code with code true = 1, code false = 0: enc s = (0, code s).
        let g = toggle();
        let m = Sim { enc: vec![0, 1], tr: vec![vec![vec![1]], vec![vec![0]]] };
        assert!(m.commutes(&g, &f));
        // toggle_counter_encoding / acyclic_needs_core_injective
        assert_ne!(m.enc[1], m.enc[0]);
        assert_eq!(core[m.enc[1]], core[m.enc[0]]);
        // obs_const_needs_faithful: the observation Prod.fst factors through the core and
        // is the same on both encodings, while the source observation differs.
        let nobs = |s: usize| s / 2;
        assert_eq!(nobs(m.enc[0]), nobs(m.enc[1]));
    }

    #[test]
    fn occurrence_host_counter_is_acyclic() {
        // occStep l e = l ++ [e]: mu = length is strict. counterSim n = replicate n 0.
        let step = |l: &Vec<u8>, e: u8| [l.clone(), vec![e]].concat();
        let mut l: Vec<u8> = Vec::new();
        for n in 0..20usize {
            assert_eq!(l, vec![0u8; n]);
            let next = step(&l, 0);
            // strict measure, so no non-empty run returns (strict_no_return_run)
            assert!(next.len() > l.len() && next != l);
            l = next;
        }
        // counter_core_injective: replicate a 0 = replicate b 0 forces a = b
        for a in 0..10usize {
            for b in 0..10usize {
                assert_eq!(vec![0u8; a] == vec![0u8; b], a == b);
            }
        }
    }

    #[test]
    fn rot_has_exact_period_four() {
        for p in [(1i64, 0i64), (2, -3), (0, 0), (-5, 7)] {
            assert_eq!(rot(rot(rot(rot(p)))), p);
        }
        let p = (1, 0);
        assert_ne!(rot(p), p);
        assert_ne!(rot(rot(p)), p);
        assert_ne!(rot(rot(rot(p))), p);
        // The orbit of (1, 0) is a 4-cycle; as a finite machine every simulation into a
        // monotone host gives its four states one core (rot_core_collapse).
        let g: Machine = vec![vec![1], vec![2], vec![3], vec![0]];
        let r = reach(&g);
        assert!((0..4).all(|s| (0..4).all(|t| r[s][t])));
        for (f, _mu, core) in hosts() {
            for em in 0..81usize {
                let enc: Vec<usize> = (0..4).map(|i| em / 3usize.pow(i) % 3).collect();
                let m = Sim { enc: enc.clone(), tr: (0..4).map(|_| vec![vec![0]]).collect() };
                if m.commutes(&g, &f) {
                    assert!((0..4).all(|s| core[enc[s]] == core[enc[0]]));
                }
            }
        }
    }
}
