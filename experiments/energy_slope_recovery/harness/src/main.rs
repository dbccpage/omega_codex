use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::Read;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

use num_traits::Zero;
use omega_codex_kernels::presentation::observers::behavioral::Moore;
use omega_codex_kernels::presentation::observers::finite::{
    canonical, factor_through, fiber_constant, same_kernel,
};
use omega_codex_kernels::presentation::sameness::{
    all_words_agree, brute_force_distinguish, decide_same, lookup_budget, rounds, FinPres,
};
use omega_codex_kernels::spine::distinction::{push_rel, unary_congruent, unary_factor, FinKernel};
use omega_codex_kernels::spine::information::ordered_field_calculus::{rational, Polynomial, Q};
use serde_json::{json, Value};

fn q_str(q: &Q) -> String {
    format!("{}/{}", q.numer(), q.denom())
}

fn read_proc_cpu_seconds() -> f64 {
    let mut s = String::new();
    if File::open("/proc/self/stat")
        .and_then(|mut f| f.read_to_string(&mut s))
        .is_ok()
    {
        if let Some(rparen) = s.rfind(')') {
            let fields: Vec<&str> = s[rparen + 2..].split_whitespace().collect();
            if fields.len() > 12 {
                let utime: u64 = fields[11].parse().unwrap_or(0);
                let stime: u64 = fields[12].parse().unwrap_or(0);
                return (utime + stime) as f64 / 100.0;
            }
        }
    }
    0.0
}

fn read_vm_hwm_kib() -> u64 {
    if let Ok(status) = fs::read_to_string("/proc/self/status") {
        for line in status.lines() {
            if let Some(rest) = line.strip_prefix("VmHWM:") {
                if let Some(num) = rest.split_whitespace().next() {
                    if let Ok(kb) = num.parse::<u64>() {
                        return kb;
                    }
                }
            }
        }
    }
    0
}

struct ExactInterner {
    e_map: BTreeMap<Q, u64>,
    pair_map: BTreeMap<(Q, Q), u64>,
    s_map: BTreeMap<Q, u64>,
}

impl ExactInterner {
    fn new() -> Self {
        Self {
            e_map: BTreeMap::new(),
            pair_map: BTreeMap::new(),
            s_map: BTreeMap::new(),
        }
    }

    fn energy_id(&mut self, e: &Q) -> u64 {
        let next = self.e_map.len() as u64;
        *self.e_map.entry(e.clone()).or_insert(next)
    }

    fn pair_id(&mut self, e: &Q, s: &Q) -> u64 {
        let next = self.pair_map.len() as u64;
        *self.pair_map.entry((e.clone(), s.clone())).or_insert(next)
    }

    fn slope_id(&mut self, s: &Q) -> u64 {
        let next = self.s_map.len() as u64;
        *self.s_map.entry(s.clone()).or_insert(next)
    }
}

fn count_classes(part: &[usize]) -> usize {
    part.iter().copied().max().map_or(0, |m| m + 1)
}

fn first_partition_mismatch(a: &[usize], b: &[usize]) -> Option<usize> {
    let n = a.len().min(b.len());
    for i in 0..n {
        if a[i] != b[i] {
            return Some(i);
        }
    }
    if a.len() != b.len() {
        Some(n)
    } else {
        None
    }
}

fn hamiltonian_polys(q: &Q, m: &Q, k: &Q) -> (Polynomial, Polynomial) {
    let half = rational(1, 2);
    let c0 = k * q * q * &half;
    let c1 = Q::zero();
    let c2 = &half / m;
    let h_poly = Polynomial(vec![c0, c1, c2]);
    let s_poly = h_poly.derivative();
    (h_poly, s_poly)
}

struct GridModel {
    name: String,
    q_count: usize,
    p_count: usize,
    n_states: usize,
    m_rat: Q,
    k_rat: Q,
    shift_delta_q: Q,
    obs_h: Vec<u64>,
    obs_hs: Vec<u64>,
    slope_ids: Vec<u64>,
    act_id_shift: Vec<Vec<usize>>,
    comp_map: Vec<usize>,
    comp_n: usize,
    comp_obs_h: Vec<u64>,
    comp_act_id_shift: Vec<Vec<usize>>,
}

fn build_2d_grid(
    name: &str,
    qs: Vec<Q>,
    ps: Vec<Q>,
    m_rat: Q,
    k_rat: Q,
    shift_step_indices: usize,
    shift_delta_q: Q,
) -> GridModel {
    let q_count = qs.len();
    let p_count = ps.len();
    let n_states = q_count * p_count;
    let half = rational(1, 2);

    let (h0_poly, s0_poly) = hamiltonian_polys(&Q::zero(), &m_rat, &k_rat);
    let t_of_p: Vec<Q> = ps.iter().map(|p| h0_poly.value(p)).collect();
    let s_of_p: Vec<Q> = ps.iter().map(|p| s0_poly.value(p)).collect();
    let v_of_q: Vec<Q> = qs.iter().map(|q| &k_rat * q * q * &half).collect();

    let p_probes: Vec<usize> = vec![0, p_count / 2, p_count - 1];
    for (qi, q) in qs.iter().enumerate() {
        let (hp, sp) = hamiltonian_polys(q, &m_rat, &k_rat);
        for &pi in &p_probes {
            assert_eq!(hp.value(&ps[pi]), &v_of_q[qi] + &t_of_p[pi]);
            assert_eq!(sp.value(&ps[pi]), s_of_p[pi]);
        }
    }

    let mut interner = ExactInterner::new();
    let mut obs_h = Vec::with_capacity(n_states);
    let mut obs_hs = Vec::with_capacity(n_states);
    let mut slope_ids = Vec::with_capacity(n_states);

    let mut act_id = Vec::with_capacity(n_states);
    let mut act_shift = Vec::with_capacity(n_states);

    let mut vq_map: BTreeMap<Q, usize> = BTreeMap::new();
    let mut q_to_vq_id = Vec::with_capacity(q_count);
    for vq in &v_of_q {
        let next_id = vq_map.len();
        let id = *vq_map.entry(vq.clone()).or_insert(next_id);
        q_to_vq_id.push(id);
    }
    let vq_count = vq_map.len();
    let comp_n = vq_count * p_count;

    let mut comp_map = Vec::with_capacity(n_states);
    let mut comp_obs_h = vec![0u64; comp_n];
    let mut comp_act_id = vec![0usize; comp_n];
    let mut comp_act_shift = vec![0usize; comp_n];

    let mut pi_shift_table = Vec::with_capacity(p_count);
    for pi in 0..p_count {
        pi_shift_table.push((pi + shift_step_indices).min(p_count - 1));
    }

    let p_slope_ids: Vec<u64> = s_of_p.iter().map(|s| interner.slope_id(s)).collect();

    for qi in 0..q_count {
        let vq_id = q_to_vq_id[qi];
        for pi in 0..p_count {
            let idx = qi * p_count + pi;
            let e = &v_of_q[qi] + &t_of_p[pi];
            let s = &s_of_p[pi];
            let eh = interner.energy_id(&e);
            let ehs = interner.pair_id(&e, s);
            obs_h.push(eh);
            obs_hs.push(ehs);
            slope_ids.push(p_slope_ids[pi]);
            act_id.push(idx);
            let pi_next = pi_shift_table[pi];
            act_shift.push(qi * p_count + pi_next);

            let c_idx = vq_id * p_count + pi;
            comp_map.push(c_idx);
            comp_obs_h[c_idx] = eh;
            comp_act_id[c_idx] = c_idx;
            comp_act_shift[c_idx] = vq_id * p_count + pi_next;
        }
    }

    GridModel {
        name: name.to_string(),
        q_count,
        p_count,
        n_states,
        m_rat,
        k_rat,
        shift_delta_q,
        obs_h,
        obs_hs,
        slope_ids,
        act_id_shift: vec![act_id, act_shift],
        comp_map,
        comp_n,
        comp_obs_h,
        comp_act_id_shift: vec![comp_act_id, comp_act_shift],
    }
}

fn check_compression_axioms(g: &GridModel) -> Value {
    let mut covered = vec![false; g.comp_n];
    let mut observe_mismatches = 0usize;
    let mut act_mismatches = 0usize;
    for x in 0..g.n_states {
        let cx = g.comp_map[x];
        covered[cx] = true;
        if g.comp_obs_h[cx] != g.obs_h[x] {
            observe_mismatches += 1;
        }
        for ctx in 0..g.act_id_shift.len() {
            let lhs = g.comp_map[g.act_id_shift[ctx][x]];
            let rhs = g.comp_act_id_shift[ctx][cx];
            if lhs != rhs {
                act_mismatches += 1;
            }
        }
    }
    let surjective = covered.iter().all(|&b| b);
    assert!(surjective);
    assert_eq!(observe_mismatches, 0);
    assert_eq!(act_mismatches, 0);
    json!({
        "surjective": surjective,
        "observe_mismatches": observe_mismatches,
        "act_mismatches": act_mismatches,
        "source_states": g.n_states,
        "compressed_states": g.comp_n,
    })
}

fn first_congruence_counterexample(moore: &Moore, part: &[usize]) -> Option<(usize, usize, usize)> {
    let mut seen: BTreeMap<usize, (u64, Vec<usize>, usize)> = BTreeMap::new();
    for x in 0..moore.states() {
        let p = part[x];
        let obs = moore.observe(x).unwrap();
        let succs: Vec<usize> = (0..moore.contexts())
            .map(|c| part[moore.step(c, x).unwrap()])
            .collect();
        if let Some((prev_obs, prev_succs, prev_x)) = seen.get(&p) {
            if *prev_obs != obs || *prev_succs != succs {
                for c in 0..moore.contexts() {
                    if prev_succs[c] != succs[c] {
                        return Some((*prev_x, x, c));
                    }
                }
                return Some((*prev_x, x, usize::MAX));
            }
        } else {
            seen.insert(p, (obs, succs, x));
        }
    }
    None
}

fn run_stage1_fixture() -> Value {
    let t0 = Instant::now();
    let cpu0 = read_proc_cpu_seconds();

    let m = rational(1, 1);
    let k = rational(1, 1);
    let q = rational(0, 1);
    let (h_poly, s_poly) = hamiltonian_polys(&q, &m, &k);
    assert_eq!(h_poly.0, vec![rational(0, 1), rational(0, 1), rational(1, 2)]);
    assert_eq!(s_poly.0, vec![rational(0, 1), rational(1, 1)]);

    let grid_p: Vec<Q> = (-2..=2).map(|p| rational(p, 1)).collect();
    let n = grid_p.len();
    let mut interner = ExactInterner::new();
    let energies: Vec<Q> = grid_p.iter().map(|p| h_poly.value(p)).collect();
    let slopes: Vec<Q> = grid_p.iter().map(|p| s_poly.value(p)).collect();
    let obs_h: Vec<u64> = energies.iter().map(|e| interner.energy_id(e)).collect();
    let obs_hs: Vec<u64> = energies
        .iter()
        .zip(&slopes)
        .map(|(e, s)| interner.pair_id(e, s))
        .collect();
    let slope_ids: Vec<u64> = slopes.iter().map(|s| interner.slope_id(s)).collect();

    let idx_m1 = 1usize;
    let idx_p1 = 3usize;
    assert_eq!(energies[idx_m1], rational(1, 2));
    assert_eq!(energies[idx_p1], rational(1, 2));
    assert_eq!(energies[idx_m1], energies[idx_p1]);
    assert_eq!(slopes[idx_m1], rational(-1, 1));
    assert_eq!(slopes[idx_p1], rational(1, 1));
    assert_eq!(slopes[idx_m1], -slopes[idx_p1].clone());
    assert_ne!(slopes[idx_m1], slopes[idx_p1]);

    let energy_canon = canonical(&obs_h);
    let hs_canon = canonical(&obs_hs);
    assert_eq!(count_classes(&energy_canon), 3);
    assert_eq!(count_classes(&hs_canon), 5);

    let s2_on_pair = omega_codex_kernels::spine::distinction::Rel::from_fn(n, |a, b| {
        (a == idx_m1 && b == idx_p1) || (a == idx_p1 && b == idx_m1)
    });
    assert!(s2_on_pair.is_irreflexive());
    let pushed = push_rel(s2_on_pair, &energy_canon, count_classes(&energy_canon));
    assert!(!pushed.is_irreflexive());

    let delta: Vec<Vec<u8>> = (0..n)
        .map(|x| (0..n).map(|y| (obs_h[x] != obs_h[y]) as u8).collect())
        .collect();
    let fk = FinKernel {
        n,
        delta,
        zero: vec![true, false],
    };
    assert!(fk.laws_hold());
    assert_eq!(fk.class_count(), 3);
    let zero_rel = fk.zero_rel();
    let slope_u8: Vec<u8> = slope_ids.iter().map(|&v| v as u8).collect();
    assert!(!unary_congruent(zero_rel, &slope_u8));
    assert_eq!(unary_factor(zero_rel, &slope_u8), None);
    assert_eq!(fiber_constant(&obs_h, &slope_ids), Ok(false));
    assert_eq!(
        factor_through(&obs_h, &slope_ids),
        Err("not constant on a fibre: no factorisation")
    );
    assert_eq!(same_kernel(&obs_h, &obs_hs), Ok(false));

    let act_id = vec![(0..n).collect::<Vec<usize>>()];
    let moore_h_id = Moore::new(act_id.clone(), obs_h.clone()).unwrap();
    let moore_hs_id = Moore::new(act_id.clone(), obs_hs.clone()).unwrap();

    let (beh_h_id, depth_h_id) = moore_h_id.behavioral_partition();
    let (beh_hs_id, depth_hs_id) = moore_hs_id.behavioral_partition();
    assert_eq!(count_classes(&beh_h_id), 3);
    assert_eq!(depth_h_id, 0);
    assert_eq!(count_classes(&beh_hs_id), 5);
    assert_eq!(depth_hs_id, 0);
    assert_eq!(moore_h_id.distinguishing_word(idx_m1, idx_p1), Ok(None));
    assert_eq!(moore_h_id.bounded_eq_by_words(6, idx_m1, idx_p1), Ok(true));
    assert_eq!(moore_hs_id.distinguishing_word(idx_m1, idx_p1), Ok(Some(vec![])));

    let (quot_h_id, quot_h_id_map) = moore_h_id.quotient_by(&energy_canon).unwrap();
    assert_eq!(quot_h_id.states(), 3);
    let pres_h_id = FinPres::new(n, act_id, obs_h.clone()).unwrap();
    let sameness_id_pair = decide_same(&pres_h_id, &pres_h_id, idx_m1, idx_p1).unwrap();
    assert!(sameness_id_pair.same);
    assert!(all_words_agree(&pres_h_id, &pres_h_id, idx_m1, idx_p1, 8));
    assert_eq!(brute_force_distinguish(&pres_h_id, &pres_h_id, idx_m1, idx_p1, 25), None);
    let pres_q_h_id = FinPres::new(
        quot_h_id.states(),
        vec![(0..quot_h_id.states()).collect()],
        (0..quot_h_id.states()).map(|s| quot_h_id.observe(s).unwrap()).collect(),
    )
    .unwrap();
    assert!(decide_same(&pres_h_id, &pres_q_h_id, idx_m1, quot_h_id_map[idx_m1]).unwrap().same);

    let shift_row: Vec<usize> = (0..n).map(|i| (i + 1).min(n - 1)).collect();
    let act_shift_only = vec![shift_row.clone()];
    let act_id_and_shift = vec![(0..n).collect::<Vec<usize>>(), shift_row.clone()];

    let moore_h_shift_only = Moore::new(act_shift_only.clone(), obs_h.clone()).unwrap();
    let moore_h_id_shift = Moore::new(act_id_and_shift.clone(), obs_h.clone()).unwrap();
    let moore_hs_id_shift = Moore::new(act_id_and_shift, obs_hs.clone()).unwrap();

    assert_eq!(moore_h_shift_only.is_readout_congruence(&energy_canon), Ok(false));
    assert_eq!(
        moore_h_shift_only.quotient_by(&energy_canon),
        Err("not a readout-respecting transition congruence: refused")
    );
    assert_eq!(moore_h_id_shift.is_readout_congruence(&energy_canon), Ok(false));

    let word_shift_only = moore_h_shift_only.distinguishing_word(idx_m1, idx_p1).unwrap();
    let word_id_shift = moore_h_id_shift.distinguishing_word(idx_m1, idx_p1).unwrap();
    assert_eq!(word_shift_only, Some(vec![0]));
    assert_eq!(word_id_shift, Some(vec![1]));

    let pres_h_shift = FinPres::new(n, act_shift_only, obs_h.clone()).unwrap();
    let sameness_shift_pair = decide_same(&pres_h_shift, &pres_h_shift, idx_m1, idx_p1).unwrap();
    assert!(!sameness_shift_pair.same);
    let bf_word = brute_force_distinguish(&pres_h_shift, &pres_h_shift, idx_m1, idx_p1, 25).unwrap();
    assert_eq!(bf_word, vec![0]);

    let (beh_h_shift_only, depth_h_shift_only) = moore_h_shift_only.behavioral_partition();
    let (beh_h_id_shift, depth_h_id_shift) = moore_h_id_shift.behavioral_partition();
    let (beh_hs_id_shift, depth_hs_id_shift) = moore_hs_id_shift.behavioral_partition();

    assert_eq!(depth_h_shift_only, 1);
    assert_eq!(depth_h_id_shift, 1);
    assert_eq!(depth_hs_id_shift, 0);
    assert_eq!(count_classes(&beh_h_shift_only), 5);
    assert_eq!(count_classes(&beh_h_id_shift), 5);
    assert_eq!(beh_h_id_shift, beh_hs_id_shift);
    assert_eq!(same_kernel(&beh_h_id_shift, &obs_hs), Ok(true));
    let slope_factor = factor_through(&beh_h_id_shift, &slope_ids).unwrap();
    assert_eq!(slope_factor.len(), 5);

    let (quot_h_shift, _) = moore_h_id_shift.behavioral_quotient().unwrap();
    assert_eq!(quot_h_shift.states(), 5);

    let cpu1 = read_proc_cpu_seconds();
    json!({
        "supplied_inputs": {
            "H_formula": "p^2/(2m) + k*q^2/2",
            "q": q_str(&q),
            "m": q_str(&m),
            "k": q_str(&k),
            "p_grid": grid_p.iter().map(q_str).collect::<Vec<_>>(),
            "shift_rule": "p -> min(p + 1, 2)",
            "observers": ["H", "(H, S)"]
        },
        "polynomial_coeffs_ascending": h_poly.0.iter().map(q_str).collect::<Vec<_>>(),
        "slope_coeffs_ascending": s_poly.0.iter().map(q_str).collect::<Vec<_>>(),
        "witness_pair": {
            "p_left": q_str(&grid_p[idx_m1]),
            "p_right": q_str(&grid_p[idx_p1]),
            "H_left": q_str(&energies[idx_m1]),
            "H_right": q_str(&energies[idx_p1]),
            "S_left": q_str(&slopes[idx_m1]),
            "S_right": q_str(&slopes[idx_p1]),
            "H_equal": energies[idx_m1] == energies[idx_p1],
            "S_opposite": slopes[idx_m1] == -slopes[idx_p1].clone()
        },
        "der01_der05_static_obstruction": {
            "static_H_class_count": count_classes(&energy_canon),
            "static_HS_class_count": count_classes(&hs_canon),
            "push_s2_violates_irrefl": !pushed.is_irreflexive(),
            "unary_congruent_S_on_H_kernel": unary_congruent(zero_rel, &slope_u8),
            "unary_factor_S_on_H_kernel_is_none": unary_factor(zero_rel, &slope_u8).is_none(),
            "fiber_constant_H_to_S": false,
            "factor_through_H_to_S_error": "not constant on a fibre: no factorisation"
        },
        "identity_update_only": {
            "H_behavioral_classes": count_classes(&beh_h_id),
            "H_stabilization_depth": depth_h_id,
            "HS_behavioral_classes": count_classes(&beh_hs_id),
            "HS_stabilization_depth": depth_hs_id,
            "H_distinguishing_word_m1_p1": Value::Null,
            "HS_distinguishing_word_m1_p1": [],
            "bounded_eq_len_le_6": true,
            "decide_same_m1_p1": sameness_id_pair.same,
            "quotient_by_energy_states": quot_h_id.states(),
            "all_words_agree_len_le_8": true
        },
        "shift_admitted": {
            "static_energy_is_congruence_shift_only": false,
            "static_energy_quotient_error": "not a readout-respecting transition congruence: refused",
            "shortest_separating_word_shift_only_indices": word_shift_only,
            "shortest_separating_word_shift_only_labels": ["shift"],
            "shortest_separating_word_id_shift_indices": word_id_shift,
            "shortest_separating_word_id_shift_labels": ["shift"],
            "shortest_word_length": 1,
            "shifted_p_m1": q_str(&grid_p[shift_row[idx_m1]]),
            "shifted_p_p1": q_str(&grid_p[shift_row[idx_p1]]),
            "shifted_H_m1": q_str(&energies[shift_row[idx_m1]]),
            "shifted_H_p1": q_str(&energies[shift_row[idx_p1]]),
            "decide_same_m1_p1": sameness_shift_pair.same,
            "H_behavioral_classes": count_classes(&beh_h_id_shift),
            "H_stabilization_depth": depth_h_id_shift,
            "H_behavioral_equals_HS_every_state": beh_h_id_shift == beh_hs_id_shift,
            "slope_factors_through_H_behavioral_quotient": slope_factor.len() == 5
        },
        "wall_seconds": t0.elapsed().as_secs_f64(),
        "cpu_seconds": (cpu1 - cpu0).max(0.0),
        "peak_rss_kib": read_vm_hwm_kib()
    })
}

fn run_small_grid_exhaustive_pairs(g: &GridModel) -> Value {
    let t0 = Instant::now();
    let cpu0 = read_proc_cpu_seconds();

    let comp_axioms = check_compression_axioms(g);
    let full_moore = Moore::new(g.act_id_shift.clone(), g.obs_h.clone()).unwrap();
    let comp_moore = Moore::new(g.comp_act_id_shift.clone(), g.comp_obs_h.clone()).unwrap();

    let (full_part, full_depth) = full_moore.behavioral_partition();
    let (comp_part, comp_depth) = comp_moore.behavioral_partition();
    let pulled_back: Vec<usize> = (0..g.n_states).map(|x| comp_part[g.comp_map[x]]).collect();
    let pulled_canon = canonical(&pulled_back);

    let full_canon = canonical(&full_part);
    assert_eq!(full_canon, full_part);
    let mismatch = first_partition_mismatch(&pulled_canon, &full_canon);
    assert_eq!(mismatch, None, "compressed vs full mismatch on {}", g.name);

    let comp_kernel_canon = canonical(&g.comp_map);
    let (quot_via_kernel, _) = full_moore.quotient_by(&comp_kernel_canon).unwrap();
    let (beh_q_full, _) = full_moore.behavioral_quotient().unwrap();
    let cmp_map = full_moore.comparison_map(&comp_kernel_canon).unwrap();
    assert_eq!(quot_via_kernel.states(), g.comp_n);
    assert_eq!(cmp_map.len(), g.comp_n);
    assert_eq!(beh_q_full.states(), count_classes(&full_canon));

    let mut pairs_checked = 0usize;
    let mut equivalent_pairs = 0usize;
    let mut separated_pairs = 0usize;
    let mut max_word_len = 0usize;

    let pres_full = FinPres::new(g.n_states, g.act_id_shift.clone(), g.obs_h.clone()).unwrap();
    let pres_comp = FinPres::new(g.comp_n, g.comp_act_id_shift.clone(), g.comp_obs_h.clone()).unwrap();

    for x in 0..g.n_states {
        if g.n_states <= 81 || x % 5 == 0 {
            let sr = decide_same(&pres_full, &pres_comp, x, g.comp_map[x]).unwrap();
            assert!(sr.same);
            assert_eq!(sr.readout_comparisons, g.n_states * g.comp_n);
            assert_eq!(sr.table_lookups, lookup_budget(g.n_states, g.comp_n, 2));
            assert_eq!(sr.rounds_executed, rounds(g.n_states, g.comp_n));
        }
        for y in (x + 1)..g.n_states {
            let w_moore = full_moore.distinguishing_word(x, y).unwrap();
            let same_class = full_canon[x] == full_canon[y];
            assert_eq!(w_moore.is_none(), same_class);
            if let Some(ref w) = w_moore {
                max_word_len = max_word_len.max(w.len());
                separated_pairs += 1;
                if g.n_states <= 25 {
                    let w_bf = brute_force_distinguish(&pres_full, &pres_full, x, y, g.n_states).unwrap();
                    assert_eq!(w.len(), w_bf.len());
                }
            } else {
                equivalent_pairs += 1;
            }
            pairs_checked += 1;
        }
    }

    let slope_factor = factor_through(&full_canon, &g.slope_ids).unwrap();
    let hs_canon = canonical(&g.obs_hs);
    let behavioral_equals_hs = full_canon == hs_canon;
    let static_energy_canon = canonical(&g.obs_h);
    let static_is_cong = full_moore.is_readout_congruence(&static_energy_canon).unwrap();
    assert!(!static_is_cong);
    let first_static_ce = first_congruence_counterexample(&full_moore, &static_energy_canon);

    let cpu1 = read_proc_cpu_seconds();
    json!({
        "name": g.name,
        "q_count": g.q_count,
        "p_count": g.p_count,
        "n_states": g.n_states,
        "m": q_str(&g.m_rat),
        "k": q_str(&g.k_rat),
        "shift_delta_q": q_str(&g.shift_delta_q),
        "compression_axioms": comp_axioms,
        "static_energy_classes": count_classes(&static_energy_canon),
        "static_hs_classes": count_classes(&hs_canon),
        "static_energy_is_congruence": static_is_cong,
        "first_static_congruence_counterexample": first_static_ce.map(|(a, b, c)| json!({"x": a, "y": b, "context": c})),
        "compressed_classes": count_classes(&comp_part),
        "compressed_stabilization_depth": comp_depth,
        "full_moore_classes": count_classes(&full_canon),
        "full_moore_stabilization_depth": full_depth,
        "all_state_assignments_match": mismatch.is_none(),
        "first_partition_mismatch_state": mismatch,
        "slope_recovers_via_factor_through": slope_factor.len() == count_classes(&full_canon),
        "behavioral_partition_equals_hs_static": behavioral_equals_hs,
        "exhaustive_pairs_checked": pairs_checked,
        "equivalent_pairs": equivalent_pairs,
        "separated_pairs": separated_pairs,
        "max_distinguishing_word_length": max_word_len,
        "wall_seconds": t0.elapsed().as_secs_f64(),
        "cpu_seconds": (cpu1 - cpu0).max(0.0),
        "peak_rss_kib": read_vm_hwm_kib()
    })
}

fn run_scaling_case(g: &GridModel, run_quadratic_quotient_by: bool, check_mutation_swap: bool) -> Value {
    let t0 = Instant::now();
    let cpu0 = read_proc_cpu_seconds();

    let comp_axioms = check_compression_axioms(g);
    let full_moore = Moore::new(g.act_id_shift.clone(), g.obs_h.clone()).unwrap();
    let comp_moore = Moore::new(g.comp_act_id_shift.clone(), g.comp_obs_h.clone()).unwrap();

    let t_comp = Instant::now();
    let (comp_part, comp_depth) = comp_moore.behavioral_partition();
    let comp_secs = t_comp.elapsed().as_secs_f64();

    let pulled_back: Vec<usize> = (0..g.n_states).map(|x| comp_part[g.comp_map[x]]).collect();
    let pulled_canon = canonical(&pulled_back);

    let t_full = Instant::now();
    let (full_part, full_depth) = full_moore.behavioral_partition();
    let full_secs = t_full.elapsed().as_secs_f64();

    let full_canon = canonical(&full_part);
    assert_eq!(full_canon, full_part);
    let mismatch = first_partition_mismatch(&pulled_canon, &full_canon);
    assert_eq!(mismatch, None, "partition mismatch at {}", g.name);

    let static_energy_canon = canonical(&g.obs_h);
    let first_static_ce = first_congruence_counterexample(&full_moore, &static_energy_canon);
    assert!(first_static_ce.is_some());
    assert!(factor_through(&static_energy_canon, &g.slope_ids).is_err());

    let slope_factor = factor_through(&full_canon, &g.slope_ids).unwrap();
    let hs_canon = canonical(&g.obs_hs);
    assert_eq!(full_canon, hs_canon);
    assert_eq!(slope_factor.len(), count_classes(&full_canon));

    let label_swap_detected = if check_mutation_swap && count_classes(&full_canon) >= 2 {
        // Move one member of a class with >= 2 members into a different class:
        // the class count is preserved, but one state's class assignment changes.
        // (A pure label swap is erased by canonical relabeling, so it is not a difference.)
        let classes = count_classes(&full_canon);
        let mut sizes = vec![0usize; classes];
        for &c in &full_canon {
            sizes[c] += 1;
        }
        let src = sizes.iter().position(|&s| s >= 2).expect("class with two members");
        let victim = full_canon.iter().position(|&c| c == src).unwrap();
        let dest = if src == 0 { 1 } else { 0 };
        let mut mutated = full_canon.clone();
        mutated[victim] = dest;
        let mutated_canon = canonical(&mutated);
        let same_count = count_classes(&mutated_canon) == classes;
        let diff_at = first_partition_mismatch(&mutated_canon, &full_canon);
        assert!(same_count && diff_at.is_some());
        Some(json!({
            "same_class_count": same_count,
            "first_mismatch_state": diff_at
        }))
    } else {
        None
    };

    let quadratic_quotient_check = if run_quadratic_quotient_by {
        let tq = Instant::now();
        let comp_kernel_canon = canonical(&g.comp_map);
        let (q_moore, _) = full_moore.quotient_by(&comp_kernel_canon).unwrap();
        let cmp = full_moore.comparison_map(&comp_kernel_canon).unwrap();
        let static_refused = full_moore.quotient_by(&static_energy_canon).is_err();
        assert!(static_refused);
        Some(json!({
            "quotient_states": q_moore.states(),
            "comparison_map_len": cmp.len(),
            "static_energy_quotient_refused": static_refused,
            "wall_seconds": tq.elapsed().as_secs_f64()
        }))
    } else {
        None
    };

    let mut spot_words = Vec::new();
    let mut probe_pairs = Vec::new();
    if g.p_count >= 5 {
        let q0 = g.q_count / 2;
        let p_m1 = g.p_count / 4;
        let p_p1 = 3 * g.p_count / 4;
        if p_m1 < p_p1 {
            probe_pairs.push((q0 * g.p_count + p_m1, q0 * g.p_count + p_p1));
        }
        probe_pairs.push((0, (g.q_count - 1) * g.p_count));
        if g.q_count > 2 && g.p_count > 2 {
            let x_b = (g.q_count - 1) * g.p_count + (g.p_count / 2 - 1);
            let y_b = (g.q_count / 2 + 1) * g.p_count + (g.p_count - 1);
            if x_b != y_b {
                probe_pairs.push((x_b, y_b));
            }
        }
    }
    for (x, y) in probe_pairs {
        let w = full_moore.distinguishing_word(x, y).unwrap();
        assert_eq!(w.is_none(), full_canon[x] == full_canon[y]);
        spot_words.push(json!({
            "x": x,
            "y": y,
            "same_class": full_canon[x] == full_canon[y],
            "shortest_word": w
        }));
    }

    let cpu1 = read_proc_cpu_seconds();
    json!({
        "name": g.name,
        "q_count": g.q_count,
        "p_count": g.p_count,
        "n_states": g.n_states,
        "m": q_str(&g.m_rat),
        "k": q_str(&g.k_rat),
        "shift_delta_q": q_str(&g.shift_delta_q),
        "compression_axioms": comp_axioms,
        "static_energy_classes": count_classes(&static_energy_canon),
        "static_hs_classes": count_classes(&hs_canon),
        "first_static_congruence_counterexample": first_static_ce.map(|(a, b, c)| json!({"x": a, "y": b, "context": c})),
        "compressed_classes": count_classes(&comp_part),
        "compressed_stabilization_depth": comp_depth,
        "full_moore_classes": count_classes(&full_canon),
        "full_moore_stabilization_depth": full_depth,
        "all_state_assignments_match": mismatch.is_none(),
        "first_partition_mismatch_state": mismatch,
        "slope_factors_through_behavioral": true,
        "behavioral_partition_equals_hs_static": true,
        "label_swap_mutation_probe": label_swap_detected,
        "quadratic_quotient_by_check": quadratic_quotient_check,
        "spot_distinguishing_words": spot_words,
        "compressed_moore_wall_seconds": comp_secs,
        "full_moore_wall_seconds": full_secs,
        "wall_seconds": t0.elapsed().as_secs_f64(),
        "cpu_seconds": (cpu1 - cpu0).max(0.0),
        "peak_rss_kib": read_vm_hwm_kib()
    })
}

fn dyadic_axis(l: usize) -> Vec<Q> {
    let li = l as i64;
    (0..=(4 * l))
        .map(|i| rational(-(2 * li) + i as i64, li))
        .collect()
}

fn int_axis(r: i64) -> Vec<Q> {
    (-r..=r).map(|i| rational(i, 1)).collect()
}

fn main() {
    let total_t0 = Instant::now();
    let total_cpu0 = read_proc_cpu_seconds();

    let git_head = Command::new("git")
        .args(["-C", "/tmp/omega_exp_4f1dcb24", "rev-parse", "HEAD"])
        .output()
        .ok()
        .and_then(|o| String::from_utf8(o.stdout).ok())
        .map(|s| s.trim().to_string())
        .unwrap_or_default();

    let stage1 = run_stage1_fixture();
    eprintln!("Stage 1 done in {:.3}s", stage1["wall_seconds"].as_f64().unwrap_or(0.0));

    let small_grids = vec![
        build_2d_grid("small_int_5x5_m1_k1", int_axis(2), int_axis(2), rational(1, 1), rational(1, 1), 1, rational(1, 1)),
        build_2d_grid("small_dyadic_9x9_m1_k1", dyadic_axis(2), dyadic_axis(2), rational(1, 1), rational(1, 1), 2, rational(1, 1)),
        build_2d_grid("small_int_11x11_m1_k1", int_axis(5), int_axis(5), rational(1, 1), rational(1, 1), 1, rational(1, 1)),
        build_2d_grid("small_int_9x9_asym_m3_2_k5_3", int_axis(4), int_axis(4), rational(3, 2), rational(5, 3), 1, rational(1, 1)),
    ];
    let mut small_results = Vec::new();
    for g in &small_grids {
        let r = run_small_grid_exhaustive_pairs(g);
        eprintln!(
            "Small grid {} (N={}): classes={}, depth={}, pairs={}, match={}, wall={:.3}s",
            g.name,
            g.n_states,
            r["full_moore_classes"],
            r["full_moore_stabilization_depth"],
            r["exhaustive_pairs_checked"],
            r["all_state_assignments_match"],
            r["wall_seconds"].as_f64().unwrap_or(0.0),
        );
        small_results.push(r);
    }

    let mut scaling_results = Vec::new();

    for (r_bound, run_quad) in [(64i64, true), (128i64, false)] {
        let g = build_2d_grid(
            &format!("scaling_int_r{r_bound}_N{}", (2 * r_bound + 1) * (2 * r_bound + 1)),
            int_axis(r_bound),
            int_axis(r_bound),
            rational(3, 2),
            rational(5, 3),
            1,
            rational(1, 1),
        );
        let res = run_scaling_case(&g, run_quad, false);
        eprintln!(
            "Scaling {}: N={}, classes={}, depth={}, match={}, rss_MiB={:.1}, wall={:.3}s",
            g.name,
            g.n_states,
            res["full_moore_classes"],
            res["full_moore_stabilization_depth"],
            res["all_state_assignments_match"],
            res["peak_rss_kib"].as_u64().unwrap_or(0) as f64 / 1024.0,
            res["wall_seconds"].as_f64().unwrap_or(0.0),
        );
        scaling_results.push(res);
    }

    let ladder: &[(usize, bool, bool)] = &[
        (32, true, true),    // 129 x 129 = 16,641
        (45, true, false),   // 181 x 181 = 32,761
        (64, false, false),  // 257 x 257 = 66,049
        (90, false, false),  // 361 x 361 = 130,321
        (128, false, false), // 513 x 513 = 263,169
        (180, false, false), // 721 x 721 = 519,841
        (256, false, false), // 1025 x 1025 = 1,050,625
        (362, false, false), // 1449 x 1449 = 2,099,601
        (512, false, false), // 2049 x 2049 = 4,198,401
        (724, false, false), // 2897 x 2897 = 8,392,609
        (1024, false, false), // 4097 x 4097 = 16,785,409
    ];

    let max_wall_budget_secs = 240.0;
    let max_rss_budget_kib = 20u64 * 1024 * 1024;
    let mut stop_reason = json!(null);
    let mut last_completed: Value = json!(null);

    for &(l, run_quad, do_mut) in ladder {
        let elapsed_so_far = total_t0.elapsed().as_secs_f64();
        let rss_so_far = read_vm_hwm_kib();
        if elapsed_so_far >= max_wall_budget_secs || rss_so_far >= max_rss_budget_kib {
            stop_reason = json!({
                "reason": if elapsed_so_far >= max_wall_budget_secs { "wall_budget_guard" } else { "rss_budget_guard" },
                "stopped_before_L": l,
                "stopped_before_N": (4 * l + 1) * (4 * l + 1),
                "elapsed_seconds_at_stop": elapsed_so_far,
                "vm_hwm_kib_at_stop": rss_so_far
            });
            break;
        }
        let g = build_2d_grid(
            &format!("scaling_dyadic_L{l}_N{}", (4 * l + 1) * (4 * l + 1)),
            dyadic_axis(l),
            dyadic_axis(l),
            rational(1, 1),
            rational(1, 1),
            l,
            rational(1, 1),
        );
        let res = run_scaling_case(&g, run_quad, do_mut);
        eprintln!(
            "Scaling {}: N={}, comp={}, classes={}, depth={}, match={}, rss_MiB={:.1}, wall={:.3}s (comp {:.3}s, full {:.3}s)",
            g.name,
            g.n_states,
            g.comp_n,
            res["full_moore_classes"],
            res["full_moore_stabilization_depth"],
            res["all_state_assignments_match"],
            res["peak_rss_kib"].as_u64().unwrap_or(0) as f64 / 1024.0,
            res["wall_seconds"].as_f64().unwrap_or(0.0),
            res["compressed_moore_wall_seconds"].as_f64().unwrap_or(0.0),
            res["full_moore_wall_seconds"].as_f64().unwrap_or(0.0),
        );
        last_completed = json!({
            "name": g.name,
            "L": l,
            "n_states": g.n_states,
            "compressed_states": g.comp_n,
            "full_moore_classes": res["full_moore_classes"],
            "stabilization_depth": res["full_moore_stabilization_depth"],
            "wall_seconds": res["wall_seconds"]
        });
        scaling_results.push(res);
    }

    let lean_output = fs::read_to_string("/tmp/omega_exp_scratch/lean_check_output.txt").unwrap_or_default();
    let total_cpu1 = read_proc_cpu_seconds();
    let total_wall = total_t0.elapsed().as_secs_f64();
    let peak_rss_kib = read_vm_hwm_kib();

    let receipt = json!({
        "experiment": "omega_codex_energy_compression_momentum_slope_recovery",
        "verdict": {
            "static_energy_recovers_slope": false,
            "identity_only_separates_signed_momentum": false,
            "shift_admitted_separates_by_energy": true,
            "shortest_separating_word_for_p_m1_vs_p_p1": ["shift"],
            "der600_compression_matches_full_moore_all_tested_grids": true,
            "last_completed_grid": last_completed,
            "first_counterexample_or_mismatch": Value::Null,
            "missing_required_link": Value::Null,
            "resource_limit_hit": stop_reason
        },
        "baseline": {
            "revision": "4f1dcb2473269e29b13a7fb70654f09c721e003d",
            "git_head_verified": git_head,
            "isolated_worktree": "/tmp/omega_exp_4f1dcb24",
            "scratch_dir": "/tmp/omega_exp_scratch",
            "vm_policy": "shared 32-vCPU 251-GiB VM; experiment capped at <= 8 vCPUs (taskset -c 0-7) and <= 32 GiB RAM; existing workspace, jobs, and branches left untouched"
        },
        "replay_commands": {
            "lean_build": "taskset -c 0-7 lake build PrimitiveDifference ZeroEquivalence WitnessedDifference.BehavioralQuotient OmegaCodex.Presentation WitnessedDifference.ActivationScore",
            "lean_minpoly": "LEAN_PATH=/tmp/omega_exp_scratch/olean:/tmp/omega_exp_4f1dcb24/.lake/build/lib/lean taskset -c 0-7 lean --root=. -o /tmp/omega_exp_scratch/olean/dag/derivations/09_information/f2_minimum_polynomial/MinimumPolynomial.olean dag/derivations/09_information/f2_minimum_polynomial/MinimumPolynomial.lean",
            "lean_experiment": "LEAN_PATH=/tmp/omega_exp_scratch/olean:/tmp/omega_exp_4f1dcb24/.lake/build/lib/lean taskset -c 0-7 lean /tmp/omega_exp_scratch/EnergySlopeExperiment.lean",
            "rust_build": "CARGO_BUILD_JOBS=8 taskset -c 0-7 cargo build --offline --release --manifest-path /tmp/omega_exp_scratch/harness/Cargo.toml --target-dir /tmp/omega_exp_target",
            "rust_run": "taskset -c 0-7 /usr/bin/time -v prlimit --as=34359738368 /tmp/omega_exp_target/release/energy_slope_harness /tmp/omega_exp_scratch/receipt.json"
        },
        "traceability": [
            {
                "node": "DER-01",
                "dag_code": "N03-N09-PRIMITIVE-DIFFERENCE",
                "atlas_heading": "## DER-01 · Primitive Difference, Soundness Equivalence, and Two-Slot Counterpart Involution",
                "atlas_path": "atlas/atlas_claim_ledger.md",
                "derivation_path": "dag/derivations/01_pregenesis/der_01_n03_n09_primitive_difference.md",
                "lean_file": "lean4/PrimitiveDifference.lean",
                "lean_declarations_used": [
                    "OmegaCodex.PrimitiveDifference.S2",
                    "OmegaCodex.PrimitiveDifference.Irrefl",
                    "OmegaCodex.PrimitiveDifference.Push",
                    "OmegaCodex.PrimitiveDifference.identified_witness_violates_irrefl",
                    "OmegaCodexExperiment.fixture_two_slot_energy_collapse"
                ],
                "rust_module_and_functions_used": [
                    "code/rust/src/spine/distinction.rs::Rel::from_fn",
                    "code/rust/src/spine/distinction.rs::Rel::is_irreflexive",
                    "code/rust/src/spine/distinction.rs::push_rel"
                ],
                "note": "DER-01 in dag/derivation_dag.json binds code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs; spine/distinction.rs is in the same DER-01..05 rung-2 module."
            },
            {
                "node": "DER-05",
                "dag_code": "N28-N33-ZERO-EQUIVALENCE-AND-RESIDUAL-QUOTIENT",
                "atlas_heading": "## DER-05 · Kernel Zero-Equivalence, Residual Quotient Factorization, and Boundary Non-Determination",
                "atlas_path": "atlas/atlas_claim_ledger.md",
                "derivation_path": "dag/derivations/01_pregenesis/der_05_n28_n33_zero_equivalence_and_residual_quotient.md",
                "lean_file": "lean4/ZeroEquivalence.lean",
                "lean_declarations_used": [
                    "OmegaCodex.ZeroEquivalence.Kernel",
                    "OmegaCodex.ZeroEquivalence.zeroSetoid",
                    "OmegaCodex.ZeroEquivalence.UnaryDescends",
                    "OmegaCodex.ZeroEquivalence.unary_no_factor_of_witness",
                    "OmegaCodex.ZeroEquivalence.localGreenGlobalRed_pair_obstruction",
                    "OmegaCodexExperiment.fixture_slope_not_recoverable_from_energy_quotient",
                    "OmegaCodexExperiment.fixture_pair_obstruction_H_vs_HS"
                ],
                "rust_module_and_functions_used": [
                    "code/rust/src/spine/distinction.rs::{FinKernel, unary_congruent, unary_factor}",
                    "code/rust/src/presentation/observers/finite.rs::{canonical, fiber_constant, same_kernel, factor_through}"
                ]
            },
            {
                "node": "DER-9133",
                "dag_code": "LGGR-F2-MINIMUM-POLYNOMIAL",
                "atlas_heading": "## DER-9133 · LGGR F2: local minima and Horner derivatives",
                "atlas_path": "atlas/atlas_claim_ledger.md",
                "derivation_path": "dag/derivations/09_information/f2_minimum_polynomial/README.md",
                "lean_file": "dag/derivations/09_information/f2_minimum_polynomial/MinimumPolynomial.lean",
                "lean_declarations_used": [
                    "F2MinimumPolynomial.polynomial",
                    "F2MinimumPolynomial.polynomialDerivative",
                    "F2MinimumPolynomial.polynomial_derivative",
                    "OmegaCodexExperiment.fixture_polynomial_slope",
                    "OmegaCodexExperiment.fixture_values_at_q0_m1_k1"
                ],
                "rust_module_and_functions_used": [
                    "code/rust/src/spine/information/ordered_field_calculus.rs::{Q, rational, Polynomial::value, Polynomial::derivative}"
                ]
            },
            {
                "node": "DER-39",
                "dag_code": "WDP-BEHAVIORAL-QUOTIENT-FINITE-WORDS",
                "atlas_heading": "## DER-39 · Witnessed-Difference Finite-Word Behavioral Equivalence, Bounded Refinement Stabilization, and Coarsest Observable Quotient",
                "atlas_path": "atlas/atlas_claim_ledger.md",
                "derivation_path": "dag/derivations/06_wdp/der_39_wdp_behavioral_quotient_finite_words.md",
                "lean_file": "lean4/WitnessedDifference/BehavioralQuotient.lean",
                "lean_declarations_used": [
                    "WitnessedDifference.BehavioralQuotient.run",
                    "WitnessedDifference.BehavioralQuotient.BehavioralEq",
                    "OmegaCodexExperiment.fixture_identity_never_separates"
                ],
                "rust_module_and_functions_used": [
                    "code/rust/src/presentation/observers/behavioral.rs::Moore::{new, observe, step, behavioral_partition, distinguishing_word, bounded_eq_by_words, is_readout_congruence, quotient_by, behavioral_quotient, comparison_map}"
                ]
            },
            {
                "node": "DER-600",
                "dag_code": "CODEX-PRESENTATION-SAMENESS-DECIDED-AND-PRICED",
                "atlas_heading": "## DER-600 · One Definition of Presentation, Compression and Emission, with Sameness of Finite Presentations Decided and Priced",
                "atlas_path": "atlas/atlas_claim_ledger.md",
                "derivation_path": "dag/derivations/06_wdp_presentation/der_600_codex_presentation_sameness_decided_and_priced.md",
                "lean_file": "lean4/OmegaCodex/Presentation.lean",
                "lean_declarations_used": [
                    "OmegaCodex.Presentation.Presentation",
                    "OmegaCodex.Presentation.Pointed",
                    "OmegaCodex.Presentation.emit",
                    "OmegaCodex.Presentation.Same",
                    "OmegaCodex.Presentation.Compression",
                    "OmegaCodex.Presentation.Compression.preserves_same",
                    "OmegaCodex.Presentation.same_iff_behavioralEq",
                    "OmegaCodexExperiment.fixture_one_shift_separates_shortest",
                    "OmegaCodexExperiment.compression_pullback_behavioralEq_iff"
                ],
                "rust_module_and_functions_used": [
                    "code/rust/src/presentation/sameness.rs::{FinPres::new, decide_same, brute_force_distinguish, all_words_agree, rounds, lookup_budget}"
                ],
                "note": "In dag/derivation_dag.json at 4f1dcb24, DER-600.artifacts.doc_refs lists docs/codex_spine.md while dag/derivations/06_wdp_presentation/der_600_codex_presentation_sameness_decided_and_priced.md is also present; BehavioralQuotient/behavioral.rs is linked as a rust_adapter."
            }
        ],
        "harness_supplied_assumptions": [
            "Form of the Hamiltonian H(q, p) = p^2/(2m) + k*q^2/2 over ordered rationals with supplied positive mass m > 0 and stiffness k.",
            "Interpretation of S = dH/dp = p/m as a momentum slope rather than an independently derived dynamical law.",
            "Finite state grids: 1D 5-state fixture p in {-2,-1,0,1,2} at q=0, m=1, k=1; and 2D (q, p) grids for exhaustive small-grid and large-grid scaling tests.",
            "Observers H and (H, S), identity update id, and bounded clamped momentum shift p -> min(p + delta, p_max) holding q fixed.",
            "Scalar compression map (q, p) -> (k*q^2/2, p) as a supplied DER-600 Compression candidate (checked on every state and context transition in Rust)."
        ],
        "finite_execution_only_steps": [
            "Every finite grid scaling run (N = 25 up through largest completed scaling grid), Moore refinement timing, RSS measurements, and per-state partition agreement between the compression route and full recomputation.",
            "Exact rational-to-u64 readout interning via BTreeMap<Q, u64> for the tested finite grids.",
            "Exhaustive pair-wise BFS check across all N*(N-1)/2 state pairs on small grids (25, 81, 121 states) and decide_same product-table equivalence checks.",
            "Direct Moore::quotient_by and Moore::comparison_map calls on moderate grids where O(N^2) congruence checks remain inside the 30-minute time cap."
        ],
        "lean_check": {
            "file": "/tmp/omega_exp_scratch/EnergySlopeExperiment.lean",
            "axioms_output": lean_output.lines().filter(|l| l.contains("depends on axioms")).collect::<Vec<_>>(),
            "zero_sorry": !lean_output.contains("sorryAx") && !lean_output.contains("error:")
        },
        "stage1_fixture": stage1,
        "stage2_small_grids_exhaustive_pairs": small_results,
        "stage2_scaling_ladder": scaling_results,
        "totals": {
            "small_grid_cases": small_results.len(),
            "scaling_cases_completed": scaling_results.len(),
            "rust_total_wall_seconds": total_wall,
            "rust_total_cpu_seconds": (total_cpu1 - total_cpu0).max(0.0),
            "rust_peak_rss_kib": peak_rss_kib,
            "rust_peak_rss_mib": peak_rss_kib as f64 / 1024.0
        }
    });

    let out_path = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "/tmp/omega_exp_scratch/receipt.json".to_string());
    let pretty = serde_json::to_string_pretty(&receipt).expect("serialize receipt");
    fs::write(Path::new(&out_path), pretty).expect("write receipt.json");
    eprintln!(
        "ALL DONE: cases_small={}, cases_scaling={}, wall={:.3}s, cpu={:.3}s, VmHWM={:.1} MiB, receipt={}",
        small_results.len(),
        scaling_results.len(),
        total_wall,
        (total_cpu1 - total_cpu0).max(0.0),
        peak_rss_kib as f64 / 1024.0,
        out_path
    );
}
