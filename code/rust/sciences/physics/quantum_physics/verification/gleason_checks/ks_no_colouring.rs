//! The finite Kochen-Specker hypergraph of `fm/lean/BornGaussianRationalNoColouring.lean`, read
//! back from the Lean source and replayed in exact arithmetic.
//!
//! AuthorityEffect: None. This replays the one Lean proof text it reads: every pair and triple
//! frame is checked orthogonal, the six case-split branches are replayed step by step, and the
//! active core and the full hypergraph are shown to admit no {0, 1} valuation while
//! `exoticQi3` is a nonnegative valuation on both.

use crate::gauss::GVec;
use crate::json::Json;
use crate::lean_source::{lstrip_len, splitlines};
use crate::padic::exotic_qi3;
use crate::scenario::{count_zero_one_scenario_valuations, is_nonneg_scenario_valuation, FiniteFrameScenario};
use crate::{ensure, fail, obj, Check, CheckError};
use num_integer::Integer;
use regex::Regex;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::Path;

/// The Lean file this module reads, relative to the repository root.
pub const LEAN_FILE: &str = "fm/lean/BornGaussianRationalNoColouring.lean";

type IV = (i64, i64, i64);
type Frame = (IV, IV, IV);

/// A map that keeps first-insertion order and lets a later insert replace the value.
struct Ordered<V> {
    keys: Vec<String>,
    map: HashMap<String, V>,
}

impl<V: Clone> Ordered<V> {
    fn new() -> Self {
        Ordered { keys: Vec::new(), map: HashMap::new() }
    }
    fn insert(&mut self, k: String, v: V) {
        if !self.map.contains_key(&k) {
            self.keys.push(k.clone());
        }
        self.map.insert(k, v);
    }
    fn len(&self) -> usize {
        self.keys.len()
    }
    fn values(&self) -> Vec<V> {
        self.keys.iter().map(|k| self.map[k].clone()).collect()
    }
    fn get(&self, k: &str) -> Option<&V> {
        self.map.get(k)
    }
}

fn re(pattern: &str) -> Regex {
    Regex::new(pattern).expect("fixed pattern compiles")
}

fn int(s: &str) -> Check<i64> {
    s.parse::<i64>().map_err(|e| CheckError(format!("bad integer {s:?}: {e}")))
}

fn parse_gv_tuples(gv_pat: &Regex, s: &str) -> Check<Vec<IV>> {
    let mut res = Vec::new();
    for m in gv_pat.captures_iter(s) {
        let g: Vec<i64> = (1..=6).map(|k| int(&m[k])).collect::<Check<_>>()?;
        ensure!(g[1] == 0 && g[3] == 0 && g[5] == 0, "Expected real integer GVec in NoColouring.lean");
        res.push((g[0], g[2], g[4]));
    }
    Ok(res)
}

fn decl_name(line: &str) -> String {
    let after = line.split_once("have ").map_or("", |(_, rest)| rest);
    after.split(" :").next().unwrap_or("").trim().to_string()
}

fn canon_int_ray(v: IV) -> Check<IV> {
    let g = v.0.abs().gcd(&v.1.abs()).gcd(&v.2.abs());
    ensure!(g != 0, "Zero vector has no canonical ray");
    let p = (Integer::div_floor(&v.0, &g), Integer::div_floor(&v.1, &g), Integer::div_floor(&v.2, &g));
    Ok(sign_norm(p))
}

fn sign_norm(v: IV) -> IV {
    for c in [v.0, v.1, v.2] {
        if c != 0 {
            return if c < 0 { (-v.0, -v.1, -v.2) } else { v };
        }
    }
    v
}

fn sign_norm_int_ray(v: IV) -> Check<IV> {
    ensure!(v != (0, 0, 0), "Zero vector has no sign-normalized ray");
    Ok(sign_norm(v))
}

fn dedupe<T: Clone + Eq + std::hash::Hash>(items: impl IntoIterator<Item = T>) -> Vec<T> {
    let mut seen = HashSet::new();
    items.into_iter().filter(|x| seen.insert(x.clone())).collect()
}

fn gvec(v: IV) -> GVec {
    GVec::ints(v.0, v.1, v.2)
}

fn frame_set(f: &Frame) -> BTreeSet<IV> {
    [f.0, f.1, f.2].into_iter().collect()
}

/// A recorded `have aN : f ... = 0|1 := by linarith only [deps]` step.
#[derive(Clone)]
struct Step {
    indent: usize,
    deps: Vec<String>,
    value: i64,
    line: usize,
}

fn split_deps(s: &str) -> Vec<String> {
    s.split(',').map(|d| d.trim().to_string()).collect()
}

fn idx_of(name: &str) -> Check<i64> {
    int(&name[1..])
}

/// Read the hypergraph and case split from the Lean file under `root`, replay it, and return
/// the certificate the receipts record.
pub fn extract_and_verify_ks_no_colouring(root: &Path) -> Check<Json> {
    let path = root.join(LEAN_FILE);
    let text = std::fs::read_to_string(&path).map_err(|e| CheckError(format!("cannot read {}: {e}", path.display())))?;
    verify_text(&text)
}

/// [`extract_and_verify_ks_no_colouring`] on Lean source text.
pub fn verify_text(text: &str) -> Check<Json> {
    let lines = splitlines(text);
    let gv_pat = re(r"gv\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?");

    let mut n_vecs: Ordered<IV> = Ordered::new();
    let mut p_frames: Ordered<Frame> = Ordered::new();
    let mut t_frames: Ordered<Frame> = Ordered::new();
    for (i, line) in lines.iter().enumerate() {
        if line.contains("have n") && line.contains("binary_nonneg") {
            let v = parse_gv_tuples(&gv_pat, line)?;
            let first = *v.first().ok_or_else(|| CheckError(format!("no gv on line {}", i + 1)))?;
            n_vecs.insert(decl_name(line), first);
        } else if line.contains("have p_") {
            let uv = parse_gv_tuples(&gv_pat, line)?;
            ensure!(uv.len() == 2, "Expected 2 vectors on pair line {}", i + 1);
            let next = lines.get(i + 1).ok_or_else(|| CheckError(format!("pair line {} has no completion line", i + 1)))?;
            let w = parse_gv_tuples(&gv_pat, next)?;
            let w0 = *w.first().ok_or_else(|| CheckError(format!("no completion vector after line {}", i + 1)))?;
            p_frames.insert(decl_name(line), (uv[0], uv[1], w0));
        } else if line.contains("have t_") {
            let uvw = parse_gv_tuples(&gv_pat, line)?;
            ensure!(uvw.len() == 3, "Expected 3 vectors on triple line {}", i + 1);
            t_frames.insert(decl_name(line), (uvw[0], uvw[1], uvw[2]));
        }
    }
    ensure!(
        n_vecs.len() == 49 && p_frames.len() == 82 && t_frames.len() == 26,
        "Unexpected NoColouring declaration counts: n={}, p={}, t={}",
        n_vecs.len(),
        p_frames.len(),
        t_frames.len()
    );

    let mut outside_box = 0usize;
    for (name, (u, v, w)) in p_frames.keys.iter().map(|k| (k, p_frames.map[k])).chain(t_frames.keys.iter().map(|k| (k, t_frames.map[k]))) {
        ensure!(
            crate::gauss::is_frame(&gvec(u), &gvec(v), &gvec(w)),
            "KS frame {name} failed exact orthogonality check"
        );
        if name.starts_with("p_") && w.0.abs().max(w.1.abs()).max(w.2.abs()) > 2 {
            outside_box += 1;
        }
    }

    let all_frames: Vec<Frame> = p_frames.values().into_iter().chain(t_frames.values()).collect();
    let distinct_ordered = dedupe(all_frames.iter().cloned());
    let distinct_unordered: HashSet<BTreeSet<IV>> = all_frames.iter().map(frame_set).collect();
    let mut canon_w_ordered = HashSet::new();
    let mut sign_norm_unordered = HashSet::new();
    let mut canon_proj = HashSet::new();
    for &(u, v, w) in &all_frames {
        canon_w_ordered.insert((u, v, canon_int_ray(w)?));
        let s: BTreeSet<IV> = [u, v, w].into_iter().map(sign_norm_int_ray).collect::<Check<_>>()?;
        sign_norm_unordered.insert(s);
        let c: BTreeSet<IV> = [u, v, w].into_iter().map(canon_int_ray).collect::<Check<_>>()?;
        canon_proj.insert(c);
    }
    let raw_vectors = dedupe(n_vecs.values().into_iter().chain(all_frames.iter().flat_map(|f| [f.0, f.1, f.2])));
    let canon_rays: HashSet<IV> = raw_vectors.iter().map(|v| canon_int_ray(*v)).collect::<Check<_>>()?;

    // Trace the six-branch case split and its recorded propagation steps.
    let m_have_re = re(r"^\s*have\s+(a\d+)\s*:\s*f\s+.*=\s*([01])\s*:=\s*by\s*linarith only \[(.*)\]");
    let m_close_re = re(r"^\s*linarith only \[(.*)\]");
    let mut env: HashMap<String, Step> = HashMap::new();
    let mut branches: Vec<(usize, HashMap<String, Step>, Vec<String>)> = Vec::new();
    for (i, line) in lines.iter().enumerate().skip(304) {
        let indent = line.chars().count() - lstrip_len(line);
        if let Some(m) = m_have_re.captures(line) {
            env.insert(m[1].to_string(), Step { indent, deps: split_deps(&m[3]), value: int(&m[2])?, line: i + 1 });
        } else if let Some(m) = m_close_re.captures(line) {
            branches.push((i + 1, env.clone(), split_deps(&m[1])));
        } else if line.trim_start().starts_with('\u{b7}') {
            env.retain(|_, s| s.indent <= indent);
        }
    }
    ensure!(branches.len() == 6, "Expected 6 case-split branches, found {}", branches.len());

    let decisions: [&[(&str, i64)]; 6] = [
        &[("a0", 0), ("a2", 0), ("a3", 0), ("a15", 0)],
        &[("a0", 0), ("a2", 0), ("a3", 0), ("a15", 1)],
        &[("a0", 0), ("a2", 0), ("a3", 1)],
        &[("a0", 0), ("a2", 1)],
        &[("a0", 1), ("a2", 0)],
        &[("a0", 1), ("a2", 1)],
    ];

    let mut active_p: BTreeSet<String> = BTreeSet::new();
    let mut active_t: BTreeSet<String> = BTreeSet::new();
    let mut active_n: BTreeSet<String> = BTreeSet::new();
    let mut summaries = Vec::new();
    for (b, (line_no, env, close)) in branches.iter().enumerate() {
        let init = decisions[b];
        let is_init = |k: &str| init.iter().any(|(n, _)| *n == k);
        let mut needed: HashSet<String> = close.iter().cloned().collect();
        let mut queue: Vec<String> = close.clone();
        while let Some(cur) = queue.pop() {
            if let Some(step) = env.get(&cur) {
                if !is_init(&cur) {
                    for d in &step.deps {
                        if needed.insert(d.clone()) {
                            queue.push(d.clone());
                        }
                    }
                }
            }
        }
        let bp: BTreeSet<String> = needed.iter().filter(|d| d.starts_with("p_")).cloned().collect();
        let bt: BTreeSet<String> = needed.iter().filter(|d| d.starts_with("t_")).cloned().collect();
        let bn: BTreeSet<String> = needed.iter().filter(|d| d.starts_with('n')).cloned().collect();
        active_p.extend(bp.iter().cloned());
        active_t.extend(bt.iter().cloned());
        active_n.extend(bn.iter().cloned());

        let mut known: HashMap<i64, i64> = HashMap::new();
        for (k, v) in init {
            known.insert(idx_of(k)?, *v);
        }
        let mut steps: Vec<(&String, &Step)> = env.iter().collect();
        steps.sort_by_key(|(_, s)| s.line);
        for (var, step) in steps {
            let target = idx_of(var)?;
            let p_dep: Vec<&String> = step.deps.iter().filter(|d| d.starts_with("p_")).collect();
            let t_dep: Vec<&String> = step.deps.iter().filter(|d| d.starts_with("t_")).collect();
            if p_dep.len() == 1 && t_dep.is_empty() {
                let parts: Vec<&str> = p_dep[0].split('_').collect();
                ensure!(parts.len() == 3, "bad pair name {}", p_dep[0]);
                let (i_s, j_s) = (int(parts[1])?, int(parts[2])?);
                let other = if i_s == target { j_s } else { i_s };
                ensure!(
                    known.get(&other) == Some(&1) && step.value == 0,
                    "Invalid pair-bound propagation at line {} in branch {b}",
                    step.line
                );
            } else if t_dep.len() == 1 && p_dep.is_empty() {
                let parts: Vec<&str> = t_dep[0].split('_').collect();
                ensure!(parts.len() == 4, "bad triple name {}", t_dep[0]);
                let tri = [int(parts[1])?, int(parts[2])?, int(parts[3])?];
                let others: Vec<i64> = tri.into_iter().filter(|x| *x != target).collect();
                ensure!(others.len() >= 2, "triple {} does not name two other rays", t_dep[0]);
                let (o0, o1) = (known.get(&others[0]), known.get(&others[1]));
                if step.value == 1 {
                    ensure!(o0 == Some(&0) && o1 == Some(&0), "Invalid triple-to-1 propagation at line {} in branch {b}", step.line);
                } else {
                    ensure!(o0 == Some(&1) || o1 == Some(&1), "Invalid triple-to-0 propagation at line {} in branch {b}", step.line);
                }
            } else {
                fail!("Unexpected step dependencies at line {}: {:?}", step.line, step.deps);
            }
            known.insert(target, step.value);
        }

        let close_t: Vec<&String> = close.iter().filter(|d| d.starts_with("t_")).collect();
        ensure!(close_t.len() == 1, "Expected 1 closing triple at line {line_no}, got {close:?}");
        let parts: Vec<&str> = close_t[0].split('_').collect();
        ensure!(parts.len() == 4, "bad closing triple name {}", close_t[0]);
        let mut closing_sum = 0;
        for p in &parts[1..] {
            let k = int(p)?;
            closing_sum += known.get(&k).ok_or_else(|| CheckError(format!("closing ray {k} has no value in branch {b}")))?;
        }
        ensure!(closing_sum != 1, "Branch {b} at line {line_no} did not reach contradiction");
        let decided = Json::Obj(init.iter().map(|(k, v)| (k.to_string(), Json::Int(*v))).collect());
        summaries.push(obj![
            ("branch_index", b),
            ("closing_line", *line_no),
            ("branch_decisions", decided),
            ("closing_triple", close_t[0].as_str()),
            ("closing_triple_sum", closing_sum),
            ("active_p_count", bp.len()),
            ("active_t_count", bt.len()),
            ("active_n_count", bn.len()),
        ]);
    }

    let mut active_frames: Vec<Frame> = Vec::new();
    for k in &active_p {
        active_frames.push(*p_frames.get(k).ok_or_else(|| CheckError(format!("unknown pair frame {k}")))?);
    }
    for k in &active_t {
        active_frames.push(*t_frames.get(k).ok_or_else(|| CheckError(format!("unknown triple frame {k}")))?);
    }
    let active_ordered = dedupe(active_frames.iter().cloned());
    let active_unordered: HashSet<BTreeSet<IV>> = active_frames.iter().map(frame_set).collect();
    let active_raw = dedupe(active_frames.iter().flat_map(|f| [f.0, f.1, f.2]));
    let active_canon: HashSet<IV> = active_raw.iter().map(|v| canon_int_ray(*v)).collect::<Check<_>>()?;

    let to_frames = |fs: &[Frame]| fs.iter().map(|f| [gvec(f.0), gvec(f.1), gvec(f.2)]).collect::<Vec<_>>();
    let core = FiniteFrameScenario::new("ksActiveCoreScenario", active_raw.iter().map(|v| gvec(*v)).collect(), to_frames(&active_ordered))?;
    let full = FiniteFrameScenario::new("ksFiniteScenario", raw_vectors.iter().map(|v| gvec(*v)).collect(), to_frames(&distinct_ordered))?;
    ensure!(count_zero_one_scenario_valuations(&core) == 0, "ksActiveCoreScenario unexpectedly admits a {{0, 1}} valuation");
    ensure!(count_zero_one_scenario_valuations(&full) == 0, "ksFiniteScenario unexpectedly admits a {{0, 1}} valuation");
    ensure!(is_nonneg_scenario_valuation(&core, &exotic_qi3), "exotic_qi3 failed on ksActiveCoreScenario");
    ensure!(is_nonneg_scenario_valuation(&full, &exotic_qi3), "exotic_qi3 failed on ksFiniteScenario");

    Ok(obj![
        ("lean_file", LEAN_FILE),
        ("box_rays_count", n_vecs.len()),
        ("pair_completion_frames_count", p_frames.len()),
        ("pair_completions_outside_box_count", outside_box),
        ("internal_triple_frames_count", t_frames.len()),
        ("total_frame_declarations", all_frames.len()),
        ("distinct_ordered_frames", distinct_ordered.len()),
        ("distinct_unordered_frames", distinct_unordered.len()),
        ("distinct_canonical_w_ordered_frames", canon_w_ordered.len()),
        ("distinct_sign_normalized_unordered_frames", sign_norm_unordered.len()),
        ("distinct_canonical_projective_frames", canon_proj.len()),
        ("distinct_raw_vectors", raw_vectors.len()),
        ("distinct_canonical_projective_rays", canon_rays.len()),
        (
            "active_unsat_core",
            obj![
                ("active_pair_frames_count", active_p.len()),
                ("active_triple_frames_count", active_t.len()),
                ("active_nonneg_rays_count", active_n.len()),
                ("active_total_frame_declarations", active_frames.len()),
                ("active_distinct_ordered_frames", active_ordered.len()),
                ("active_distinct_unordered_frames", active_unordered.len()),
                ("active_distinct_raw_vectors", active_raw.len()),
                ("active_distinct_canonical_rays", active_canon.len()),
                ("branching_rays", vec!["n0=(0,0,1)", "n2=(0,1,-1)", "n3=(0,1,0)", "n15=(1,-1,0)"]),
                ("branches_verified", summaries.len()),
                ("branches", Json::Arr(summaries)),
                ("zero_one_valuations_count", 0i64),
                ("admits_exotic_qi3_nonneg_valuation", true),
            ]
        ),
        (
            "full_ks_scenario",
            obj![
                ("scenario_name", "ksFiniteScenario"),
                ("rays_count", full.rays.len()),
                ("frames_count", full.frames.len()),
                ("zero_one_valuations_count", 0i64),
                ("admits_exotic_qi3_nonneg_valuation", true),
                ("latitude_symmetry_assumed", false),
            ]
        ),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_rays() {
        assert_eq!(canon_int_ray((-2, 4, 0)).unwrap(), (1, -2, 0));
        assert_eq!(canon_int_ray((0, 0, -3)).unwrap(), (0, 0, 1));
        assert!(canon_int_ray((0, 0, 0)).is_err());
        assert_eq!(sign_norm_int_ray((0, -2, 4)).unwrap(), (0, 2, -4));
    }

    #[test]
    fn declaration_names_and_vectors() {
        let pat = re(r"gv\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?");
        let line = "  have p_0_10 : f (gv 0 0 0 0 1 0) + f (gv 1 0 (-2) 0 0 0) ≤ 1 :=";
        assert_eq!(decl_name(line), "p_0_10");
        assert_eq!(parse_gv_tuples(&pat, line).unwrap(), vec![(0, 0, 1), (1, -2, 0)]);
        assert!(parse_gv_tuples(&pat, "gv 1 1 0 0 0 0").is_err());
    }

    #[test]
    fn a_truncated_proof_text_is_refused() {
        assert!(verify_text("theorem x : True := trivial\n").is_err());
    }
}
