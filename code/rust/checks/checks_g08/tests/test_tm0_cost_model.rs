//! Clocked `TM0` / `CleanTM0` / `BlankCleanTM0` cost-model semantics, tape-cell monotonicity,
//! linear-scan `allTrue` decider, `PolySimulation` vs `StepOnlySimulation`, and prefix-locality
//! separations (`HYP-N1-M0` / `OWE-54` / `OWE-62`).
//!
//! Executable witness companion for `lean4/OmegaCodex/WitnessedPackageComposition.lean` (Parts 9,
//! 10 & 11) and `lean4/Computation/TuringRewriting.lean` (`runner`, `BlankEq`, `CfgEq`).
//!
//! Layer: operational specification (Rust simulation of the core Lean `TM0` machine model,
//! `runClocked`, `seqMachine`, strict `seqCleanTM0` vs blank-equivalent `seqBlankCleanTM0`, exact
//! size-law inequalities, `CfgPrefixAgree` locality separation from `fnModel` on `allTrue`,
//! `PolySimulation` vs `StepOnlySimulation` witnesses, and bounded non-halting `runner` bounds).

use std::rc::Rc;

use codex_check_common::repo_root;

type TmCell = Option<bool>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stmt {
    Write(TmCell),
    MoveLeft,
    MoveRight,
}

type Machine = Rc<dyn Fn(usize, TmCell) -> Option<(usize, Stmt)>>;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Cfg {
    q: usize,
    head: TmCell,
    left: Vec<TmCell>,
    right: Vec<TmCell>,
}

type FuelFn = Rc<dyn Fn(&[bool]) -> usize>;

#[derive(Clone)]
struct CleanTm0 {
    start: usize,
    mach: Machine,
    fuel: FuelFn,
}

fn encode_right(bs: &[bool]) -> Vec<TmCell> {
    bs.iter().copied().map(Some).collect()
}

fn init_cfg(q0: usize, bs: &[bool]) -> Cfg {
    match bs.split_first() {
        None => Cfg {
            q: q0,
            head: None,
            left: Vec::new(),
            right: Vec::new(),
        },
        Some((&b, rest)) => Cfg {
            q: q0,
            head: Some(b),
            left: Vec::new(),
            right: encode_right(rest),
        },
    }
}

fn read_bits(cells: &[TmCell]) -> Vec<bool> {
    let mut out = Vec::new();
    for cell in cells {
        match cell {
            None => break,
            Some(b) => out.push(*b),
        }
    }
    out
}

fn decode_cfg(c: &Cfg) -> Vec<bool> {
    match c.head {
        None => Vec::new(),
        Some(b) => {
            let mut out = vec![b];
            out.extend(read_bits(&c.right));
            out
        }
    }
}

fn count_some_cfg(c: &Cfg) -> usize {
    usize::from(c.head.is_some())
        + c.left.iter().filter(|x| x.is_some()).count()
        + c.right.iter().filter(|x| x.is_some()).count()
}

fn step(mach: &Machine, c: &Cfg) -> Option<Cfg> {
    let (q_next, stmt) = mach(c.q, c.head)?;
    match stmt {
        Stmt::Write(b) => Some(Cfg {
            q: q_next,
            head: b,
            left: c.left.clone(),
            right: c.right.clone(),
        }),
        Stmt::MoveRight => {
            let next_head = c.right.first().copied().unwrap_or(None);
            let mut next_left = Vec::with_capacity(c.left.len() + 1);
            next_left.push(c.head);
            next_left.extend_from_slice(&c.left);
            let next_right = if c.right.is_empty() {
                Vec::new()
            } else {
                c.right[1..].to_vec()
            };
            Some(Cfg {
                q: q_next,
                head: next_head,
                left: next_left,
                right: next_right,
            })
        }
        Stmt::MoveLeft => {
            let next_head = c.left.first().copied().unwrap_or(None);
            let next_left = if c.left.is_empty() {
                Vec::new()
            } else {
                c.left[1..].to_vec()
            };
            let mut next_right = Vec::with_capacity(c.right.len() + 1);
            next_right.push(c.head);
            next_right.extend_from_slice(&c.right);
            Some(Cfg {
                q: q_next,
                head: next_head,
                left: next_left,
                right: next_right,
            })
        }
    }
}

fn run_clocked(mach: &Machine, k: usize, c: &Cfg) -> (Cfg, usize) {
    let mut cur = c.clone();
    let mut steps = 0usize;
    for _ in 0..k {
        match step(mach, &cur) {
            None => break,
            Some(next) => {
                cur = next;
                steps += 1;
            }
        }
    }
    (cur, steps)
}

fn seq_machine(m1: Machine, m2: Machine, m2_start: usize) -> Machine {
    Rc::new(move |q, hd| {
        if q.is_multiple_of(2) {
            match m1(q / 2, hd) {
                Some((q_next, st)) => Some((2 * q_next, st)),
                None => Some((2 * m2_start + 1, Stmt::Write(hd))),
            }
        } else {
            m2(q / 2, hd).map(|(q_next, st)| (2 * q_next + 1, st))
        }
    })
}

fn clean_run_strict(p: &CleanTm0, x: &[bool]) -> (Vec<bool>, usize) {
    let (fin, steps) = run_clocked(&p.mach, (p.fuel)(x), &init_cfg(p.start, x));
    assert!(
        step(&p.mach, &fin).is_none(),
        "CleanTM0 machine failed to halt within declared fuel"
    );
    let out = decode_cfg(&fin);
    assert_eq!(
        fin,
        init_cfg(fin.q, &out),
        "CleanTM0 strict tape cleanliness violated"
    );
    (out, steps)
}

fn seq_clean_tm0(q: &CleanTm0, p: &CleanTm0) -> CleanTm0 {
    let p_clone = p.clone();
    let q_clone = q.clone();
    CleanTm0 {
        start: 2 * p.start,
        mach: seq_machine(Rc::clone(&p.mach), Rc::clone(&q.mach), q.start),
        fuel: Rc::new(move |x| {
            let (mid_out, _) = clean_run_strict(&p_clone, x);
            (p_clone.fuel)(x) + 1 + (q_clone.fuel)(&mid_out)
        }),
    }
}

#[derive(Clone)]
struct BlankCleanTm0 {
    start: usize,
    mach: Machine,
    fuel: FuelFn,
}

fn trim_trailing_blanks(cells: &[TmCell]) -> &[TmCell] {
    let end = cells
        .iter()
        .rposition(|c| c.is_some())
        .map_or(0, |idx| idx + 1);
    &cells[..end]
}

fn blank_eq(a: &[TmCell], b: &[TmCell]) -> bool {
    trim_trailing_blanks(a) == trim_trailing_blanks(b)
}

fn cfg_blank_eq(c1: &Cfg, c2: &Cfg) -> bool {
    c1.q == c2.q
        && c1.head == c2.head
        && blank_eq(&c1.left, &c2.left)
        && blank_eq(&c1.right, &c2.right)
}

fn tape_cells(c: &Cfg) -> usize {
    c.left.len() + c.right.len()
}

impl CleanTm0 {
    fn to_blank_clean(&self) -> BlankCleanTm0 {
        BlankCleanTm0 {
            start: self.start,
            mach: Rc::clone(&self.mach),
            fuel: Rc::clone(&self.fuel),
        }
    }
}

fn blank_clean_run(p: &BlankCleanTm0, x: &[bool]) -> (Vec<bool>, usize) {
    let (fin, steps) = run_clocked(&p.mach, (p.fuel)(x), &init_cfg(p.start, x));
    assert!(
        step(&p.mach, &fin).is_none(),
        "BlankCleanTm0 machine failed to halt within declared fuel"
    );
    let out = decode_cfg(&fin);
    assert!(
        cfg_blank_eq(&fin, &init_cfg(fin.q, &out)),
        "BlankCleanTm0 blank-equivalent tape cleanliness violated"
    );
    (out, steps)
}

fn seq_blank_clean_tm0(q: &BlankCleanTm0, p: &BlankCleanTm0) -> BlankCleanTm0 {
    let p_clone = p.clone();
    let q_clone = q.clone();
    BlankCleanTm0 {
        start: 2 * p.start,
        mach: seq_machine(Rc::clone(&p.mach), Rc::clone(&q.mach), q.start),
        fuel: Rc::new(move |x| {
            let (mid_out, _) = blank_clean_run(&p_clone, x);
            (p_clone.fuel)(x) + 1 + (q_clone.fuel)(&mid_out)
        }),
    }
}

fn all_true_mach() -> Machine {
    Rc::new(|q, hd| match (q, hd) {
        (0, None) => Some((9, Stmt::Write(Some(true)))),
        (0, Some(true)) => Some((1, Stmt::Write(None))),
        (0, Some(false)) => Some((3, Stmt::Write(None))),
        (1, _) => Some((2, Stmt::MoveRight)),
        (2, Some(true)) => Some((1, Stmt::Write(Some(true)))),
        (2, Some(false)) => Some((3, Stmt::Write(Some(true)))),
        (2, None) => Some((5, Stmt::MoveLeft)),
        (3, _) => Some((4, Stmt::MoveRight)),
        (4, Some(_)) => Some((3, Stmt::Write(Some(true)))),
        (4, None) => Some((6, Stmt::MoveLeft)),
        (5, Some(_)) => Some((7, Stmt::Write(None))),
        (5, None) => Some((9, Stmt::Write(Some(true)))),
        (7, _) => Some((5, Stmt::MoveLeft)),
        (6, Some(_)) => Some((8, Stmt::Write(None))),
        (6, None) => Some((9, Stmt::Write(Some(false)))),
        (8, _) => Some((6, Stmt::MoveLeft)),
        _ => None,
    })
}

fn all_true_blank_clean_tm0() -> BlankCleanTm0 {
    BlankCleanTm0 {
        start: 0,
        mach: all_true_mach(),
        fuel: Rc::new(|x| 4 * x.len() + 1),
    }
}

fn cfg_prefix_agree(k: usize, c1: &Cfg, c2: &Cfg) -> bool {
    c1.q == c2.q
        && c1.head == c2.head
        && c1.left == c2.left
        && c1.right.iter().take(k).eq(c2.right.iter().take(k))
}

fn id_clean_tm0() -> CleanTm0 {
    CleanTm0 {
        start: 0,
        mach: Rc::new(|_, _| None),
        fuel: Rc::new(|_| 0),
    }
}

fn flip_head_clean_tm0() -> CleanTm0 {
    CleanTm0 {
        start: 0,
        mach: Rc::new(|q, hd| {
            if q == 0 {
                hd.map(|b| (1, Stmt::Write(Some(!b))))
            } else {
                None
            }
        }),
        fuel: Rc::new(|_| 1),
    }
}

/// Strictly clean constant-budget machine that flips the head bit to `true` when non-empty.
fn set_head_true_clean_tm0() -> CleanTm0 {
    CleanTm0 {
        start: 0,
        mach: Rc::new(|q, hd| {
            if q == 0 {
                hd.map(|_| (1, Stmt::Write(Some(true))))
            } else {
                None
            }
        }),
        fuel: Rc::new(|_| 1),
    }
}

/// Strictly clean constant-budget 2-cell machine on inputs of length `>= 2` (`q=0 -> MoveRight ->
/// Write(!b) -> MoveLeft`), leaving `init_cfg` length & trailing cells intact.
fn shift_flip_clean_tm0() -> CleanTm0 {
    CleanTm0 {
        start: 0,
        mach: Rc::new(|q, hd| match q {
            0 => hd.map(|_| (1, Stmt::MoveRight)),
            1 => hd.map(|b| (2, Stmt::Write(Some(!b)))),
            2 => Some((3, Stmt::MoveLeft)),
            _ => None,
        }),
        fuel: Rc::new(|_| 3),
    }
}

fn strip_lean_comments(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut block_depth = 0usize;
    while i < chars.len() {
        if block_depth > 0 {
            if i + 1 < chars.len() && chars[i] == '/' && chars[i + 1] == '-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < chars.len() && chars[i] == '-' && chars[i + 1] == '/' {
                block_depth -= 1;
                i += 2;
            } else {
                if chars[i] == '\n' {
                    out.push('\n');
                }
                i += 1;
            }
        } else if i + 1 < chars.len() && chars[i] == '/' && chars[i + 1] == '-' {
            block_depth = 1;
            i += 2;
        } else if i + 1 < chars.len() && chars[i] == '-' && chars[i + 1] == '-' {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            if i < chars.len() {
                out.push('\n');
                i += 1;
            }
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out
}

fn is_lean_ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '\''
}

fn contains_lean_anchor(haystack: &str, needle: &str) -> bool {
    let mut offset = 0usize;
    while let Some(rel) = haystack[offset..].find(needle) {
        let start = offset + rel;
        let end = start + needle.len();
        let left_ok = haystack[..start]
            .chars()
            .next_back()
            .is_none_or(|c| !is_lean_ident_char(c));
        let right_ok = haystack[end..]
            .chars()
            .next()
            .is_none_or(|c| !is_lean_ident_char(c));
        if left_ok && right_ok {
            return true;
        }
        let step = haystack[start..].chars().next().map_or(1, char::len_utf8);
        offset = start + step;
    }
    false
}

fn has_forbidden_lean_axiom_or_unsafe(code: &str) -> bool {
    code.lines().any(|line| {
        let mut tokens = line.split_whitespace();
        let Some(first) = tokens.next() else {
            return false;
        };
        if matches!(first, "axiom" | "unsafe") {
            return true;
        }
        matches!(first, "private" | "protected" | "noncomputable")
            && matches!(tokens.next(), Some("axiom" | "unsafe"))
    })
}

fn all_bool_inputs(max_len: usize) -> Vec<Vec<bool>> {
    let mut all = Vec::new();
    for len in 0..=max_len {
        for mask in 0usize..(1usize << len) {
            let mut v = Vec::with_capacity(len);
            for bit in 0..len {
                v.push(((mask >> bit) & 1) == 1);
            }
            all.push(v);
        }
    }
    all
}

#[test]
fn tm0_cost_model_lean_anchors_present_and_clean() {
    let root = repo_root();
    let lean_src = std::fs::read_to_string(
        root.join("lean4/OmegaCodex/WitnessedPackageComposition.lean"),
    )
    .expect("read WitnessedPackageComposition.lean");
    let lean_code = strip_lean_comments(&lean_src);

    assert!(!contains_lean_anchor(&lean_code, "sorry"));
    assert!(!contains_lean_anchor(&lean_code, "admit"));
    assert!(!lean_code.contains("sorryAx"));
    assert!(!lean_code.contains("Classical.choice"));
    assert!(!lean_code.contains("Mathlib"));
    assert!(!has_forbidden_lean_axiom_or_unsafe(&lean_code));

    for anchor in [
        "abbrev TmCell",
        "def initCfg",
        "def decodeCfg",
        "def runClocked",
        "theorem decodeCfg_initCfg",
        "theorem step_countSome_le",
        "theorem runClocked_steps_le",
        "theorem runClocked_size_law",
        "structure CleanTM0",
        "def seqMachine",
        "def seqCleanTM0",
        "theorem seqCleanTM0_out",
        "theorem seqCleanTM0_steps",
        "def cleanTm0CostModel",
        "def idCleanTM0",
        "def flipHeadCleanTM0",
        "def allTrue",
        "theorem fnModel_allTrue_const_budget",
        "theorem tm0_no_const_budget_decides_allTrue",
    ] {
        assert!(
            contains_lean_anchor(&lean_code, anchor),
            "WitnessedPackageComposition.lean missing Part 9 anchor `{anchor}`"
        );
    }

    for anchor in [
        "def tapeCells",
        "theorem step_tapeCells_mono",
        "theorem runClocked_tapeCells_mono",
        "theorem cleanTM0_cannot_decide_allTrue",
        "theorem decodeCfg_congr",
        "theorem runClocked_congr",
        "structure BlankCleanTM0",
        "def CleanTM0.toBlankClean",
        "def blankCleanRun",
        "def seqBlankCleanTM0",
        "theorem seqBlankCleanTM0_out",
        "theorem seqBlankCleanTM0_steps",
        "def blankCleanTm0CostModel",
        "theorem blankCleanTm0_no_const_budget_decides_allTrue",
        "def allTrueMach",
        "def allTrueBlankCleanTM0",
        "theorem allTrueBlankCleanTM0_steps_nil",
        "theorem allTrueBlankCleanTM0_steps",
        "theorem allTrue_inP_blankCleanTm0",
        "structure PolySimulation",
        "def PolySimulation.refl",
        "def PolySimulation.trans",
        "theorem polyProg_of_polySimulation",
        "theorem inP_of_polySimulation",
        "theorem np_of_polySimulation",
        "def cleanToBlankPolySimulation",
        "theorem no_polySimulation_blankClean_to_clean",
        "structure StepOnlySimulation",
        "theorem no_stepOnlySimulation_fnModel_to_blankCleanTm0",
        "theorem batchedWithinClass_run_observe_eq",
        "theorem batchedWithinClass_behavioralEq_iff",
        "def ReachesEdited",
        "theorem batchedOutsideCone_run_eq",
        "theorem batchedOutsideCone_behavioralEq_iff",
    ] {
        assert!(
            contains_lean_anchor(&lean_code, anchor),
            "WitnessedPackageComposition.lean missing Part 10/11 anchor `{anchor}`"
        );
    }

    for anchor in [
        "abbrev WorkTape",
        "structure MultiCfg",
        "def initMultiCfg",
        "def MultiMachine",
        "def stepMulti",
        "def runMultiClocked",
        "def MultiCfgEq",
        "theorem runMultiClocked_congr",
        "theorem runMultiClocked_steps_le",
        "theorem runMultiClocked_size_law",
        "structure MultiTapeTM0",
        "def multiTapeRun",
        "def seqMultiMach",
        "def seqMultiTapeTM0",
        "theorem seqMultiTapeTM0_out",
        "theorem seqMultiTapeTM0_steps",
        "def multiTapeTm0CostModel",
        "theorem multiTape_no_const_budget_decides_allTrue",
        "theorem no_stepOnlySimulation_fnModel_to_multiTape",
        "def BlankCleanTM0.toMultiTape",
        "def blankCleanToMultiTapePolySimulation",
        "theorem allTrue_inP_multiTape",
        "def fstMultiMach",
        "def fstMultiTapeTM0",
        "theorem fstMultiTapeTM0_out",
        "theorem fstMultiTapeTM0_steps_le",
        "theorem fstMultiTapeTM0_poly",
        "def multiTapeProjection",
        "theorem multiTape_p_sub_np",
        "theorem multiTape_verifier_poly_in_x",
        "def ClosedCarrier",
        "theorem closedCarrier_run_active",
        "theorem closedCarrier_run_eq",
        "theorem closedCarrier_behavioralEq_iff",
        "def liftSumAction",
        "theorem sumLeftClosed_behavioralEq_iff",
        "theorem freshState_merges_into_existing_class",
    ] {
        assert!(
            contains_lean_anchor(&lean_code, anchor),
            "WitnessedPackageComposition.lean missing Part 12/13 anchor `{anchor}`"
        );
    }
}

#[test]
fn clocked_tm0_size_law_and_clean_sequencing_laws() {
    let inputs = all_bool_inputs(6);
    let machines: Vec<CleanTm0> = vec![
        id_clean_tm0(),
        flip_head_clean_tm0(),
        shift_flip_clean_tm0(),
    ];

    // 1. decodeCfg(initCfg(q0, w)) = w & single-step countSomeCfg growth <= 1.
    for x in &inputs {
        let init = init_cfg(3, x);
        assert_eq!(decode_cfg(&init), *x);
        assert_eq!(count_some_cfg(&init), x.len());
    }

    // 2. Fuel monotonicity once halted, step bound, and runClocked_size_law across fuels k = 0..=8.
    for m in &machines {
        for x in &inputs {
            let c0 = init_cfg(m.start, x);
            for k in 0..=8 {
                let (fin, steps) = run_clocked(&m.mach, k, &c0);
                assert!(steps <= k);
                let decoded_len = decode_cfg(&fin).len();
                assert!(
                    decoded_len <= steps + x.len(),
                    "size_law violated: decoded_len={decoded_len} > steps={steps} + |x|={}",
                    x.len()
                );
                if let Some(next) = step(&m.mach, &c0) {
                    assert!(count_some_cfg(&next) <= count_some_cfg(&c0) + 1);
                }
                if step(&m.mach, &fin).is_none() {
                    for k2 in steps..=10 {
                        assert_eq!(run_clocked(&m.mach, k2, &c0), (fin.clone(), steps));
                    }
                }
            }
        }
    }

    // 3. Exact CleanTM0 sequential composition laws (`comp_out` and `comp_cost` with kappa = 1).
    let comp_ff = seq_clean_tm0(&flip_head_clean_tm0(), &flip_head_clean_tm0());
    let comp_tf = seq_clean_tm0(&set_head_true_clean_tm0(), &flip_head_clean_tm0());
    let comp_id_f = seq_clean_tm0(&id_clean_tm0(), &flip_head_clean_tm0());
    let comp_sf = seq_clean_tm0(&shift_flip_clean_tm0(), &flip_head_clean_tm0());
    let comp_ids = seq_clean_tm0(&id_clean_tm0(), &shift_flip_clean_tm0());

    for (q, p, comp) in [
        (&flip_head_clean_tm0(), &flip_head_clean_tm0(), &comp_ff),
        (&set_head_true_clean_tm0(), &flip_head_clean_tm0(), &comp_tf),
        (&id_clean_tm0(), &flip_head_clean_tm0(), &comp_id_f),
    ] {
        for x in &inputs {
            let (out_p, steps_p) = clean_run_strict(p, x);
            let (out_q, steps_q) = clean_run_strict(q, &out_p);
            let (out_comp, steps_comp) = clean_run_strict(comp, x);
            assert_eq!(out_comp, out_q, "seqCleanTM0_out failed on x={x:?}");
            assert_eq!(
                steps_comp,
                steps_p + 1 + steps_q,
                "seqCleanTM0_steps failed on x={x:?}"
            );
            assert!(out_comp.len() <= steps_comp + x.len());
        }
    }

    for (q, p, comp) in [
        (&shift_flip_clean_tm0(), &flip_head_clean_tm0(), &comp_sf),
        (&id_clean_tm0(), &shift_flip_clean_tm0(), &comp_ids),
    ] {
        for x in inputs.iter().filter(|x| x.len() >= 2) {
            let (out_p, steps_p) = clean_run_strict(p, x);
            let (out_q, steps_q) = clean_run_strict(q, &out_p);
            let (out_comp, steps_comp) = clean_run_strict(comp, x);
            assert_eq!(out_comp, out_q, "seqCleanTM0_out failed on x={x:?}");
            assert_eq!(
                steps_comp,
                steps_p + 1 + steps_q,
                "seqCleanTM0_steps failed on x={x:?}"
            );
            assert!(out_comp.len() <= steps_comp + x.len());
        }
    }
}

#[test]
fn tm0_prefix_locality_separates_from_fn_model() {
    // 1. Verify prefix-agreement locality on bounded CleanTM0 machines across budgets C in 0..=6:
    // inputs x1 = true^{C+2} and x2 = true^{C+2} ++ [false] initially share (C+1) right cells
    // and therefore yield identical decoded outputs for any machine halting within <= C steps.
    let bounded_candidates: Vec<CleanTm0> = vec![
        id_clean_tm0(),
        flip_head_clean_tm0(),
        set_head_true_clean_tm0(),
        shift_flip_clean_tm0(),
        seq_clean_tm0(&shift_flip_clean_tm0(), &flip_head_clean_tm0()),
    ];

    for c_budget in 0..=6usize {
        let x1 = vec![true; c_budget + 2];
        let mut x2 = vec![true; c_budget + 2];
        x2.push(false);
        assert!(x1.iter().all(|&b| b));
        assert!(!x2.iter().all(|&b| b));

        for p in &bounded_candidates {
            let (out1, steps1) = clean_run_strict(p, &x1);
            let (out2, steps2) = clean_run_strict(p, &x2);
            let c1 = init_cfg(p.start, &x1);
            let c2 = init_cfg(p.start, &x2);
            assert!(cfg_prefix_agree(c_budget + 1, &c1, &c2));

            let (fin1, _) = run_clocked(&p.mach, (p.fuel)(&x1), &c1);
            let (fin2, _) = run_clocked(&p.mach, (p.fuel)(&x2), &c2);
            if steps1 <= c_budget {
                assert!(cfg_prefix_agree(1, &fin1, &fin2));
                assert_eq!(steps1, steps2);
                // Cannot simultaneously return [true] on x1 and != [true] on x2.
                assert!(!(out1 == vec![true] && out2 != vec![true]));
            }
        }
    }

    // 2. Real linear-scan `all_true` TM0 decider:
    // Rewrites index 0 to None sentinel, scans right across x marking visited cells with Some(true)
    // breadcrumbs until hitting right None, rewinds left erasing breadcrumbs until hitting index-0
    // None, and writes final Some(all_true) at left == [] (BlankEq to initCfg q [all_true]).
    let all_true_mach = all_true_mach();

    // Test across all 2^0 + ... + 2^6 = 127 Boolean words (`x` length 0..=6).
    let inputs = all_bool_inputs(6);
    assert_eq!(inputs.len(), 127);

    let fn_model_steps = |_x: &[bool]| -> usize { 1 };
    let mut max_tm0_steps = 0usize;

    for x in &inputs {
        let fuel = 4 * x.len() + 2;
        let (fin, steps) = run_clocked(&all_true_mach, fuel, &init_cfg(0, x));
        assert!(step(&all_true_mach, &fin).is_none(), "linear scan failed to halt on x={x:?}");
        assert!(fin.left.is_empty(), "did not return head to left boundary on x={x:?}");
        assert!(
            fin.right.iter().all(|c| c.is_none()),
            "trailing right cells not blanked on x={x:?}"
        );
        let expected = x.iter().all(|&b| b);
        assert_eq!(decode_cfg(&fin), vec![expected]);
        if !x.is_empty() {
            assert_eq!(steps, 4 * x.len());
            assert!(steps > fn_model_steps(x));
        }
        max_tm0_steps = max_tm0_steps.max(steps);
    }
    assert_eq!(max_tm0_steps, 24);
}

#[test]
fn unclocked_right_runner_bounded_by_fuel_and_size_law() {
    // Mirrors `TuringRewriting.runner`: always moves right, never halts, yet every clocked trace
    // satisfies `steps == k`, `count_some_cfg <= |x|`, and `decode_cfg.len() <= steps + |x|`.
    let runner_mach: Machine = Rc::new(|_, _| Some((0, Stmt::MoveRight)));

    for len in 0..=8usize {
        let x = vec![true; len];
        let c0 = init_cfg(0, &x);
        for k in 0..=32usize {
            let (fin, steps) = run_clocked(&runner_mach, k, &c0);
            assert_eq!(steps, k);
            assert!(
                step(&runner_mach, &fin).is_some(),
                "runner must remain non-halting at k={k}"
            );
            assert!(count_some_cfg(&fin) <= x.len());
            assert!(decode_cfg(&fin).len() <= steps + x.len());
        }
    }
}

#[test]
fn strict_clean_tape_monotonicity_and_blank_clean_composition() {
    let inputs = all_bool_inputs(6);
    assert_eq!(inputs.len(), 127);

    // 1. Step-by-step `tape_cells` monotonicity across strict/blank-clean/non-halting machines.
    let runner_mach: Machine = Rc::new(|_, _| Some((0, Stmt::MoveRight)));
    let flip = flip_head_clean_tm0();
    let shift_flip = shift_flip_clean_tm0();
    let all_true_prog = all_true_blank_clean_tm0();
    let sample_machs: [(&Machine, usize); 4] = [
        (&all_true_prog.mach, 0),
        (&flip.mach, flip.start),
        (&shift_flip.mach, shift_flip.start),
        (&runner_mach, 0),
    ];
    for (mach, start) in sample_machs {
        for x in &inputs {
            let mut cur = init_cfg(start, x);
            for _ in 0..=4 * x.len() + 2 {
                let prev_cells = tape_cells(&cur);
                if let Some(next) = step(mach, &cur) {
                    assert!(
                        tape_cells(&next) >= prev_cells,
                        "step_tapeCells_mono failed: prev={prev_cells} next={}",
                        tape_cells(&next)
                    );
                    cur = next;
                } else {
                    break;
                }
            }
        }
    }

    // 2. Concrete strict `CleanTM0` obstruction witness on `[true, true]` vs `BlankCleanTM0`:
    // Starting with `tape_cells == 1` (`[Some(true)]` on `right`), any halting strict `CleanTM0`
    // output `[true]` would need `tape_cells == 0` (`right == []`), conflicting with monotonicity.
    let x_two = [true, true];
    let c0_two = init_cfg(all_true_prog.start, &x_two);
    assert_eq!(tape_cells(&c0_two), 1);
    let (fin_two, steps_two) = run_clocked(&all_true_prog.mach, (all_true_prog.fuel)(&x_two), &c0_two);
    assert!(step(&all_true_prog.mach, &fin_two).is_none());
    assert_eq!(steps_two, 8);
    assert_eq!(tape_cells(&fin_two), 2);
    assert_eq!(decode_cfg(&fin_two), vec![true]);
    assert!(cfg_blank_eq(&fin_two, &init_cfg(fin_two.q, &[true])));
    assert_ne!(
        fin_two,
        init_cfg(fin_two.q, &[true]),
        "allTrueMach leaves trailing None cells so strict Cfg equality does not hold"
    );

    // 3. `allTrueBlankCleanTM0` exact step laws and `seqBlankCleanTM0` composition over all 127 words.
    let flip_bc = flip.to_blank_clean();
    let set_true_bc = set_head_true_clean_tm0().to_blank_clean();
    let shift_flip_bc = shift_flip.to_blank_clean();
    let composed_flip_after = seq_blank_clean_tm0(&flip_bc, &all_true_prog);
    let composed_set_true_after = seq_blank_clean_tm0(&set_true_bc, &all_true_prog);
    let composed_alltrue_after_flip = seq_blank_clean_tm0(&all_true_prog, &flip_bc);
    let composed_alltrue_after_shift = seq_blank_clean_tm0(&all_true_prog, &shift_flip_bc);

    for x in &inputs {
        let expected_all_true = vec![x.iter().all(|&b| b)];
        let (out, steps) = blank_clean_run(&all_true_prog, x);
        assert_eq!(out, expected_all_true);
        if x.is_empty() {
            assert_eq!(steps, 1);
        } else {
            assert_eq!(steps, 4 * x.len());
        }
        assert!(steps <= 4 * (x.len() + 1));

        // Verify `decodeCfg_congr` and `runClocked_congr` under trailing `None` padding.
        let base_cfg = init_cfg(all_true_prog.start, x);
        for pad in 0..=4usize {
            let mut padded = base_cfg.clone();
            padded.left.extend(std::iter::repeat_n(None, pad));
            padded.right.extend(std::iter::repeat_n(None, pad));
            assert!(cfg_blank_eq(&base_cfg, &padded));
            assert_eq!(decode_cfg(&base_cfg), decode_cfg(&padded));

            let (fin_base, s_base) = run_clocked(&all_true_prog.mach, (all_true_prog.fuel)(x), &base_cfg);
            let (fin_pad, s_pad) = run_clocked(&all_true_prog.mach, (all_true_prog.fuel)(x), &padded);
            assert_eq!(s_base, s_pad);
            assert!(cfg_blank_eq(&fin_base, &fin_pad));
            assert_eq!(decode_cfg(&fin_base), decode_cfg(&fin_pad));
        }

        // Verify sequential composition laws: output preservation and exact `steps1 + 1 + steps2`.
        let (mid_out, mid_steps) = blank_clean_run(&all_true_prog, x);
        let (flip_out, flip_steps) = blank_clean_run(&flip_bc, &mid_out);
        let (c1_out, c1_steps) = blank_clean_run(&composed_flip_after, x);
        assert_eq!(c1_out, flip_out);
        assert_eq!(c1_steps, mid_steps + 1 + flip_steps);

        let (st_out, st_steps) = blank_clean_run(&set_true_bc, &mid_out);
        let (c2_out, c2_steps) = blank_clean_run(&composed_set_true_after, x);
        assert_eq!(c2_out, st_out);
        assert_eq!(c2_steps, mid_steps + 1 + st_steps);

        let (f_out, f_steps) = blank_clean_run(&flip_bc, x);
        let (a_out, a_steps) = blank_clean_run(&all_true_prog, &f_out);
        let (c3_out, c3_steps) = blank_clean_run(&composed_alltrue_after_flip, x);
        assert_eq!(c3_out, a_out);
        assert_eq!(c3_steps, f_steps + 1 + a_steps);

        if x.len() >= 2 {
            let (sf_out, sf_steps) = blank_clean_run(&shift_flip_bc, x);
            let (a2_out, a2_steps) = blank_clean_run(&all_true_prog, &sf_out);
            let (c4_out, c4_steps) = blank_clean_run(&composed_alltrue_after_shift, x);
            assert_eq!(c4_out, a2_out);
            assert_eq!(c4_steps, sf_steps + 1 + a2_steps);
        }
    }
}

#[test]
fn poly_simulation_embed_and_step_only_separation() {
    let inputs = all_bool_inputs(6);
    let global_strict_progs = [
        ("id", id_clean_tm0()),
        ("flip_head", flip_head_clean_tm0()),
        ("set_head_true", set_head_true_clean_tm0()),
    ];

    // 1. `cleanToBlankPolySimulation` witness: exact embedding with `c = 1, k = 1` overhead.
    for (name, p) in &global_strict_progs {
        let p_bc = p.to_blank_clean();
        for x in &inputs {
            let (out_s, steps_s) = clean_run_strict(p, x);
            let (out_b, steps_b) = blank_clean_run(&p_bc, x);
            assert_eq!(out_b, out_s, "{name} output mismatch on x={x:?}");
            assert_eq!(steps_b, steps_s, "{name} steps mismatch on x={x:?}");
            assert!(steps_b <= steps_s + x.len() + 1);
        }
    }
    let shift_flip = shift_flip_clean_tm0();
    let shift_flip_bc = shift_flip.to_blank_clean();
    for x in inputs.iter().filter(|x| x.len() >= 2) {
        let (out_s, steps_s) = clean_run_strict(&shift_flip, x);
        let (out_b, steps_b) = blank_clean_run(&shift_flip_bc, x);
        assert_eq!(out_b, out_s);
        assert_eq!(steps_b, steps_s);
        assert!(steps_b <= steps_s + x.len() + 1);
    }

    // 2. Contrast `PolySimulation` (has `+ |x| + 1`) vs `StepOnlySimulation` (lacks `|x|`):
    // `allTrueBlankCleanTM0` satisfies `steps <= 4 * (1 + |x| + 1)` relative to `fnModel` (1 step),
    // yet no constant budget `C <= 24` can hold for `BlankCleanTM0` (matching
    // `blankCleanTm0_no_const_budget_decides_allTrue`).
    let all_true_prog = all_true_blank_clean_tm0();
    for x in &inputs {
        let (out, steps) = blank_clean_run(&all_true_prog, x);
        assert_eq!(out, vec![x.iter().all(|&b| b)]);
        let fn_steps = 1usize;
        assert!(
            steps <= 4 * (fn_steps + x.len() + 1),
            "PolySimulation linear-scan bound violated at x={x:?}: steps={steps}"
        );
    }

    // Adversarially refute candidate constant budgets `C in 0..=8` on `all_true_prog`:
    // Any prefix-local TM0 program running in `<= C` steps agrees on `x1 = true^(C+2)` and
    // `x2 = true^(C+2) ++ [false]`, whereas a true decider must use `> C` steps.
    for budget_c in 0..=8usize {
        let n = budget_c + 2;
        let x1 = vec![true; n];
        let mut x2 = vec![true; n];
        x2.push(false);
        let (out1, steps1) = blank_clean_run(&all_true_prog, &x1);
        let (out2, steps2) = blank_clean_run(&all_true_prog, &x2);
        assert_eq!(out1, vec![true]);
        assert_eq!(out2, vec![false]);
        assert_eq!(steps1, 4 * n);
        assert_eq!(steps2, 4 * (n + 1));
        assert!(steps1 > budget_c && steps2 > budget_c);
        assert!(steps1 > 2usize.saturating_pow(1).max(budget_c));
    }
}

type WorkTape = Cfg;

#[derive(Clone, Debug, PartialEq, Eq)]
struct MultiCfg {
    q: usize,
    io: WorkTape,
    work: Vec<WorkTape>,
}

type MultiMachine = Rc<dyn Fn(usize, TmCell, &[TmCell]) -> Option<(usize, Option<Stmt>, Vec<Option<Stmt>>)>>;

#[derive(Clone)]
struct MultiTapeTm0 {
    num_work: usize,
    start: usize,
    mach: MultiMachine,
    fuel: FuelFn,
}

fn empty_work_tape() -> WorkTape {
    Cfg {
        q: 0,
        head: None,
        left: Vec::new(),
        right: Vec::new(),
    }
}

fn init_multi_cfg(num_work: usize, q0: usize, x: &[bool]) -> MultiCfg {
    MultiCfg {
        q: q0,
        io: init_cfg(0, x),
        work: vec![empty_work_tape(); num_work],
    }
}

fn apply_tape_op(op: Option<Stmt>, tape: &WorkTape) -> WorkTape {
    match op {
        None => tape.clone(),
        Some(stmt) => {
            let single: Machine = Rc::new(move |_, _| Some((0, stmt)));
            step(&single, tape).unwrap_or_else(|| tape.clone())
        }
    }
}

fn step_multi(mach: &MultiMachine, cfg: &MultiCfg) -> Option<MultiCfg> {
    let wh: Vec<TmCell> = cfg.work.iter().map(|w| w.head).collect();
    let (q_next, io_op, work_ops) = mach(cfg.q, cfg.io.head, &wh)?;
    assert_eq!(work_ops.len(), cfg.work.len());
    let next_io = apply_tape_op(io_op, &cfg.io);
    let next_work = cfg
        .work
        .iter()
        .zip(work_ops.iter())
        .map(|(w, op)| apply_tape_op(*op, w))
        .collect();
    Some(MultiCfg {
        q: q_next,
        io: next_io,
        work: next_work,
    })
}

fn run_multi_clocked(mach: &MultiMachine, fuel: usize, init: &MultiCfg) -> (MultiCfg, usize) {
    let mut cur = init.clone();
    let mut steps = 0usize;
    for _ in 0..fuel {
        match step_multi(mach, &cur) {
            None => break,
            Some(next) => {
                cur = next;
                steps += 1;
            }
        }
    }
    (cur, steps)
}

fn multi_cfg_eq(a: &MultiCfg, b: &MultiCfg) -> bool {
    a.q == b.q
        && a.work.len() == b.work.len()
        && cfg_blank_eq(&a.io, &b.io)
        && a.work
            .iter()
            .zip(b.work.iter())
            .all(|(wa, wb)| cfg_blank_eq(wa, wb))
}

fn multi_cfg_prefix_agree(n: usize, a: &MultiCfg, b: &MultiCfg) -> bool {
    a.q == b.q && a.work.len() == b.work.len() && cfg_prefix_agree(n, &a.io, &b.io) && a.work == b.work
}

fn multi_tape_run(p: &MultiTapeTm0, x: &[bool]) -> (Vec<bool>, usize) {
    let (fin, steps) = run_multi_clocked(&p.mach, (p.fuel)(x), &init_multi_cfg(p.num_work, p.start, x));
    assert!(
        step_multi(&p.mach, &fin).is_none(),
        "MultiTapeTm0 failed to halt within declared fuel"
    );
    let out = decode_cfg(&fin.io);
    assert!(
        cfg_blank_eq(&fin.io, &init_cfg(fin.io.q, &out)),
        "MultiTapeTm0 blank-equivalent io tape cleanliness violated"
    );
    (out, steps)
}

fn seq_multi_mach(m1: MultiMachine, w1: usize, m2: MultiMachine, w2: usize, m2_start: usize) -> MultiMachine {
    Rc::new(move |q, io_hd, wh| {
        assert_eq!(wh.len(), w1 + w2);
        if q.is_multiple_of(2) {
            match m1(q / 2, io_hd, &wh[..w1]) {
                Some((q_next, io_op, w_ops)) => {
                    let mut full_ops = vec![None; w1 + w2];
                    full_ops[..w1].copy_from_slice(&w_ops);
                    Some((2 * q_next, io_op, full_ops))
                }
                None => Some((2 * m2_start + 1, None, vec![None; w1 + w2])),
            }
        } else {
            m2(q / 2, io_hd, &wh[w1..]).map(|(q_next, io_op, w_ops)| {
                let mut full_ops = vec![None; w1 + w2];
                full_ops[w1..].copy_from_slice(&w_ops);
                (2 * q_next + 1, io_op, full_ops)
            })
        }
    })
}

fn seq_multi_tape_tm0(q: &MultiTapeTm0, p: &MultiTapeTm0) -> MultiTapeTm0 {
    let p_clone = p.clone();
    let q_clone = q.clone();
    MultiTapeTm0 {
        num_work: p.num_work + q.num_work,
        start: 2 * p.start,
        mach: seq_multi_mach(
            Rc::clone(&p.mach),
            p.num_work,
            Rc::clone(&q.mach),
            q.num_work,
            q.start,
        ),
        fuel: Rc::new(move |x| {
            let (mid_out, _) = multi_tape_run(&p_clone, x);
            (p_clone.fuel)(x) + 1 + (q_clone.fuel)(&mid_out)
        }),
    }
}

fn blank_clean_to_multi(p: &BlankCleanTm0) -> MultiTapeTm0 {
    let mach = Rc::clone(&p.mach);
    MultiTapeTm0 {
        num_work: 0,
        start: p.start,
        mach: Rc::new(move |q, io_hd, wh| {
            assert!(wh.is_empty());
            mach(q, io_hd).map(|(q_next, stmt)| (q_next, Some(stmt), Vec::new()))
        }),
        fuel: Rc::clone(&p.fuel),
    }
}

fn dbl(x: &[bool]) -> Vec<bool> {
    let mut out = Vec::with_capacity(2 * x.len());
    for &b in x {
        out.push(b);
        out.push(b);
    }
    out
}

fn tpair(x: &[bool], y: &[bool]) -> Vec<bool> {
    let mut out = dbl(x);
    out.push(true);
    out.push(false);
    out.extend_from_slice(y);
    out
}

fn dec_tpair_word(w: &[bool]) -> (Vec<bool>, Vec<bool>) {
    if w.len() >= 2 && w[0] == w[1] {
        let (fst, snd) = dec_tpair_word(&w[2..]);
        let mut out = Vec::with_capacity(fst.len() + 1);
        out.push(w[0]);
        out.extend(fst);
        (out, snd)
    } else if w.len() >= 2 {
        (Vec::new(), w[2..].to_vec())
    } else {
        (Vec::new(), Vec::new())
    }
}

fn fst_multi_mach() -> MultiMachine {
    Rc::new(|q, io_hd, wh| {
        let w0_hd = wh[0];
        match q {
            0 => match io_hd {
                Some(false) => Some((1, Some(Stmt::Write(None)), vec![None])),
                Some(true) => Some((2, Some(Stmt::Write(None)), vec![None])),
                None => Some((6, None, vec![Some(Stmt::MoveLeft)])),
            },
            1 => Some((3, Some(Stmt::MoveRight), vec![None])),
            2 => Some((4, Some(Stmt::MoveRight), vec![None])),
            3 => match io_hd {
                Some(false) => Some((
                    5,
                    Some(Stmt::Write(None)),
                    vec![Some(Stmt::Write(Some(false)))],
                )),
                Some(true) => Some((7, Some(Stmt::Write(None)), vec![None])),
                None => Some((6, None, vec![Some(Stmt::MoveLeft)])),
            },
            4 => match io_hd {
                Some(true) => Some((
                    5,
                    Some(Stmt::Write(None)),
                    vec![Some(Stmt::Write(Some(true)))],
                )),
                Some(false) => Some((7, Some(Stmt::Write(None)), vec![None])),
                None => Some((6, None, vec![Some(Stmt::MoveLeft)])),
            },
            5 => Some((0, Some(Stmt::MoveRight), vec![Some(Stmt::MoveRight)])),
            6 => w0_hd.map(|b| (9, Some(Stmt::Write(Some(b))), vec![Some(Stmt::MoveLeft)])),
            7 => Some((8, Some(Stmt::MoveRight), vec![None])),
            8 => match io_hd {
                Some(_) => Some((7, Some(Stmt::Write(None)), vec![None])),
                None => Some((6, None, vec![Some(Stmt::MoveLeft)])),
            },
            9 => w0_hd.map(|_| (6, Some(Stmt::MoveLeft), vec![None])),
            _ => None,
        }
    })
}

fn fst_multi_tape_tm0() -> MultiTapeTm0 {
    MultiTapeTm0 {
        num_work: 1,
        start: 0,
        mach: fst_multi_mach(),
        fuel: Rc::new(|w| 3 * w.len() + 2),
    }
}

#[test]
fn multi_tape_tm0_cost_model_and_linear_tpair_projection() {
    // 1. Check `fst_multi_tape_tm0` on all 255 binary words of length `<= 7`:
    // matches `(dec_tpair_word w).0` and respects `steps <= 3 * |w| + 2`.
    let words_le7 = all_bool_inputs(7);
    assert_eq!(words_le7.len(), 255);
    let fst_prog = fst_multi_tape_tm0();

    for w in &words_le7 {
        let (out, steps) = multi_tape_run(&fst_prog, w);
        let expected_fst = dec_tpair_word(w).0;
        assert_eq!(
            out, expected_fst,
            "fst_multi_tape_tm0 output mismatch on w={w:?}"
        );
        assert!(
            steps <= 3 * w.len() + 2,
            "fst_multi_tape_tm0 linear bound violated on w={w:?}: steps={steps}"
        );

        // Verify blank-padding congruence (`MultiCfgEq`) & size law for a 1-work-tape run.
        let mut padded_cfg = init_multi_cfg(1, fst_prog.start, w);
        padded_cfg.io.left.push(None);
        padded_cfg.io.right.push(None);
        padded_cfg.work[0].left.push(None);
        let base_cfg = init_multi_cfg(1, fst_prog.start, w);
        let fuel = (fst_prog.fuel)(w);
        let (fin_base, s_base) = run_multi_clocked(&fst_prog.mach, fuel, &base_cfg);
        let (fin_pad, s_pad) = run_multi_clocked(&fst_prog.mach, fuel, &padded_cfg);
        assert_eq!(s_base, s_pad);
        assert!(s_base <= fuel);
        assert!(multi_cfg_eq(&fin_base, &fin_pad));
        assert!(out.len() <= w.len() + s_base);
    }

    // 2. Check `tpair`, `Projection` (`fst(tpair x y) = x`), and `P <= NP` polynomial verifier
    // composition `seq_multi_tape_tm0(&all_true_multi, &fst_prog)` on all 961 pairs `|x|, |y| <= 4`.
    let words_le4 = all_bool_inputs(4);
    assert_eq!(words_le4.len(), 31);
    let all_true_multi = blank_clean_to_multi(&all_true_blank_clean_tm0());
    let composed_verifier = seq_multi_tape_tm0(&all_true_multi, &fst_prog);
    let mut pair_count = 0usize;

    for x in &words_le4 {
        for y in &words_le4 {
            pair_count += 1;
            let w = tpair(x, y);
            let (proj_out, proj_steps) = multi_tape_run(&fst_prog, &w);
            assert_eq!(proj_out, *x, "Projection property failed for x={x:?}, y={y:?}");
            assert!(proj_steps <= 3 * w.len() + 2);

            let (ver_out, ver_steps) = multi_tape_run(&composed_verifier, &w);
            let (at_out, at_steps) = multi_tape_run(&all_true_multi, x);
            assert_eq!(ver_out, at_out);
            assert_eq!(ver_out, vec![x.iter().all(|&b| b)]);
            assert_eq!(ver_steps, proj_steps + 1 + at_steps);
            assert!(ver_steps <= 7 * w.len() + 4);
        }
    }
    assert_eq!(pair_count, 961);

    // 3. Check `blank_clean_to_multi` PolySimulation (`overhead c=1, k=1`, 0 extra steps) and
    // arbitrary `k in 1..=3` prefix-locality separation against `fnModel` on `allTrue`.
    for (name, p) in [
        ("id", id_clean_tm0().to_blank_clean()),
        ("flip_head", flip_head_clean_tm0().to_blank_clean()),
        ("set_head_true", set_head_true_clean_tm0().to_blank_clean()),
    ] {
        let mp = blank_clean_to_multi(&p);
        for x in &words_le4 {
            let (out_b, steps_b) = blank_clean_run(&p, x);
            let (out_m, steps_m) = multi_tape_run(&mp, x);
            assert_eq!(out_m, out_b, "blank_clean_to_multi mismatch on {name}");
            assert_eq!(steps_m, steps_b, "blank_clean_to_multi step mismatch on {name}");
        }
    }

    for k in 1usize..=3 {
        let local_mach: MultiMachine = Rc::new(move |q, io_hd, wh| {
            assert_eq!(wh.len(), k);
            if q == 0 {
                let mut ops = vec![None; k];
                ops[0] = Some(Stmt::Write(Some(true)));
                Some((1, Some(Stmt::MoveRight), ops))
            } else if q <= 4 {
                let mut ops = vec![None; k];
                ops[k - 1] = Some(Stmt::MoveRight);
                Some((q + 1, io_hd.map(|_| Stmt::MoveRight), ops))
            } else {
                None
            }
        });

        for c in 0usize..=6 {
            let n = c + 2;
            let x1 = vec![true; n];
            let mut x2 = vec![true; n];
            x2.push(false);
            let init1 = init_multi_cfg(k, 0, &x1);
            let init2 = init_multi_cfg(k, 0, &x2);
            assert!(multi_cfg_prefix_agree(c + 1, &init1, &init2));

            let (fin1, _) = run_multi_clocked(&local_mach, c, &init1);
            let (fin2, _) = run_multi_clocked(&local_mach, c, &init2);
            assert!(multi_cfg_prefix_agree(1, &fin1, &fin2));
            assert_eq!(fin1.io.head, fin2.io.head);

            // Any genuine decider (such as `all_true_multi`) must run `> c` steps on `x1, x2`.
            let (out1, s1) = multi_tape_run(&all_true_multi, &x1);
            let (out2, s2) = multi_tape_run(&all_true_multi, &x2);
            assert_eq!(out1, vec![true]);
            assert_eq!(out2, vec![false]);
            assert!(s1 > c && s2 > c);
        }
    }
}
