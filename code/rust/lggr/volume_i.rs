//! Independent finite oracle for Volume I's Boolean/count claims.
//! No weights, rates on empty samples, evaluator adequacy or deployment claim.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Verdict {
    pub first: bool,
    pub second: bool,
    pub global: bool,
}

impl Verdict {
    /// Codes 0..8 list (false,false,false) through (true,true,true).
    pub fn from_code(code: u8) -> Self {
        assert!(code < 8);
        Self {
            first: code & 4 != 0,
            second: code & 2 != 0,
            global: code & 1 != 0,
        }
    }
    pub fn local(self) -> bool {
        self.first && self.second
    }
    pub fn defect(self) -> i64 {
        i64::from(self.global) - i64::from(self.local())
    }
    pub fn diagnostic_class(self) -> u8 {
        2 * u8::from(self.local()) + u8::from(self.global)
    }
}

/// Count the four absolute-verdict classes first, independently of Lean's
/// recursive per-predicate counters; derive the signed/unsigned summaries.
pub fn summary(sample: &[Verdict]) -> [i64; 9] {
    let mut cells = [0_i64; 4];
    for &t in sample {
        cells[t.diagnostic_class() as usize] += 1;
    }
    let [rr, rg, gr, gg] = cells;
    [
        sample.len() as i64,
        gr + gg,
        rg + gg,
        gr,
        rg,
        rr + gg,
        gr + rg,
        rg - gr,
        rr,
    ]
}

pub fn samples(length: usize) -> Vec<Vec<Verdict>> {
    if length == 0 {
        return vec![vec![]];
    }
    samples(length - 1)
        .into_iter()
        .flat_map(|tail| {
            (0..8).map(move |code| {
                let mut row = vec![Verdict::from_code(code)];
                row.extend_from_slice(&tail);
                row
            })
        })
        .collect()
}

/// Matches the audit's ordered Lean evaluation, including the empty sample.
pub fn lean_comparison_csv() -> String {
    (0..=3)
        .flat_map(samples)
        .map(|s| {
            summary(&s)
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(",")
        })
        .collect::<Vec<_>>()
        .join("\n")
        + "\n"
}

pub fn five_trace_sample() -> Vec<Verdict> {
    [7, 6, 6, 4, 2]
        .into_iter()
        .map(Verdict::from_code)
        .collect()
}
