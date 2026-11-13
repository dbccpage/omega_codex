//! DER-185. Shannon circuit counting: fewer NAND circuits than truth tables leaves a
//! function uncomputed.
//!
//! Lean module mirrored: `Computation.CircuitCounting`
//! (`lean4/Computation/CircuitCounting.lean`): `bitLists`, `tables`, `Circuit`, `gatesOK`,
//! `WF`, `runGates`, `evalL`, `tableOf`, `pad`, `pad_to_exact`, `gateCount`, `circuitCount`,
//! `length_circuits`, `circuitCount_le`, `shannon_counting`, `count_4_2`, `bound_4_2`,
//! `count_4_3`, `count_5_5`, `four_input_needs_three`, `xor_no_one_gate`,
//! `all_one_input_tables_computed`, `counting_conclusion_fails_1_3`, `no_wf_zero`.
//!
//! Legacy source: new, no legacy source (the Lean module is itself a new derivation of the
//! counting argument of Shannon 1949; no legacy Lean or Rust).
//!
//! Lower bound (task, comparison class, cost measure). Task: compute a given `n`-input
//! Boolean function on every input. Comparison class: NAND straight-line circuits on `n`
//! inputs with at most `s` gates and a declared output wire (ordered gate pairs, `a = b`
//! allowed, no constant wires). Cost measure: gate count. If `circuitCount n s < 2^(2^n)`
//! some truth table has no circuit in the class.
//!
//! A mechanised mirror on finite instances (counts, explicit enumeration at small `n`,
//! `s`), not a proof of the counting statement for every `n`, `s`.

use std::collections::BTreeSet;

/// Lean `Circuit`: gates as wire pairs and a declared output wire.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Circuit {
    pub gates: Vec<(usize, usize)>,
    pub out: usize,
}

/// Lean `bitLists k`: all Bool lists of length `k` in the Lean enumeration order
/// (first entry is the most significant choice, `false` before `true`).
pub fn bit_lists(k: usize) -> Vec<Vec<bool>> {
    (0..(1usize << k))
        .map(|v| (0..k).map(|i| (v >> (k - 1 - i)) & 1 == 1).collect())
        .collect()
}

/// Lean `WF n s c`.
pub fn wf(n: usize, s: usize, c: &Circuit) -> bool {
    c.gates.len() == s
        && c.out < n + s
        && c.gates.iter().enumerate().all(|(i, &(a, b))| a < n + i && b < n + i)
}

/// Lean `evalL c x` (out-of-range wires read `false`, as `getD`).
pub fn eval_l(c: &Circuit, x: &[bool]) -> bool {
    let mut w = x.to_vec();
    for &(a, b) in &c.gates {
        let va = w.get(a).copied().unwrap_or(false);
        let vb = w.get(b).copied().unwrap_or(false);
        w.push(!(va && vb));
    }
    w.get(c.out).copied().unwrap_or(false)
}

/// Lean `tableOf n c`.
pub fn table_of(n: usize, c: &Circuit) -> Vec<bool> {
    bit_lists(n).iter().map(|x| eval_l(c, x)).collect()
}

/// Lean `pad m c`.
pub fn pad(m: usize, c: &Circuit) -> Circuit {
    let mut gates = c.gates.clone();
    gates.extend(std::iter::repeat((0, 0)).take(m));
    Circuit { gates, out: c.out }
}

/// Lean `gateCount k s = k^2 (k+1)^2 ... (k+s-1)^2`.
/// Exact in `u128` with checked multiplication (panics on overflow rather than wrap).
pub fn gate_count(k: u64, s: u64) -> u128 {
    (0..s).fold(1u128, |acc, i| {
        let f = u128::from(k + i);
        acc.checked_mul(f).and_then(|v| v.checked_mul(f)).expect("gate_count overflow")
    })
}

/// Lean `circuitCount n s = gateCount n s * (n + s)`.
pub fn circuit_count(n: u64, s: u64) -> u128 {
    gate_count(n, s).checked_mul(u128::from(n + s)).expect("circuit_count overflow")
}

/// `2^(2^n)`: the number of truth tables (Lean `length_tables`).
/// Defined here for `n <= 6` (the value must fit `u128`).
pub fn table_count(n: u32) -> u128 {
    assert!(n <= 6, "table_count: n <= 6");
    1u128 << (1u32 << n)
}

/// The explicit bound `(n + s)^(2s + 1)` of Lean `circuitCount_le`.
pub fn count_bound(n: u64, s: u64) -> u128 {
    u128::from(n + s).checked_pow((2 * s + 1) as u32).expect("count_bound overflow")
}

/// Lean `circuits n s`: every well-formed circuit with exactly `s` gates.
pub fn circuits(n: usize, s: usize) -> Vec<Circuit> {
    let mut lists: Vec<Vec<(usize, usize)>> = vec![vec![]];
    for i in 0..s {
        let k = n + i;
        let mut next = Vec::with_capacity(lists.len() * k * k);
        for g in &lists {
            for a in 0..k {
                for b in 0..k {
                    let mut h = g.clone();
                    h.push((a, b));
                    next.push(h);
                }
            }
        }
        lists = next;
    }
    lists
        .into_iter()
        .flat_map(|g| (0..n + s).map(move |o| Circuit { gates: g.clone(), out: o }))
        .collect()
}

/// The truth tables computed by some well-formed circuit with at most `s` gates.
pub fn computed_tables(n: usize, s: usize) -> BTreeSet<Vec<bool>> {
    (0..=s)
        .flat_map(|s1| circuits(n, s1))
        .map(|c| table_of(n, &c))
        .collect()
}

/// The conclusion of Lean `shannon_counting` as a computed witness: the first truth table
/// (in `tables n` order) that no circuit with at most `s` gates computes, if any.
pub fn uncomputed_table(n: usize, s: usize) -> Option<Vec<bool>> {
    let got = computed_tables(n, s);
    bit_lists(1 << n).into_iter().find(|t| !got.contains(t))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn big(x: u64) -> u128 {
        u128::from(x)
    }

    #[test]
    fn counts() {
        // count_4_2, bound_4_2, count_4_3, count_5_5.
        assert_eq!(circuit_count(4, 2), big(2400));
        assert!(big(2400) < table_count(4));
        assert!(count_bound(4, 2) < table_count(4));
        assert!(circuit_count(4, 3) >= table_count(4));
        assert_eq!(circuit_count(5, 5), big(2_286_144_000));
        assert!(circuit_count(5, 5) < table_count(5));
        assert!(count_bound(5, 4) < table_count(5));
        assert!(count_bound(5, 5) >= table_count(5));
    }

    #[test]
    fn enumeration_matches_count() {
        // length_circuits, mem_circuits and circuitCount_le on small (n, s).
        for n in 1..=3usize {
            for s in 0..=2usize {
                let cs = circuits(n, s);
                assert_eq!(big(cs.len() as u64), circuit_count(n as u64, s as u64));
                assert!(cs.iter().all(|c| wf(n, s, c)));
                assert!(circuit_count(n as u64, s as u64) <= count_bound(n as u64, s as u64));
            }
        }
        assert_eq!(bit_lists(2), vec![vec![false, false], vec![false, true], vec![true, false], vec![true, true]]);
    }

    #[test]
    fn no_wf_zero() {
        // no_wf_zero: with no inputs no circuit is well formed.
        for s in 0..=3 {
            assert!(circuits(0, s).is_empty());
            assert_eq!(circuit_count(0, s as u64), big(0));
        }
    }

    #[test]
    fn padding_preserves_table() {
        // pad_to_exact: padding a well-formed circuit keeps it well formed with the same table.
        for c in circuits(2, 1) {
            let p = pad(2, &c);
            assert!(wf(2, 3, &p));
            assert_eq!(table_of(2, &p), table_of(2, &c));
        }
    }

    #[test]
    fn xor_no_one_gate() {
        // xor_no_one_gate: no 2-input circuit with one gate has table [F, T, T, F].
        let xor = vec![false, true, true, false];
        assert_eq!(circuits(2, 1).len(), 12);
        assert!(circuits(2, 1).iter().all(|c| table_of(2, c) != xor));
    }

    #[test]
    fn four_input_needs_three() {
        // four_input_needs_three: 2400 < 65536, and the enumeration finds a 4-input table
        // with no circuit of at most 2 gates.
        let got = computed_tables(4, 2);
        assert!(got.len() <= 2400);
        let t = uncomputed_table(4, 2).expect("counting leaves a table uncomputed");
        assert_eq!(t.len(), 16);
        assert!(!got.contains(&t));
    }

    #[test]
    fn hypothesis_needed_at_1_3() {
        // all_one_input_tables_computed, counting_conclusion_fails_1_3: 144 >= 4 and every
        // 1-input table has a circuit with exactly 3 gates.
        assert_eq!(circuit_count(1, 3), big(144));
        assert!(circuit_count(1, 3) >= table_count(1));
        let exact: BTreeSet<Vec<bool>> = circuits(1, 3).iter().map(|c| table_of(1, c)).collect();
        assert_eq!(exact.len(), 4);
        assert_eq!(uncomputed_table(1, 3), None);
    }
}
