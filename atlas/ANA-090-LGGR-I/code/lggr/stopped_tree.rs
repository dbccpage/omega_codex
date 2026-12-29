//! DAG/Atlas: LGGR-L-LggrVIII-optional_stopping_expectation_conservation_vs_skew.
//! Finite rational evaluation; does not broaden the existing Lean theorem.
use crate::{q, Q};

// x = root, two first-level values, then four terminal values.
pub fn expectations(
    x: &[Q; 7],
    p: &Q,
    u: &Q,
    d: &Q,
    stops: [bool; 2],
) -> Result<(bool, Q, Q, Q), String> {
    if [p, u, d].iter().any(|v| **v <= q(0) || **v >= q(1)) {
        return Err("branch probabilities must lie strictly in (0,1)".into());
    }
    let (upper, lower) = (
        u * &x[3] + (q(1) - u) * &x[4],
        d * &x[5] + (q(1) - d) * &x[6],
    );
    let fair = p * &x[1] + (q(1) - p) * &x[2] == x[0] && upper == x[1] && lower == x[2];
    let stopped = p * if stops[0] {
        x[1].clone()
    } else {
        upper.clone()
    } + (q(1) - p)
        * if stops[1] {
            x[2].clone()
        } else {
            lower.clone()
        };
    let horizon = p * upper + (q(1) - p) * lower;
    let terminal = [
        if stops[0] { &x[1] } else { &x[3] },
        if stops[0] { &x[1] } else { &x[4] },
        if stops[1] { &x[2] } else { &x[5] },
        if stops[1] { &x[2] } else { &x[6] },
    ];
    let loss = terminal
        .iter()
        .map(|v| (&x[0] - *v).max(q(0)))
        .max()
        .unwrap();
    Ok((fair, stopped, horizon, loss))
}
