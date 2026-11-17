//! Bikhchandani–Hirshleifer–Welch (1992) informational cascade, integer form.
//!
//! Binary state, binary signals `+1/-1` of equal precision, so each revealed signal
//! moves public log-likelihood by one unit. Tie (`public + private == 0`) follows the
//! private signal (BHW use a coin flip; this convention is an assumption).

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Run {
    pub actions: Vec<i8>,
    /// Public index before each agent (number of revealed +1 minus revealed -1).
    pub public: Vec<i64>,
    /// Index at which the cascade started, if any.
    pub cascade_at: Option<usize>,
    /// Pooled private evidence minus final public index: what the crowd knew but never said.
    pub residual: i64,
}

pub fn run(signals: &[i8]) -> Run {
    assert!(signals.iter().all(|&s| s == 1 || s == -1));
    let mut idx = 0i64;
    let mut actions = Vec::new();
    let mut public = Vec::new();
    let mut cascade_at = None;
    for (t, &x) in signals.iter().enumerate() {
        public.push(idx);
        if idx.abs() >= 2 {
            cascade_at.get_or_insert(t);
            actions.push(idx.signum() as i8);
        } else {
            let v = idx + x as i64;
            let a = if v == 0 { x } else { v.signum() as i8 };
            actions.push(a);
            idx += x as i64; // outside a cascade the action reveals the signal
        }
    }
    let pooled: i64 = signals.iter().map(|&s| s as i64).sum();
    Run { actions, public, cascade_at, residual: pooled - idx }
}
