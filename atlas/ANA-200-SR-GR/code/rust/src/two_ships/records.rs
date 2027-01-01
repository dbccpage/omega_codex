//! Setting-resolved Bell records. Every trial is kept. A failed gate still yields a
//! row, with the outcome fixed in advance to `+1`, so no trial is selected away.

use super::circuit::{outcome_table, Rho};
use super::field::{Surd, R};
use num_bigint::BigInt;
use num_traits::Zero;
use crate::two_ships_videos::{chsh, join, table, LocalRow, ModelError, Q};

/// SplitMix64: a deterministic integer stream, so a run is reproducible by seed.
pub struct Stream(pub u64);

impl Stream {
    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn unit(&mut self) -> Surd {
        Surd::from(R::new(BigInt::from(self.next_u64()), BigInt::from(1u128 << 64)))
    }
}

/// One ship's retained logs plus the failure flags kept with them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Logs {
    pub alice: Vec<LocalRow>,
    pub bob: Vec<LocalRow>,
    pub failed: Vec<u32>,
}

/// Draws `n` trials. `fail_every = Some(m)` marks every `m`-th trial as failed.
pub fn sample(rho: &Rho, n: u32, seed: u64, fail_every: Option<u32>) -> Logs {
    let tables: Vec<[[Surd; 2]; 2]> = (0..4).map(|s| outcome_table(rho, s & 2 != 0, s & 1 != 0)).collect();
    let mut rng = Stream(seed);
    let mut logs = Logs { alice: vec![], bob: vec![], failed: vec![] };
    for id in 0..n {
        let bits = rng.next_u64();
        let (x, y) = (bits >> 63 & 1 == 1, bits >> 62 & 1 == 1);
        let t = &tables[(x as usize) << 1 | y as usize];
        let r = rng.unit();
        let mut acc = Surd::zero();
        let mut out = (true, true);
        'pick: for a in 0..2 {
            for b in 0..2 {
                acc = &acc + &t[a][b];
                if r < acc {
                    out = (a == 1, b == 1);
                    break 'pick;
                }
            }
        }
        if fail_every.is_some_and(|m| m > 0 && id % m == 0) {
            out = (false, false);
            logs.failed.push(id);
        }
        let tick = Q::int(i128::from(id));
        logs.alice.push(LocalRow { id, tick, setting: x, outcome: out.0 });
        logs.bob.push(LocalRow { id, tick, setting: y, outcome: out.1 });
    }
    logs
}

/// Joins by trial ID and scores. Uses the join and table of the video module.
pub fn reunion_score(logs: &Logs) -> Result<R, ModelError> {
    let s = chsh(&table(&join(&logs.alice, &logs.bob)?))?;
    if s.denom().is_zero() {
        return Err(ModelError::ZeroDenominator);
    }
    Ok(R::new(BigInt::from(s.numer()), BigInt::from(s.denom())))
}
